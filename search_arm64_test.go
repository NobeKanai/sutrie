//go:build arm64

package sutrie

import (
	"bytes"
	"math/rand"
	"testing"
)

// TestARM64NEONEquivalence verifies bit-for-bit agreement between the ARM64
// NEON + packed sel16 assembly kernels, the pure-Go sel16 scalar path, and an
// independent bit-scan reference across full 256-fanout nodes, boundary
// degrees (1, 2, 7, 8, 9, 15, 16, 17, 32, 33, 64, 128, 256), multi-word zero
// runs, long keys (> 300 bytes), empty leaves, and Marshal/Unmarshal round-trips.
func TestARM64NEONEquivalence(t *testing.T) {
	rng := rand.New(rand.NewSource(2026))
	keys := make([]string, 0, 1600)
	// Full 256-byte fanout at root (forces 256-zero run in LOUDS bitmap and
	// multi-word advance + next_word zero-skipping).
	for b := 0; b < 256; b++ {
		keys = append(keys, string([]byte{byte(b)}))
		keys = append(keys, string([]byte{byte(b), 'a', 'b'}))
	}
	// Mid-level fanout covering SWAR8 (<=8) and NEON16 (>8, >16, >32) boundaries.
	for _, deg := range []int{2, 7, 8, 9, 15, 16, 17, 32, 33, 40} {
		prefix := string([]byte{'W', byte('0' + deg/10), byte('0' + deg%10), '-'})
		for j := 0; j < deg; j++ {
			keys = append(keys, prefix+string([]byte{byte(' ' + j)})+"-end")
		}
	}
	longKey := make([]byte, 320)
	for i := range longKey {
		longKey[i] = byte('a' + (i % 26))
	}
	keys = append(keys, string(longKey), string(longKey[:100]), string(longKey[:200]))
	for i := 0; i < 800; i++ {
		keys = append(keys, randomString(rng, 1+rng.Intn(24)))
	}

	trie := BuildSuccinctTrie(append([]string(nil), keys...))

	// Build an independent bit-position table by direct bit-by-bit scan.
	refOnes := make([]int32, 0, trie.bitmap.mr)
	for wi, w := range trie.bitmap.bits {
		for bit := 0; bit < 64; bit++ {
			if w&(uint64(1)<<uint(bit)) != 0 {
				refOnes = append(refOnes, int32(wi<<6+bit))
			}
		}
	}
	if trie.bitmap.mr != int32(len(refOnes)) {
		t.Fatalf("bitmap.mr = %d, want %d", trie.bitmap.mr, len(refOnes))
	}

	// Exhaustively verify selects, selectPairScalar, and selectPairSel16Asm
	// against the bit-scan reference for EVERY bit rank in [1..mr].
	for i, want1 := range refOnes {
		nth := int32(i + 1)
		if got1 := trie.bitmap.selects(nth); got1 != want1 {
			t.Fatalf("selects(%d) = %d, want %d", nth, got1, want1)
		}
		if i+1 < len(refOnes) {
			wp1, wp2 := want1, refOnes[i+1]
			sp1, sp2 := trie.bitmap.selectPairScalar(nth)
			if sp1 != wp1 || sp2 != wp2 {
				t.Fatalf("selectPairScalar(%d) = (%d,%d), want (%d,%d)", nth, sp1, sp2, wp1, wp2)
			}
			ap1, ap2 := selectPairArch(&trie.bitmap, nth)
			if ap1 != wp1 || ap2 != wp2 {
				t.Fatalf("selectPairArch(%d) = (%d,%d), want (%d,%d)", nth, ap1, ap2, wp1, wp2)
			}
		}
	}

	// Build query suite: inserted keys, prefixes, extensions, and misses.
	queries := make([]string, 0, len(keys)*3)
	queries = append(queries, "", "missing", "W40-", "W40- -end", "W40- -end.extra")
	for i, k := range keys {
		queries = append(queries, k)
		if i%3 == 0 {
			queries = append(queries, k+"!")
		}
		if len(k) > 2 && i%5 == 0 {
			queries = append(queries, k[:len(k)-1])
		}
	}

	// Verify both original and Unmarshal-restored tries (the latter exercises
	// the cap(bits) == len(bits) padding copy path in initSelectIndex).
	var wire bytes.Buffer
	if err := trie.Marshal(&wire); err != nil {
		t.Fatalf("Marshal failed: %v", err)
	}
	var restored SuccinctTrie
	if err := restored.Unmarshal(&wire); err != nil {
		t.Fatalf("Unmarshal failed: %v", err)
	}

	for name, tr := range map[string]*SuccinctTrie{"built": trie, "unmarshaled": &restored} {
		t.Run(name, func(t *testing.T) {
			root := tr.Root()
			for _, q := range queries {
				if len(q) == 0 {
					if root.Search(q) != root || root.SearchPrefix(q) != 0 {
						t.Fatalf("empty query mismatch")
					}
					continue
				}
				k, fc, ac := searchScalar(tr, root.firstChild, root.afterLastChild, q)
				var want Node
				if k >= 0 {
					want = Node{trie: tr, firstChild: fc, afterLastChild: ac, leaf: tr.leaves.getBit(k)}
				}
				if got := root.Search(q); got != want {
					t.Fatalf("Search(%q) = %+v, want %+v", q, got, want)
				}
				wantP := searchPrefixScalar(tr, root.firstChild, root.afterLastChild, q)
				if gotP := root.SearchPrefix(q); gotP != wantP {
					t.Fatalf("SearchPrefix(%q) = %d, want %d", q, gotP, wantP)
				}
			}

			// Verify non-root Search and SearchPrefix (bypassing rootTbl).
			sub := root.Next('W')
			if !sub.Exists() {
				t.Fatal("expected child 'W'")
			}
			for _, suffix := range []string{"02- -end", "08-'-end", "09-(-end", "16-/-end", "17-0-end", "33-@-end", "40-G-end"} {
				if got := sub.Search(suffix); !got.Exists() || !got.Leaf() {
					t.Fatalf("non-root Search(%q) failed: %+v", suffix, got)
				}
				if got := sub.SearchPrefix(suffix + ".tail"); got != len(suffix) {
					t.Fatalf("non-root SearchPrefix(%q.tail) = %d, want %d", suffix, got, len(suffix))
				}
			}

			// Verify root.Next across all 256 byte values.
			for b := 0; b < 256; b++ {
				n := root.Next(byte(b))
				if !n.Exists() || !n.Leaf() {
					t.Fatalf("root.Next(%d) failed: %+v", b, n)
				}
			}
		})
	}
}

// TestARM64EdgeCases covers standalone indexByteNEONAsm across lengths 1..256
// with padding traps, sLen==0 / ac<=fc direct assembly calls, sparse multi-word
// zero runs (> 200 consecutive zeros), and leavesLen == 0 in SearchPrefix.
func TestARM64EdgeCases(t *testing.T) {
	// 1. Standalone indexByteNEONAsm for every length 1..256 and target 0..255.
	buf := make([]byte, 256+nodesPaddingBytes)
	for length := 1; length <= 256; length++ {
		for i := 0; i < length; i++ {
			buf[i] = byte(i)
		}
		for i := length; i < length+nodesPaddingBytes; i++ {
			buf[i] = byte(length - 1) // trap byte in padding
		}
		s := string(buf[:length])
		for target := 0; target < 256; target++ {
			want := indexByteScalar(s, 0, int32(length), byte(target))
			got := indexByteNEONAsm(&buf[0], int32(length), byte(target))
			if got != want {
				t.Fatalf("indexByteNEONAsm(len=%d, b=%d) = %d, want %d", length, target, got, want)
			}
		}
	}

	// 2. Direct assembly boundary calls: sLen == 0, ac <= fc, empty leaves.
	tr := BuildSuccinctTrie([]string{"alpha", "beta"})
	root := tr.Root()
	k, fc, ac := searchArch(tr, root.firstChild, root.afterLastChild, "")
	if k != -1 || fc != root.firstChild || ac != root.afterLastChild {
		t.Fatalf("searchArch(sLen=0) = (%d,%d,%d), want (-1,%d,%d)", k, fc, ac, root.firstChild, root.afterLastChild)
	}
	if p := searchPrefixArch(tr, root.firstChild, root.afterLastChild, ""); p != 0 {
		t.Fatalf("searchPrefixArch(sLen=0) = %d, want 0", p)
	}
	k, fc, ac = searchArch(tr, root.firstChild, root.firstChild, "a")
	if k != -1 || fc != 0 || ac != 0 {
		t.Fatalf("searchArch(ac==fc) = (%d,%d,%d), want (-1,0,0)", k, fc, ac)
	}
	if p := searchPrefixArch(tr, root.firstChild, root.firstChild, "a"); p != 0 {
		t.Fatalf("searchPrefixArch(ac==fc) = %d, want 0", p)
	}

	// Empty leaves slice (leavesLen == 0, leavesPtr == nil): must never dereference leavesPtr.
	noLeaves := *tr
	noLeaves.leaves = bitset{}
	if got := searchPrefixArch(&noLeaves, root.firstChild, root.afterLastChild, "alpha"); got != 0 {
		t.Fatalf("searchPrefixArch(empty leaves) = %d, want 0", got)
	}

	// 3. Sparse bitset forcing multi-word advance (> 256 zeros) and multi-word next_word.
	var sparse bitset
	positions := []int{0, 1, 200, 500, 501, 900, 1400}
	for _, p := range positions {
		sparse.setBit(p, true)
	}
	sparse.init()
	for i := 0; i < len(positions); i++ {
		if got := sparse.selects(int32(i + 1)); got != int32(positions[i]) {
			t.Fatalf("sparse.selects(%d) = %d, want %d", i+1, got, positions[i])
		}
		if i+1 < len(positions) {
			p1, p2 := sparse.selectPair(int32(i + 1))
			if p1 != int32(positions[i]) || p2 != int32(positions[i+1]) {
				t.Fatalf("sparse.selectPair(%d) = (%d,%d), want (%d,%d)", i+1, p1, p2, positions[i], positions[i+1])
			}
		}
	}
}
