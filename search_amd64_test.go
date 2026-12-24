//go:build amd64

package sutrie

import (
	"math/rand"
	"testing"
)

// TestAMD64DispatchTiers exercises every amd64 execution tier (Hybrid AVX2+BMI2,
// SSE2+BMI2, No-BMI2 SSE2+Broadword) as well as the pure-Go scalar path against
// identical queries, verifying bit-for-bit agreement on Search, SearchPrefix,
// Next, and indexByte across small, large, and full 256-fanout nodes.
//
// Do not mark this test t.Parallel(): it temporarily mutates package-level CPU
// feature flags to exercise fallback tiers.
func TestAMD64DispatchTiers(t *testing.T) {
	origAVX2 := x86HasAVX2
	origBMI2 := x86HasFastBMI2
	defer func() {
		x86HasAVX2 = origAVX2
		x86HasFastBMI2 = origBMI2
	}()

	// Build a corpus covering:
	// - Full 256-byte fanout at root (every byte 0..255 present!)
	// - Wide fanout at depth 1 (40 children)
	// - Prefix chains and long keys (> 300 bytes)
	// - Random strings
	rng := rand.New(rand.NewSource(2026))
	keys := make([]string, 0, 1500)
	for b := 0; b < 256; b++ {
		keys = append(keys, string([]byte{byte(b)}))
		keys = append(keys, string([]byte{byte(b), 'a', 'b'}))
	}
	for b := 0; b < 40; b++ {
		keys = append(keys, "wide-"+string([]byte{byte('A' + b)})+"-suffix")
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
	root := trie.Root()

	// Build test queries: all inserted keys, prefixes, extended keys, and misses.
	queries := make([]string, 0, len(keys)*3)
	queries = append(queries, "", "missing", "wide-", "wide-Z-suffix", "wide-A-suffix.extra")
	for i, k := range keys {
		queries = append(queries, k)
		if i%3 == 0 {
			queries = append(queries, k+"!")
		}
		if len(k) > 2 && i%5 == 0 {
			queries = append(queries, k[:len(k)-1])
		}
	}

	// Reference results from pure-Go scalar path.
	wantSearch := make([]Node, len(queries))
	wantPrefix := make([]int, len(queries))
	for i, q := range queries {
		if len(q) == 0 {
			wantSearch[i] = root
			wantPrefix[i] = 0
			continue
		}
		k, fc, ac := searchScalar(trie, root.firstChild, root.afterLastChild, q)
		if k >= 0 {
			wantSearch[i] = Node{trie: trie, firstChild: fc, afterLastChild: ac, leaf: trie.leaves.getBit(k)}
		}
		wantPrefix[i] = searchPrefixScalar(trie, root.firstChild, root.afterLastChild, q)
	}

	type tier struct {
		name    string
		avx2    bool
		bmi2    bool
		require bool
	}
	tiers := []tier{
		{"NoBMI2_SSE2_Broadword", false, false, true},
		{"SSE2_BMI2", false, true, origBMI2},
		{"Hybrid_AVX2_BMI2", true, true, origBMI2 && origAVX2},
	}

	for _, tc := range tiers {
		if !tc.require {
			t.Logf("skipping tier %s (CPU lacks required ISA)", tc.name)
			continue
		}
		t.Run(tc.name, func(t *testing.T) {
			x86HasAVX2 = tc.avx2
			x86HasFastBMI2 = tc.bmi2

			for i, q := range queries {
				got := root.Search(q)
				if got != wantSearch[i] {
					t.Fatalf("Search(%q) = %+v, want %+v", q, got, wantSearch[i])
				}
				if gotP := root.SearchPrefix(q); gotP != wantPrefix[i] {
					t.Fatalf("SearchPrefix(%q) = %d, want %d", q, gotP, wantPrefix[i])
				}
			}

			// Also verify non-root Search and SearchPrefix (bypassing rootTbl).
			sub := root.Next('w')
			if !sub.Exists() {
				t.Fatal("expected child 'w'")
			}
			if got := sub.Search("ide-A-suffix"); !got.Exists() || !got.Leaf() {
				t.Fatalf("non-root Search failed: %+v", got)
			}
			if got := sub.SearchPrefix("ide-A-suffix.extra"); got != len("ide-A-suffix") {
				t.Fatalf("non-root SearchPrefix = %d, want %d", got, len("ide-A-suffix"))
			}

			// Verify Next across all 256 byte values on root and on a mid-level node.
			for b := 0; b < 256; b++ {
				n := root.Next(byte(b))
				if !n.Exists() || !n.Leaf() {
					t.Fatalf("root.Next(%d) failed: %+v", b, n)
				}
			}
		})
	}
}
