//go:build arm64

package sutrie

import (
	"math/bits"
	"unsafe"
)

// Assembly declarations in search_arm64.s (baseline ARMv8.0-A + AdvSIMD/NEON,
// mandatory on all ARM64 processors; no runtime CPU feature dispatch needed).
func indexByteNEONAsm(ptr *byte, length int32, b byte) int32
func selectPairSel16Asm(bits *uint64, sel16 *int32, nth int32, precompPtr *byte) (p1, p2 int32)
func searchFusedNEONAsm(nodes *byte, bits *uint64, sel16 *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) (outNode, outFirst, outAfter int32)
func searchPrefixFusedNEONAsm(nodes *byte, bits *uint64, sel16 *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) int

// bitsetIndex stores the zero-ranks packed sel16 directory on arm64.
type bitsetIndex struct {
	sel16 []int32
}

func (b *bitset) clearIndex() {
	b.sel16 = nil
}

// initSelectIndex builds the zero-ranks packed sel16 directory for ARM64:
// each entry sel16[t] = (byteOff << 3) | remBias stores the byte offset of the
// (16*t + 1)-th set bit in b.bits together with the 3-bit count of set bits
// strictly below it inside that byte. It also guarantees one zeroed trailing
// uint64 word in b.bits's spare capacity (outside len(b.bits)) so unaligned
// 64-bit loads at any valid byteOff stay in bounds with zero phantom set bits.
func (b *bitset) initSelectIndex() {
	if len(b.bits) == 0 {
		b.sel16 = nil
		b.mr = 0
		return
	}

	// Ensure +1 zeroed uint64 sentinel word in spare capacity without altering len(b.bits).
	n := len(b.bits)
	if cap(b.bits) > n {
		b.bits[:n+1][n] = 0
	} else {
		padded := make([]uint64, n, n+1)
		copy(padded, b.bits)
		b.bits = padded
	}

	total := 0
	for _, w := range b.bits {
		total += bits.OnesCount64(w)
	}
	b.mr = int32(total)
	if total == 0 {
		b.sel16 = nil
		return
	}

	sel := make([]int32, (total-1)>>4+1)
	nextTarget := 0
	seen := 0
	outIdx := 0
	for wi, w := range b.bits {
		pc := bits.OnesCount64(w)
		if seen+pc <= nextTarget {
			seen += pc
			continue
		}
		// Compute byte-wise prefix popcounts once per word (8 bytes in parallel).
		// Since sel16 stores (byteOff << 3) | remBias, we only need the target
		// byte index j and intra-byte rank remBias = need - prefixSum[j-1],
		// avoiding per-sample nthSet and precomp lookups entirely.
		s := w - ((w & 0xaaaaaaaaaaaaaaaa) >> 1)
		s = (s & 0x3333333333333333) + ((s >> 2) & 0x3333333333333333)
		s = ((s + (s >> 4)) & 0x0f0f0f0f0f0f0f0f) * 0x0101010101010101
		sShift8 := s << 8
		baseBit := wi << 6
		for nextTarget < seen+pc {
			need := nextTarget - seen
			r := (uint64(need) | 0x80) * 0x0101010101010101
			leq := (r - s) & 0x8080808080808080
			shift := uint(64 - bits.LeadingZeros64(leq))
			remBias := need - int((sShift8>>shift)&0xff)
			sel[outIdx] = int32((baseBit + int(shift)) | remBias)
			outIdx++
			nextTarget += 16
		}
		seen += pc
	}
	b.sel16 = sel
}

// loadUnalignedU64 reads the 64-bit little-endian window starting at byteOff in
// words, zero-padding past len(words) (matching ARM64's unaligned 64-bit load
// with a trailing zero word).
func loadUnalignedU64(words []uint64, byteOff int) uint64 {
	wi := byteOff >> 3
	sh := uint(byteOff&7) << 3
	w := words[wi]
	if sh == 0 {
		return w
	}
	if wi+1 < len(words) {
		return (w >> sh) | (words[wi+1] << (64 - sh))
	}
	return w >> sh
}

func (b *bitset) selects(nth int32) int32 {
	if b.mr < nth || nth <= 0 {
		return -1
	}
	m := nth - 1
	entry := b.sel16[m>>4]
	byteOff := int(entry >> 3)
	rem := int(m&15) + int(entry&7)
	for {
		w := loadUnalignedU64(b.bits, byteOff)
		pc := bits.OnesCount64(w)
		if rem < pc {
			return int32(byteOff<<3) + int32(nthSet(w, uint8(rem)))
		}
		rem -= pc
		byteOff += 8
	}
}

func (b *bitset) selectPairScalar(nth int32) (int32, int32) {
	if nth <= 0 || nth >= b.mr {
		return b.selects(nth), -1
	}
	m := nth - 1
	entry := b.sel16[m>>4]
	byteOff := int(entry >> 3)
	rem := int(m&15) + int(entry&7)
	for {
		w := loadUnalignedU64(b.bits, byteOff)
		pc := bits.OnesCount64(w)
		if rem < pc {
			bit1 := int32(nthSet(w, uint8(rem)))
			p1 := int32(byteOff<<3) + bit1
			rest := (w >> 1) >> uint(bit1)
			if rest != 0 {
				return p1, p1 + 1 + int32(bits.TrailingZeros64(rest))
			}
			for {
				byteOff += 8
				if w2 := loadUnalignedU64(b.bits, byteOff); w2 != 0 {
					return p1, int32(byteOff<<3) + int32(bits.TrailingZeros64(w2))
				}
			}
		}
		rem -= pc
		byteOff += 8
	}
}

func indexByteArch(nodes string, l, r int32, b byte) int32 {
	n := r - l
	if n == 1 {
		if nodes[l] == b {
			return l
		}
		return -1
	}
	if n <= 0 {
		return -1
	}
	ptr := (*byte)(unsafe.Add(unsafe.Pointer(unsafe.StringData(nodes)), uintptr(l)))
	off := indexByteNEONAsm(ptr, n, b)
	if off < 0 {
		return -1
	}
	return l + off
}

func selectPairArch(b *bitset, nth int32) (int32, int32) {
	if cap(b.bits) <= len(b.bits) {
		return b.selectPairScalar(nth)
	}
	return selectPairSel16Asm(&b.bits[0], &b.sel16[0], nth, &precomp[0])
}

func searchArch(t *SuccinctTrie, firstChild, afterLastChild int32, s string) (int32, int32, int32) {
	nodesPtr := unsafe.StringData(t.nodes)
	bitsPtr := &t.bitmap.bits[0]
	sel16Ptr := &t.bitmap.sel16[0]
	sPtr := unsafe.StringData(s)
	sLen := len(s)
	return searchFusedNEONAsm(nodesPtr, bitsPtr, sel16Ptr, firstChild, afterLastChild, sPtr, sLen, &precomp[0])
}

func searchPrefixArch(t *SuccinctTrie, firstChild, afterLastChild int32, key string) int {
	nodesPtr := unsafe.StringData(t.nodes)
	bitsPtr := &t.bitmap.bits[0]
	sel16Ptr := &t.bitmap.sel16[0]
	var leavesPtr *uint64
	if len(t.leaves.bits) > 0 {
		leavesPtr = &t.leaves.bits[0]
	}
	leavesLen := len(t.leaves.bits)
	sPtr := unsafe.StringData(key)
	sLen := len(key)
	return searchPrefixFusedNEONAsm(nodesPtr, bitsPtr, sel16Ptr, leavesPtr, leavesLen, firstChild, afterLastChild, sPtr, sLen, &precomp[0])
}
