//go:build !arm64

package sutrie

import "math/bits"

// bitsetIndex stores the prefix-rank + sl32 directory used on non-arm64
// targets (amd64 assembly tiers and the portable scalar fallback).
type bitsetIndex struct {
	ranks []int32
	sl    []int32
}

func (b *bitset) clearIndex() {
	b.ranks = nil
	b.sl = nil
}

func (b *bitset) initSelectIndex() {
	b.ranks = make([]int32, len(b.bits)+1)
	if len(b.bits) == 0 {
		b.sl = []int32{0, 0}
		b.mr = 0
		return
	}

	for i := 0; i < len(b.bits); i++ {
		b.ranks[i+1] = b.ranks[i] + int32(bits.OnesCount64(b.bits[i]))
	}
	b.mr = b.ranks[len(b.bits)]

	// Sample every 32 set bits (nth >> 5), matching the natural ~50% density
	// (32 ones per 64-bit word) of a LOUDS bitmap.
	sl := make([]int32, b.mr>>5+2)
	var t int32 = 1
	for i := 0; i < len(b.bits); i++ {
		for b.ranks[i+1]>>5 >= t {
			sl[t] = int32(i)
			t++
		}
	}
	sl[t] = int32(len(b.bits)) - 1
	b.sl = sl[:t+1]
}

func (b *bitset) selects(nth int32) int32 {
	if b.mr < nth || nth <= 0 {
		return -1
	}

	l, r := b.sl[nth>>5], b.sl[nth>>5+1]
	ranks := b.ranks
	for ; l+15 < r && ranks[l+16] < nth; l += 16 {
	}
	for ; l < r && ranks[l+1] < nth; l++ {
	}

	return l<<6 + int32(nthSet(b.bits[l], uint8(nth-ranks[l]-1)))
}

func (b *bitset) selectPairScalar(nth int32) (int32, int32) {
	if nth <= 0 || nth >= b.mr {
		return b.selects(nth), -1
	}

	l, r := b.sl[nth>>5], b.sl[nth>>5+1]
	ranks := b.ranks
	for ; l+15 < r && ranks[l+16] < nth; l += 16 {
	}
	for ; l < r && ranks[l+1] < nth; l++ {
	}

	word := b.bits[l]
	bit1 := int32(nthSet(word, uint8(nth-ranks[l]-1)))
	p1 := l<<6 + bit1

	// Over 93% of consecutive LOUDS 1-bits lie in the same 64-bit word.
	rest := (word >> 1) >> uint(bit1)
	if rest != 0 {
		return p1, p1 + 1 + int32(bits.TrailingZeros64(rest))
	}
	for {
		l++
		if w := b.bits[l]; w != 0 {
			return p1, l<<6 + int32(bits.TrailingZeros64(w))
		}
	}
}
