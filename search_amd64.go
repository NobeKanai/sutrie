//go:build amd64

package sutrie

import "unsafe"

// CPU feature flags detected via CPUID + XGETBV at package init.
var (
	x86HasAVX2     bool
	x86HasFastBMI2 bool // BMI1 + BMI2 with fast hardware PDEP (Intel Haswell+, AMD Zen 3+)
)

// Assembly declarations in search_amd64.s.
func cpuid(eaxArg, ecxArg uint32) (eax, ebx, ecx, edx uint32)
func xgetbv(ecxArg uint32) (eax, edx uint32)

func indexByteSSE2Asm(ptr *byte, length int32, b byte) int32
func indexByteHybridAVX2Asm(ptr *byte, length int32, b byte) int32
func selectPairBMI2Asm(bits *uint64, ranks *int32, sl *int32, nth int32) (p1, p2 int32)

func searchFusedHybridAVX2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int) (outNode, outFirst, outAfter int32)
func searchFusedSSE2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int) (outNode, outFirst, outAfter int32)
func searchFusedNoBMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) (outNode, outFirst, outAfter int32)

func searchPrefixFusedHybridAVX2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int) int
func searchPrefixFusedSSE2BMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int) int
func searchPrefixFusedNoBMI2Asm(nodes *byte, bits *uint64, ranks *int32, sl *int32, leaves *uint64, leavesLen int, firstChild, afterLastChild int32, sPtr *byte, sLen int, precompPtr *byte) int

func init() {
	maxLeaf, ebx0, ecx0, edx0 := cpuid(0, 0)
	if maxLeaf < 7 {
		return
	}

	// Vendor string: EBX + EDX + ECX.
	// "AuthenticAMD": ebx=0x68747541, edx=0x69746e65, ecx=0x444d4163
	// "HygonGenuine": ebx=0x6f677948, edx=0x6e65476e, ecx=0x656e6975 (Zen 1 derivative)
	isAMD := ebx0 == 0x68747541 && edx0 == 0x69746e65 && ecx0 == 0x444d4163
	isHygon := ebx0 == 0x6f677948 && edx0 == 0x6e65476e && ecx0 == 0x656e6975

	eax1, _, ecx1, _ := cpuid(1, 0)
	hasOSXSAVE := ecx1&(1<<27) != 0
	hasAVX := ecx1&(1<<28) != 0

	osAVX := false
	if hasOSXSAVE && hasAVX {
		xcr0, _ := xgetbv(0)
		// Both XMM (bit 1) and YMM (bit 2) state must be enabled by OS.
		osAVX = xcr0&0x6 == 0x6
	}

	_, ebx7, _, _ := cpuid(7, 0)
	hasBMI1 := ebx7&(1<<3) != 0
	hasAVX2 := ebx7&(1<<5) != 0
	hasBMI2 := ebx7&(1<<8) != 0

	x86HasAVX2 = osAVX && hasAVX2 && hasBMI1

	// On AMD Excavator / Zen 1 / Zen+ / Zen 2 and Hygon Dhyana (Family < 0x19),
	// PDEP is microcoded (~18 cycles) and slower than branchless Broadword select64.
	// Starting at Zen 3 (Family 0x19+), PDEP executes in hardware (~3 cycles),
	// matching Intel Haswell+.
	fastPDEP := hasBMI1 && hasBMI2
	if fastPDEP && (isAMD || isHygon) {
		baseFamily := (eax1 >> 8) & 0xf
		extFamily := (eax1 >> 20) & 0xff
		family := baseFamily
		if baseFamily == 0xf {
			family += extFamily
		}
		if family < 0x19 {
			fastPDEP = false
		}
	}
	x86HasFastBMI2 = fastPDEP
}

func (b *bitset) initSelectIndex() {
	b.initRankSelectIndex()
}

func (b *bitset) selectsScalar(nth int32) int32 {
	return b.selectsRankScalar(nth)
}

func (b *bitset) selectPairScalarArch(nth int32) (int32, int32) {
	return b.selectPairRankScalar(nth)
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
	var off int32
	if x86HasAVX2 && n > 16 {
		off = indexByteHybridAVX2Asm(ptr, n, b)
	} else {
		off = indexByteSSE2Asm(ptr, n, b)
	}
	if off < 0 {
		return -1
	}
	return l + off
}

func selectPairArch(b *bitset, nth int32) (int32, int32) {
	if x86HasFastBMI2 {
		return selectPairBMI2Asm(&b.bits[0], &b.ranks[0], &b.sl[0], nth)
	}
	return b.selectPairScalar(nth)
}

func searchArch(t *SuccinctTrie, firstChild, afterLastChild int32, s string) (int32, int32, int32) {
	nodesPtr := unsafe.StringData(t.nodes)
	bitsPtr := &t.bitmap.bits[0]
	ranksPtr := &t.bitmap.ranks[0]
	slPtr := &t.bitmap.sl[0]
	sPtr := unsafe.StringData(s)
	sLen := len(s)

	if x86HasFastBMI2 {
		if x86HasAVX2 {
			return searchFusedHybridAVX2BMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, firstChild, afterLastChild, sPtr, sLen)
		}
		return searchFusedSSE2BMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, firstChild, afterLastChild, sPtr, sLen)
	}
	return searchFusedNoBMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, firstChild, afterLastChild, sPtr, sLen, &precomp[0])
}

func searchPrefixArch(t *SuccinctTrie, firstChild, afterLastChild int32, key string) int {
	nodesPtr := unsafe.StringData(t.nodes)
	bitsPtr := &t.bitmap.bits[0]
	ranksPtr := &t.bitmap.ranks[0]
	slPtr := &t.bitmap.sl[0]
	var leavesPtr *uint64
	if len(t.leaves.bits) > 0 {
		leavesPtr = &t.leaves.bits[0]
	}
	leavesLen := len(t.leaves.bits)
	sPtr := unsafe.StringData(key)
	sLen := len(key)

	if x86HasFastBMI2 {
		if x86HasAVX2 {
			return searchPrefixFusedHybridAVX2BMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, leavesPtr, leavesLen, firstChild, afterLastChild, sPtr, sLen)
		}
		return searchPrefixFusedSSE2BMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, leavesPtr, leavesLen, firstChild, afterLastChild, sPtr, sLen)
	}
	return searchPrefixFusedNoBMI2Asm(nodesPtr, bitsPtr, ranksPtr, slPtr, leavesPtr, leavesLen, firstChild, afterLastChild, sPtr, sLen, &precomp[0])
}
