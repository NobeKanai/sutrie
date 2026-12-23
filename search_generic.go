//go:build !amd64

package sutrie

// Architecture hooks for non-amd64 targets (including arm64, riscv64, wasm).
//
// Future architecture-specific SIMD backends (for example, an ARM64 / Apple
// Silicon NEON implementation) can plug in cleanly by adding search_arm64.go
// + search_arm64.s implementing these four functions and updating this file's
// build tag to "//go:build !amd64 && !arm64".

func indexByteArch(nodes string, l, r int32, b byte) int32 {
	return indexByteScalar(nodes, l, r, b)
}

func selectPairArch(b *bitset, nth int32) (int32, int32) {
	return b.selectPairScalar(nth)
}

func searchArch(t *SuccinctTrie, firstChild, afterLastChild int32, s string) (int32, int32, int32) {
	return searchScalar(t, firstChild, afterLastChild, s)
}

func searchPrefixArch(t *SuccinctTrie, firstChild, afterLastChild int32, key string) int {
	return searchPrefixScalar(t, firstChild, afterLastChild, key)
}
