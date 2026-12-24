//go:build !amd64

package sutrie

// Architecture hooks for non-amd64 targets (scalar fallbacks).
// Additional architecture backends (e.g. arm64 NEON) can implement these four
// functions in search_<arch>.go and exclude themselves from this build tag.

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
