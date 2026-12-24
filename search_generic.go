//go:build !amd64 && !arm64

package sutrie

// Architecture hooks for targets without a dedicated assembly backend.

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
