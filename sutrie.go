// Package sutrie implements an immutable, succinct LOUDS byte trie for
// memory-efficient exact and longest-prefix lookups.
package sutrie

import (
	"encoding/binary"
	"encoding/gob"
	"errors"
	"io"
	"math"
	"math/bits"
	"slices"
	"unsafe"
)

// nodesPaddingBytes is the trailing zero padding kept on the backing buffer of
// SuccinctTrie.nodes (outside len(nodes)). 32 bytes safely accommodates
// unaligned 16-byte (SSE2, ARM64 NEON) and 32-byte (AVX2, 2x16-byte NEON) SIMD
// loads without tail bounds branches, while keeping len(nodes) and gob
// serialization unchanged.
const nodesPaddingBytes = 32

// maxTrieNodes caps the node count so 2*maxTrieNodes and the maximum bitmap
// word count ((2*maxTrieNodes)>>6 + 1) * 64 stay strictly below math.MaxInt32,
// preventing signed int32 overflow in bitset ranks, mr, and l<<6.
const maxTrieNodes = math.MaxInt32/2 - 32

// rootTableMinNodes and rootTableMinDegree gate allocation of the 4 KiB root
// fast-dispatch table so small tries pay no extra memory overhead.
const (
	rootTableMinNodes  = 256
	rootTableMinDegree = 8
)

// rootEntry caches the level-1 child lookup for a single root edge byte.
// 16 bytes per entry (power-of-two stride, never splits a cache line).
type rootEntry struct {
	node           int32
	firstChild     int32
	afterLastChild int32
	leaf           bool
}

// SuccinctTrie is an immutable, succinct representation of a byte-oriented
// prefix tree. Construct one with BuildSuccinctTrie or BuildSuccinctTrieSorted.
type SuccinctTrie struct {
	bitmap  bitset
	leaves  bitset
	nodes   string
	size    int
	rootTbl *[256]rootEntry
	padded  bool
}

// Node is a read-only handle for a trie node. A zero Node is invalid; use
// Exists to check a node returned by a conditional traversal.
type Node struct {
	trie           *SuccinctTrie
	firstChild     int32
	afterLastChild int32
	leaf           bool
}

// BuildSuccinctTrie sorts dict in place (byte-lexicographic order) and returns
// an immutable succinct trie. Pass a copy if dict's order must be preserved, or
// use BuildSuccinctTrieSorted when dict is already sorted.
func BuildSuccinctTrie(dict []string) *SuccinctTrie {
	slices.Sort(dict)
	return BuildSuccinctTrieSorted(dict)
}

// BuildSuccinctTrieSorted constructs an immutable succinct trie from dict
// without modifying the slice. dict must be sorted in ascending byte order
// (matching slices.Sort); unsorted input produces an invalid trie. Duplicate
// entries are deduplicated and empty strings are supported.
func BuildSuccinctTrieSorted(dict []string) *SuccinctTrie {
	ret := &SuccinctTrie{}
	if len(dict) == 0 {
		ret.setNodesPadded([]byte{0})
		ret.bitmap.bits = []uint64{0b110}
		ret.initTransient()
		return ret
	}

	start := 0
	hasEmpty := false
	if dict[0] == "" {
		hasEmpty = true
		ret.size++
		for start < len(dict) && dict[start] == "" {
			start++
		}
	}
	if start == len(dict) {
		ret.setNodesPadded([]byte{0})
		ret.bitmap.bits = []uint64{0b110}
		ret.leaves.bits = []uint64{1}
		ret.initTransient()
		return ret
	}

	// Pass 1: single sequential scan computing exact per-depth node counts via
	// adjacent LCP. Because dict is lexicographically sorted, nodes created at
	// each depth d arrive in exact BFS order, and depth d emits exactly
	// cnt[d] + cnt[d+1] bits in the LOUDS bitmap.
	var stackCnt [256]int32
	cnt := stackCnt[:]
	cnt[0] = 1 // root

	maxD := 0
	uniqueNonEmpty := 0
	var prev string

	for idx := start; idx < len(dict); idx++ {
		s := dict[idx]
		lcp := 0
		if idx > start {
			lcp = commonPrefixLen(prev, s)
			if lcp == len(s) && len(s) == len(prev) {
				continue
			}
		}
		prev = s
		uniqueNonEmpty++
		n := len(s)
		if n > maxD {
			if n >= len(cnt) {
				nc := make([]int32, n+64)
				copy(nc, cnt)
				cnt = nc
			}
			maxD = n
		}
		for d := lcp + 1; d <= n; d++ {
			cnt[d]++
		}
	}
	ret.size += uniqueNonEmpty

	// Compute exact level start offsets for nodes and bitmap bits.
	var stackNodeCur [256]int32
	var stackBitCur [256]int32
	nodeCur := stackNodeCur[:]
	bitCur := stackBitCur[:]
	if maxD+2 > len(nodeCur) {
		nodeCur = make([]int32, maxD+2)
		bitCur = make([]int32, maxD+2)
	}

	totalNodes := 1 // root at index 0
	bitOff := 1     // bit 0 is always 0
	for d := 0; d <= maxD; d++ {
		if d > 0 {
			nodeCur[d] = int32(totalNodes)
			totalNodes += int(cnt[d])
			if totalNodes > maxTrieNodes {
				panic("sutrie: trie exceeds maximum supported node count")
			}
		}
		bitCur[d] = int32(bitOff)
		var nextCnt int
		if d+1 <= maxD {
			nextCnt = int(cnt[d+1])
		}
		bitOff += int(cnt[d]) + nextCnt
	}

	// Allocate exact final buffers once (with trailing zero padding for SIMD
	// and +1 spare uint64 capacity on bitmap.bits for unaligned 64-bit loads).
	nodesBuf := make([]byte, totalNodes+nodesPaddingBytes)
	bmWords := (bitOff + 64) >> 6
	bmBits := make([]uint64, bmWords, bmWords+1)
	lvBits := make([]uint64, (totalNodes+63)>>6)
	if hasEmpty {
		lvBits[0] = 1
	}

	// Emit root's 1-bit at bit 1.
	bmBits[0] |= 1 << 1
	bitCur[0] = 2

	// Pass 2: stream directly into the final nodes, bitmap, and leaves slices.
	prev = ""
	for idx := start; idx < len(dict); idx++ {
		s := dict[idx]
		lcp := 0
		if idx > start {
			lcp = commonPrefixLen(prev, s)
			if lcp == len(s) && len(s) == len(prev) {
				continue
			}
		}
		prev = s
		n := len(s)
		for d := lcp; d < n; d++ {
			// Leave a 0-bit in parent's level for this child edge.
			bitCur[d]++
			// Write child edge byte and emit its opening 1-bit at depth d+1.
			nc := nodeCur[d+1]
			nodesBuf[nc] = s[d]
			nodeCur[d+1] = nc + 1

			bc := bitCur[d+1]
			bmBits[bc>>6] |= uint64(1) << (uint(bc) & 63)
			bitCur[d+1] = bc + 1
		}
		leafPos := nodeCur[n] - 1
		lvBits[leafPos>>6] |= uint64(1) << (uint(leafPos) & 63)
	}

	// Sentinel 1-bit terminating the last node's child list.
	bmBits[bitOff>>6] |= uint64(1) << (uint(bitOff) & 63)

	ret.nodes = unsafe.String(&nodesBuf[0], totalNodes)
	ret.padded = true
	ret.bitmap.bits = bmBits
	ret.leaves.bits = lvBits
	ret.initTransient()
	return ret
}

// commonPrefixLen returns the length of the longest common byte prefix of a and b.
// Uses endian-safe 8-byte SWAR loads (single 64-bit load on amd64 and arm64).
func commonPrefixLen(a, b string) int {
	n := min(len(a), len(b))
	i := 0
	if n >= 8 {
		sa := unsafe.Slice(unsafe.StringData(a), n)
		sb := unsafe.Slice(unsafe.StringData(b), n)
		for ; i <= n-8; i += 8 {
			diff := binary.LittleEndian.Uint64(sa[i:]) ^ binary.LittleEndian.Uint64(sb[i:])
			if diff != 0 {
				return i + bits.TrailingZeros64(diff)>>3
			}
		}
	}
	for i < n && a[i] == b[i] {
		i++
	}
	return i
}

func (t *SuccinctTrie) setNodesPadded(src []byte) {
	if len(src) == 0 {
		t.nodes = ""
		t.padded = false
		return
	}
	buf := make([]byte, len(src)+nodesPaddingBytes)
	copy(buf, src)
	t.nodes = unsafe.String(&buf[0], len(src))
	t.padded = true
}

func (t *SuccinctTrie) initTransient() {
	t.bitmap.init()
	t.initRootTable()
}

func (t *SuccinctTrie) initRootTable() {
	t.rootTbl = nil
	if len(t.nodes) < rootTableMinNodes || t.bitmap.mr < 2 {
		return
	}
	p1, p2 := t.bitmap.selectPairScalar(1)
	if p1 < 0 || p2 < 0 {
		return
	}
	fc := p1
	ac := p2 - 1
	if fc != 1 || ac-fc < rootTableMinDegree || int(ac) > len(t.nodes) {
		return
	}
	var tbl [256]rootEntry
	for i := range tbl {
		tbl[i].node = -1
	}
	for c := fc; c < ac; c++ {
		ch := t.nodes[c]
		cp1, cp2 := t.bitmap.selectPairScalar(c + 1)
		if cp1 < 0 {
			tbl[ch] = rootEntry{
				node: c,
				leaf: true,
			}
		} else {
			tbl[ch] = rootEntry{
				node:           c,
				firstChild:     cp1 - c,
				afterLastChild: cp2 - c - 1,
				leaf:           t.leaves.getBit(c),
			}
		}
	}
	t.rootTbl = &tbl
}

// Root returns the root node of the trie.
func (t *SuccinctTrie) Root() Node {
	p1, p2 := t.bitmap.selectPair(1)
	if p1 < 0 {
		return Node{
			leaf: t.leaves.getBit(0),
			trie: t,
		}
	}
	return Node{
		firstChild:     p1,
		afterLastChild: p2 - 1,
		leaf:           t.leaves.getBit(0),
		trie:           t,
	}
}

// Exists reports whether n refers to a node in a trie.
func (n Node) Exists() bool {
	return n.trie != nil
}

// Size returns the number of immediate child nodes of n.
func (n Node) Size() int {
	return int(n.afterLastChild - n.firstChild)
}

// Leaf reports whether n corresponds to a complete dictionary entry.
func (n Node) Leaf() bool {
	return n.leaf
}

// Children returns the sorted edge bytes for n's immediate children.
// n must be a valid node (n.Exists() == true).
func (n Node) Children() string {
	return n.trie.nodes[n.firstChild:n.afterLastChild]
}

func (n Node) next(node int32) Node {
	if node >= n.afterLastChild || node < 0 {
		return Node{}
	}

	p1, p2 := n.trie.bitmap.selectPair(node + 1)
	firstChild := p1 - node
	if firstChild < 0 {
		return Node{
			leaf: true,
			trie: n.trie,
		}
	}
	return Node{
		firstChild:     firstChild,
		afterLastChild: p2 - node - 1,
		leaf:           n.trie.leaves.getBit(node),
		trie:           n.trie,
	}
}

// Next returns the child reached by byte b. The returned node may be invalid;
// call Exists to determine whether the edge was present.
func (n Node) Next(b byte) Node {
	if !n.Exists() || n.afterLastChild <= n.firstChild {
		return Node{}
	}
	return n.next(n.trie.indexByte(n.firstChild, n.afterLastChild, b))
}

// Search follows every byte in s from n and returns the final node.
// Returns n unchanged when s is empty, or an invalid Node (Exists() == false)
// when no path matches s.
func (n Node) Search(s string) Node {
	if !n.Exists() || len(s) == 0 {
		return n
	}
	t := n.trie
	fc, ac := n.firstChild, n.afterLastChild
	if ac <= fc {
		return Node{}
	}

	// Root fast-dispatch table: node 0 is uniquely identified by firstChild == 1
	// whenever root has children (since all depth-2 children start at >= 1+deg).
	if fc == 1 && t.rootTbl != nil {
		e := &t.rootTbl[s[0]]
		if e.node < 0 {
			return Node{}
		}
		if len(s) == 1 {
			return Node{
				trie:           t,
				firstChild:     e.firstChild,
				afterLastChild: e.afterLastChild,
				leaf:           e.leaf,
			}
		}
		fc, ac = e.firstChild, e.afterLastChild
		if ac <= fc {
			return Node{}
		}
		s = s[1:]
	}

	var k int32
	if t.padded {
		k, fc, ac = searchArch(t, fc, ac, s)
	} else {
		k, fc, ac = searchScalar(t, fc, ac, s)
	}
	if k < 0 {
		return Node{}
	}
	return Node{
		trie:           t,
		firstChild:     fc,
		afterLastChild: ac,
		leaf:           t.leaves.getBit(k),
	}
}

func (t *SuccinctTrie) indexByte(l, r int32, b byte) int32 {
	if t.padded {
		return indexByteArch(t.nodes, l, r, b)
	}
	return indexByteScalar(t.nodes, l, r, b)
}

func indexByteScalar(nodes string, l, r int32, b byte) int32 {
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
	r--
	for r-l >= 15 {
		k := (l + r) >> 1
		v := nodes[k]
		if v == b {
			return k
		} else if v > b {
			r = k - 1
		} else {
			l = k + 1
		}
	}
	for i := l; i <= r; i++ {
		if nodes[i] == b {
			return i
		}
	}
	return -1
}

func searchScalar(t *SuccinctTrie, fc, ac int32, s string) (int32, int32, int32) {
	nodes := t.nodes
	bm := &t.bitmap
	var k int32 = -1
	for i := 0; i < len(s); i++ {
		b := s[i]
		n := ac - fc
		if n == 1 {
			if nodes[fc] != b {
				return -1, 0, 0
			}
			k = fc
		} else {
			k = indexByteScalar(nodes, fc, ac, b)
			if k < 0 {
				return -1, 0, 0
			}
		}
		p1, p2 := bm.selectPairScalar(k + 1)
		if p1 < 0 {
			if i+1 < len(s) {
				return -1, 0, 0
			}
			return k, 0, 0
		}
		fc = p1 - k
		ac = p2 - k - 1
	}
	return k, fc, ac
}

func searchPrefixScalar(t *SuccinctTrie, fc, ac int32, key string) int {
	nodes := t.nodes
	bm := &t.bitmap
	leaves := &t.leaves
	matched := 0
	for i := 0; i < len(key); i++ {
		b := key[i]
		n := ac - fc
		var k int32
		if n == 1 {
			if nodes[fc] != b {
				break
			}
			k = fc
		} else {
			k = indexByteScalar(nodes, fc, ac, b)
			if k < 0 {
				break
			}
		}
		if leaves.getBit(k) {
			matched = i + 1
		}
		if i+1 < len(key) {
			p1, p2 := bm.selectPairScalar(k + 1)
			if p1 < 0 {
				break
			}
			fc = p1 - k
			ac = p2 - k - 1
		}
	}
	return matched
}

// SearchPrefix returns the length of the longest stored entry reachable from
// cur that is a prefix of key (0 if none matches or key is empty).
// For example, with entry "xx.yy" at the root, SearchPrefix returns 5 for
// "xx.yy" and "xx.yy.zz", and 0 for "xx" or "bb".
func (cur Node) SearchPrefix(key string) (matchedLength int) {
	if !cur.Exists() || len(key) == 0 {
		return 0
	}
	t := cur.trie
	fc, ac := cur.firstChild, cur.afterLastChild
	if ac <= fc {
		return 0
	}

	if fc == 1 && t.rootTbl != nil {
		e := &t.rootTbl[key[0]]
		if e.node < 0 {
			return 0
		}
		if e.leaf {
			matchedLength = 1
		}
		if len(key) == 1 || e.afterLastChild <= e.firstChild {
			return matchedLength
		}
		var sub int
		if t.padded {
			sub = searchPrefixArch(t, e.firstChild, e.afterLastChild, key[1:])
		} else {
			sub = searchPrefixScalar(t, e.firstChild, e.afterLastChild, key[1:])
		}
		if sub > 0 {
			return 1 + sub
		}
		return matchedLength
	}

	if t.padded {
		return searchPrefixArch(t, fc, ac, key)
	}
	return searchPrefixScalar(t, fc, ac, key)
}

// Size returns the number of unique dictionary entries in the trie.
func (t *SuccinctTrie) Size() int {
	return t.size
}

type wrapSuccinctTrie struct {
	BitmapBits []uint64
	LeavesBits []uint64
	Nodes      string
	Size       int
}

// Marshal writes the trie to writer using encoding/gob.
func (v *SuccinctTrie) Marshal(writer io.Writer) error {
	w := wrapSuccinctTrie{v.bitmap.bits, v.leaves.bits, v.nodes, v.size}

	enc := gob.NewEncoder(writer)
	return enc.Encode(w)
}

// Unmarshal decodes a trie written by Marshal, validating LOUDS invariants
// before replacing v. If decoding or validation fails, v is left unchanged.
func (v *SuccinctTrie) Unmarshal(reader io.Reader) error {
	w := wrapSuccinctTrie{}

	dec := gob.NewDecoder(reader)
	if err := dec.Decode(&w); err != nil {
		return err
	}

	if w.Size < 0 || len(w.Nodes) > maxTrieNodes {
		return errors.New("sutrie: invalid serialized trie size")
	}

	// Trim trailing zero words before checking bitmap bounds so bitset.init()
	// can never overflow signed int32 in ranks, mr, or l<<6.
	bmBits := trimTrailingZeroWords(w.BitmapBits)
	lvBits := trimTrailingZeroWords(w.LeavesBits)

	// Build into a temporary value so v is left unmodified if validation fails.
	var tmp SuccinctTrie
	tmp.size = w.Size

	m := len(w.Nodes)
	if m == 0 {
		// Only a completely empty zero-value SuccinctTrie{} may have empty Nodes.
		if len(bmBits) != 0 || len(lvBits) != 0 || w.Size != 0 {
			return errors.New("sutrie: malformed serialized trie (empty nodes with non-empty data)")
		}
		tmp.bitmap.init()
		*v = tmp
		return nil
	}

	// A valid LOUDS bitmap for m nodes has its sentinel 1-bit at <= 2*m, so
	// trimmed BitmapBits must fit within (2*m)>>6 + 1 words (<= math.MaxInt32>>6).
	maxBitmapWords := (2*m)>>6 + 1
	if len(bmBits) > maxBitmapWords {
		return errors.New("sutrie: malformed serialized bitmap (exceeds node capacity)")
	}
	maxLeavesWords := (m-1)>>6 + 1
	if len(lvBits) > maxLeavesWords {
		return errors.New("sutrie: malformed serialized leaves (exceeds node capacity)")
	}

	tmp.bitmap.bits = bmBits
	tmp.leaves.bits = lvBits
	tmp.bitmap.init()

	// Enforce the O(1) LOUDS Memory-Safety Certificate (formally proved in
	// verification/SutrieProofs.lean: louds_memory_safety_certificate):
	// For M = len(Nodes) >= 1, requiring mr >= M+1, select1(1) >= 1, and
	// select1(M+1) <= 2*M guarantees that EVERY node u in [0, M) has valid
	// consecutive 1-bits select1(u+1), select1(u+2) within bitmap.bits and
	// child range 1 <= firstChild(u) <= afterLastChild(u) <= M.
	m32 := int32(m)
	if tmp.bitmap.mr < m32+1 {
		return errors.New("sutrie: malformed serialized bitmap (insufficient set bits)")
	}
	if tmp.bitmap.selects(1) < 1 {
		return errors.New("sutrie: malformed serialized bitmap (invalid root bit)")
	}
	if pLast := tmp.bitmap.selects(m32 + 1); pLast < 0 || pLast > 2*m32 {
		return errors.New("sutrie: malformed serialized bitmap (child range out of bounds)")
	}

	buf := make([]byte, m+nodesPaddingBytes)
	copy(buf, w.Nodes)
	tmp.nodes = unsafe.String(&buf[0], m)
	tmp.padded = true

	tmp.initRootTable()
	*v = tmp
	return nil
}

func trimTrailingZeroWords(words []uint64) []uint64 {
	i := len(words)
	for i > 0 && words[i-1] == 0 {
		i--
	}
	return words[:i]
}

type bitset struct {
	bits  []uint64
	ranks []int32
	sl    []int32
	sel16 []int32 // populated on arm64 (instead of ranks+sl) for zero-ranks direct select
	mr    int32
}

func (b *bitset) setBit(pos int, value bool) {
	for pos>>6 >= len(b.bits) {
		b.bits = append(b.bits, 0)
	}
	if value {
		b.bits[pos>>6] |= uint64(1) << (pos & 63)
	} else {
		b.bits[pos>>6] &^= uint64(1) << (pos & 63)
	}

	b.ranks = nil
	b.sl = nil
	b.sel16 = nil
}

func (b *bitset) getBit(pos int32) bool {
	if pos>>6 >= int32(len(b.bits)) {
		return false
	}

	return b.bits[pos>>6]&(uint64(1)<<(pos&63)) > 0
}

func (b *bitset) init() {
	for i := len(b.bits) - 1; i >= 0 && b.bits[i] == 0; i-- {
		b.bits = b.bits[:i]
	}
	b.initSelectIndex()
}

func (b *bitset) initRankSelectIndex() {
	b.sel16 = nil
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
	return b.selectsScalar(nth)
}

func (b *bitset) selectsRankScalar(nth int32) int32 {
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

func (b *bitset) selectPair(nth int32) (int32, int32) {
	if nth <= 0 || nth >= b.mr {
		return b.selects(nth), -1
	}
	return selectPairArch(b, nth)
}

func (b *bitset) selectPairScalar(nth int32) (int32, int32) {
	return b.selectPairScalarArch(nth)
}

func (b *bitset) selectPairRankScalar(nth int32) (int32, int32) {
	if nth <= 0 || nth >= b.mr {
		return b.selectsRankScalar(nth), -1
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

// precomp maps (rank<<8 | byteVal) to the 0-indexed position of the rank-th
// set bit in byteVal (both 0-indexed). Populated once at package init.
var precomp [2048]byte

func init() {
	for b := 0; b < 256; b++ {
		rank := 0
		for bit := 0; bit < 8; bit++ {
			if b&(1<<bit) != 0 {
				precomp[rank<<8|b] = byte(bit)
				rank++
			}
		}
	}
}

// nthSet returns the 0-indexed bit position of the n-th set bit in v (0-indexed)
// using Vigna's branchless broadword byte-prefix sum and precomp lookup.
func nthSet(v uint64, n uint8) uint8 {
	s := v - ((v & 0xaaaaaaaaaaaaaaaa) >> 1)
	s = (s & 0x3333333333333333) + ((s >> 2) & 0x3333333333333333)
	s = ((s + (s >> 4)) & 0x0f0f0f0f0f0f0f0f) * 0x0101010101010101

	r := uint64(n) * 0x0101010101010101
	leq := ((r | 0x8080808080808080) - s) & 0x8080808080808080
	byteIdx := uint8(((leq >> 7) * 0x0101010101010101) >> 56)
	shift := byteIdx << 3
	rem := n - uint8((s<<8)>>shift)
	return precomp[uint64(rem)<<8|(v>>shift)&0xff] + shift
}
