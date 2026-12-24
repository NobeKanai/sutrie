package bench

import (
	"bufio"
	"bytes"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	radix "github.com/armon/go-radix"
	derektrie "github.com/derekparker/trie"
	iradix "github.com/hashicorp/go-immutable-radix/v2"
	"github.com/ikawaha/dartsclone"
	"github.com/nobekanai/sutrie"
	art "github.com/plar/go-adaptive-radix-tree/v2"
)

const (
	domainsSourceURL    = "https://raw.githubusercontent.com/badmojr/1Hosts/refs/heads/master/Xtra/domains.txt"
	benchmarkDomainCap  = 100_000
	benchmarkQueryCount = 10_000
)

type corpus struct {
	unsorted []string
	sorted   []string
	rawBytes int
}

func loadCorpus(tb testing.TB) corpus {
	tb.Helper()

	candidates := make([]string, 0, 3)
	if env := os.Getenv("SUTRIE_BENCH_DOMAINS"); env != "" {
		candidates = append(candidates, env)
	}
	candidates = append(candidates, filepath.Join("..", "domains.txt"), "domains.txt")

	var file *os.File
	var err error
	for _, p := range candidates {
		file, err = os.Open(p)
		if err == nil {
			break
		}
	}
	if file == nil {
		tb.Skipf("domains.txt not found (checked %v; set SUTRIE_BENCH_DOMAINS or download from %s)", candidates, domainsSourceURL)
	}
	defer file.Close()

	seen := make(map[string]struct{}, benchmarkDomainCap)
	unsorted := make([]string, 0, benchmarkDomainCap)
	rawBytes := 0

	scanner := bufio.NewScanner(file)
	scanner.Buffer(make([]byte, 64*1024), 1<<20)
	for scanner.Scan() && len(unsorted) < benchmarkDomainCap {
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		rev := reverseBytes(line)
		if _, dup := seen[rev]; dup {
			continue
		}
		seen[rev] = struct{}{}
		unsorted = append(unsorted, rev)
		rawBytes += len(rev)
	}
	if err := scanner.Err(); err != nil {
		tb.Fatalf("reading domains.txt: %v", err)
	}
	if len(unsorted) == 0 {
		tb.Fatal("domains.txt contains no benchmark domains")
	}

	sorted := append([]string(nil), unsorted...)
	slices.Sort(sorted)

	return corpus{
		unsorted: unsorted,
		sorted:   sorted,
		rawBytes: rawBytes,
	}
}

func reverseBytes(s string) string {
	b := []byte(s)
	for l, r := 0, len(b)-1; l < r; l, r = l+1, r-1 {
		b[l], b[r] = b[r], b[l]
	}
	return string(b)
}

func cloneStrings(src []string) []string {
	out := make([]string, len(src))
	for i, s := range src {
		out[i] = strings.Clone(s)
	}
	return out
}

func toByteSlices(ss []string) [][]byte {
	out := make([][]byte, len(ss))
	for i, s := range ss {
		out[i] = []byte(s)
	}
	return out
}

// buildFixture constructs all index structures once for lookup benchmarks.
type fixture struct {
	c        corpus
	su       *sutrie.SuccinctTrie
	suRoot   sutrie.Node
	da       dartsclone.Trie
	rad      *radix.Tree
	irad     *iradix.Tree[struct{}]
	iradRoot *iradix.Node[struct{}]
	artTree  art.Tree
	derek    *derektrie.Trie
	mapIdx   map[string]struct{}
}

func buildFixture(tb testing.TB) fixture {
	tb.Helper()
	c := loadCorpus(tb)

	su := sutrie.BuildSuccinctTrieSorted(c.sorted)

	da, err := dartsclone.BuildTRIE(c.sorted, nil, nil)
	if err != nil {
		tb.Fatalf("dartsclone.BuildTRIE failed: %v", err)
	}

	rad := radix.New()
	txn := iradix.New[struct{}]().Txn()
	artTree := art.New()
	derek := derektrie.New()
	mapIdx := make(map[string]struct{}, len(c.unsorted))

	for _, k := range c.unsorted {
		kb := []byte(k)
		rad.Insert(k, struct{}{})
		txn.Insert(kb, struct{}{})
		artTree.Insert(art.Key(kb), struct{}{})
		derek.Add(k, nil)
		mapIdx[k] = struct{}{}
	}
	irad := txn.CommitOnly()

	return fixture{
		c:        c,
		su:       su,
		suRoot:   su.Root(),
		da:       da,
		rad:      rad,
		irad:     irad,
		iradRoot: irad.Root(),
		artTree:  artTree,
		derek:    derek,
		mapIdx:   mapIdx,
	}
}

func makeQuerySets(c corpus, mapIdx map[string]struct{}) (hits, misses, mixed []string, mixedWant []bool) {
	hits = make([]string, benchmarkQueryCount)
	misses = make([]string, benchmarkQueryCount)
	mixed = make([]string, benchmarkQueryCount*2)
	mixedWant = make([]bool, benchmarkQueryCount*2)

	// Deterministic pseudo-random stride across the full corpus so lookups do not
	// hit consecutive entries in L1 cache.
	n := len(c.unsorted)
	var state uint64 = 0x9e3779b97f4a7c15
	nextIdx := func() int {
		state = state*6364136223846793005 + 1442695040888963407
		return int((state >> 33) % uint64(n))
	}

	for i := 0; i < benchmarkQueryCount; i++ {
		k := c.unsorted[nextIdx()]
		hits[i] = k

		// Half near-misses (share a real stored prefix, forcing deep traversal),
		// half short misses (fail near the root).
		var miss string
		if i%2 == 0 {
			miss = k + ".nx"
		} else {
			miss = "nx." + k
		}
		for {
			if _, ok := mapIdx[miss]; !ok {
				break
			}
			miss += "x"
		}
		misses[i] = miss

		mixed[2*i] = k
		mixedWant[2*i] = true
		mixed[2*i+1] = miss
		mixedWant[2*i+1] = false
	}
	return hits, misses, mixed, mixedWant
}

func makePrefixQueries(c corpus) []string {
	queries := make([]string, benchmarkQueryCount)
	n := len(c.unsorted)
	var state uint64 = 0x243f6a8885a308d3
	nextIdx := func() int {
		state = state*6364136223846793005 + 1442695040888963407
		return int((state >> 33) % uint64(n))
	}
	for i := 0; i < benchmarkQueryCount; i++ {
		k := c.unsorted[nextIdx()]
		switch i % 4 {
		case 0: // exact match
			queries[i] = k
		case 1: // deeper subdomain matching stored parent prefix
			queries[i] = k + ".sub.leaf"
		case 2: // truncated prefix (may match a shorter ancestor or 0)
			if len(k) > 4 {
				queries[i] = k[:len(k)/2]
			} else {
				queries[i] = k[:1]
			}
		case 3: // complete miss
			queries[i] = "zzz." + k
		}
	}
	return queries
}

// measureRetainedHeap builds a data structure from freshly cloned strings so
// that any structure retaining references to the input strings (such as map or
// radix trees) is accurately charged for those bytes, while structures that
// compress keys into flat arrays (sutrie, dartsclone) let the temporary input
// be reclaimed before measurement.
func measureRetainedHeap(build func() any) (heapBytes uint64, heapObjs uint64) {
	runtime.GC()
	runtime.GC()
	var before runtime.MemStats
	runtime.ReadMemStats(&before)

	obj := build()

	runtime.GC()
	runtime.GC()
	var after runtime.MemStats
	runtime.ReadMemStats(&after)
	runtime.KeepAlive(obj)

	if after.HeapAlloc > before.HeapAlloc {
		heapBytes = after.HeapAlloc - before.HeapAlloc
	}
	if after.HeapObjects > before.HeapObjects {
		heapObjs = after.HeapObjects - before.HeapObjects
	}
	return heapBytes, heapObjs
}

// BenchmarkMemoryFootprint measures live retained heap memory (MiB, B/key) and
// live heap object count (GC scan pressure) after construction and GC.
func BenchmarkMemoryFootprint(b *testing.B) {
	c := loadCorpus(b)
	keys := float64(len(c.unsorted))

	cases := []struct {
		name  string
		build func() any
	}{
		{
			name: "raw-keys",
			build: func() any {
				return cloneStrings(c.unsorted)
			},
		},
		{
			name: "sutrie",
			build: func() any {
				s := cloneStrings(c.sorted)
				return sutrie.BuildSuccinctTrieSorted(s)
			},
		},
		{
			name: "dartsclone",
			build: func() any {
				s := cloneStrings(c.sorted)
				da, err := dartsclone.BuildTRIE(s, nil, nil)
				if err != nil {
					b.Fatalf("dartsclone.BuildTRIE: %v", err)
				}
				return da
			},
		},
		{
			name: "map",
			build: func() any {
				s := cloneStrings(c.unsorted)
				m := make(map[string]struct{}, len(s))
				for _, k := range s {
					m[k] = struct{}{}
				}
				return m
			},
		},
		{
			name: "armon-radix",
			build: func() any {
				s := cloneStrings(c.unsorted)
				r := radix.New()
				for _, k := range s {
					r.Insert(k, struct{}{})
				}
				return r
			},
		},
		{
			name: "hashicorp-iradix",
			build: func() any {
				s := cloneStrings(c.unsorted)
				txn := iradix.New[struct{}]().Txn()
				for _, k := range s {
					txn.Insert([]byte(k), struct{}{})
				}
				return txn.CommitOnly()
			},
		},
		{
			name: "plar-art",
			build: func() any {
				s := cloneStrings(c.unsorted)
				t := art.New()
				for _, k := range s {
					t.Insert(art.Key(k), struct{}{})
				}
				return t
			},
		},
		{
			name: "derekparker-trie",
			build: func() any {
				s := cloneStrings(c.unsorted)
				t := derektrie.New()
				for _, k := range s {
					t.Add(k, nil)
				}
				return t
			},
		},
	}

	for _, tc := range cases {
		var once sync.Once
		var heapBytes, heapObjs uint64
		b.Run(tc.name, func(b *testing.B) {
			once.Do(func() {
				heapBytes, heapObjs = measureRetainedHeap(tc.build)
			})
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
			}
			b.StopTimer()
			b.ReportMetric(0, "ns/op")
			b.ReportMetric(float64(heapBytes)/(1024*1024), "MiB-heap")
			b.ReportMetric(float64(heapBytes)/keys, "B/key")
			b.ReportMetric(float64(heapObjs), "heap-objs")
		})
	}

	var wireOnce sync.Once
	var wireBytes float64
	b.Run("sutrie-gob-wire", func(b *testing.B) {
		wireOnce.Do(func() {
			tr := sutrie.BuildSuccinctTrieSorted(c.sorted)
			var buf bytes.Buffer
			if err := tr.Marshal(&buf); err != nil {
				b.Fatalf("Marshal: %v", err)
			}
			wireBytes = float64(buf.Len())
		})
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
		}
		b.StopTimer()
		b.ReportMetric(0, "ns/op")
		b.ReportMetric(wireBytes/(1024*1024), "MiB-wire")
		b.ReportMetric(wireBytes/keys, "B/key")
	})
}

func BenchmarkBuild(b *testing.B) {
	c := loadCorpus(b)
	byteKeys := toByteSlices(c.unsorted)

	b.Run("sutrie-sorted", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_ = sutrie.BuildSuccinctTrieSorted(c.sorted)
		}
	})

	b.Run("sutrie-unsorted", func(b *testing.B) {
		b.ReportAllocs()
		input := make([]string, len(c.unsorted))
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			b.StopTimer()
			copy(input, c.unsorted)
			b.StartTimer()
			_ = sutrie.BuildSuccinctTrie(input)
		}
	})

	b.Run("dartsclone", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if _, err := dartsclone.BuildTRIE(c.sorted, nil, nil); err != nil {
				b.Fatalf("dartsclone.BuildTRIE: %v", err)
			}
		}
	})

	b.Run("map", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			m := make(map[string]struct{}, len(c.unsorted))
			for _, k := range c.unsorted {
				m[k] = struct{}{}
			}
		}
	})

	b.Run("armon-radix", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			r := radix.New()
			for _, k := range c.unsorted {
				r.Insert(k, struct{}{})
			}
		}
	})

	b.Run("hashicorp-iradix", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			txn := iradix.New[struct{}]().Txn()
			for _, kb := range byteKeys {
				txn.Insert(kb, struct{}{})
			}
			_ = txn.CommitOnly()
		}
	})

	b.Run("plar-art", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			t := art.New()
			for _, kb := range byteKeys {
				t.Insert(art.Key(kb), struct{}{})
			}
		}
	})

	b.Run("derekparker-trie", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			t := derektrie.New()
			for _, k := range c.unsorted {
				t.Add(k, nil)
			}
		}
	})
}

func BenchmarkSearchExact(b *testing.B) {
	f := buildFixture(b)
	hits, misses, mixed, mixedWant := makeQuerySets(f.c, f.mapIdx)

	allTrue := make([]bool, len(hits))
	for i := range allTrue {
		allTrue[i] = true
	}
	allFalse := make([]bool, len(misses))

	workloads := []struct {
		name    string
		queries []string
		want    []bool
	}{
		{"Hit", hits, allTrue},
		{"Miss", misses, allFalse},
		{"Mixed", mixed, mixedWant},
	}

	for _, wl := range workloads {
		qBytes := toByteSlices(wl.queries)
		qn := len(wl.queries)

		b.Run(wl.name, func(b *testing.B) {
			b.Run("sutrie", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					if got := f.suRoot.Search(wl.queries[idx]).Leaf(); got != wl.want[idx] {
						b.Fatalf("sutrie Search(%q) = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})

			b.Run("dartsclone", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					id, _, err := f.da.ExactMatchSearch(wl.queries[idx])
					got := err == nil && id >= 0
					if got != wl.want[idx] {
						b.Fatalf("dartsclone ExactMatchSearch(%q) = (%d, %v), want %t", wl.queries[idx], id, err, wl.want[idx])
					}
				}
			})

			b.Run("armon-radix", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					_, got := f.rad.Get(wl.queries[idx])
					if got != wl.want[idx] {
						b.Fatalf("armon-radix Get(%q) = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})

			b.Run("hashicorp-iradix", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					_, got := f.iradRoot.Get(qBytes[idx])
					if got != wl.want[idx] {
						b.Fatalf("hashicorp-iradix Get(%q) = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})

			b.Run("plar-art", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					_, got := f.artTree.Search(art.Key(qBytes[idx]))
					if got != wl.want[idx] {
						b.Fatalf("plar-art Search(%q) = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})

			b.Run("derekparker-trie", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					_, got := f.derek.Find(wl.queries[idx])
					if got != wl.want[idx] {
						b.Fatalf("derekparker-trie Find(%q) = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})

			b.Run("map", func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					idx := i % qn
					_, got := f.mapIdx[wl.queries[idx]]
					if got != wl.want[idx] {
						b.Fatalf("map[%q] = %t, want %t", wl.queries[idx], got, wl.want[idx])
					}
				}
			})
		})
	}
}

func BenchmarkSearchPrefix(b *testing.B) {
	f := buildFixture(b)
	queries := makePrefixQueries(f.c)
	qBytes := toByteSlices(queries)
	qn := len(queries)

	// Verify exact agreement across all prefix-capable implementations before timing.
	want := make([]int, qn)
	for i, q := range queries {
		w := f.suRoot.SearchPrefix(q)
		want[i] = w

		var daLen int
		// dartsclone returns "index out of bounds" when probing past a childless
		// leaf; any prefix already delivered to the callback is valid.
		_ = f.da.CommonPrefixSearchCallback(q, 0, func(_, size int) { daLen = size })
		if daLen != w {
			b.Fatalf("prefix mismatch dartsclone(%q) = %d, sutrie = %d", q, daLen, w)
		}

		radLen := 0
		if k, _, ok := f.rad.LongestPrefix(q); ok {
			radLen = len(k)
		}
		if radLen != w {
			b.Fatalf("prefix mismatch armon-radix(%q) = %d, sutrie = %d", q, radLen, w)
		}

		iradLen := 0
		if k, _, ok := f.iradRoot.LongestPrefix(qBytes[i]); ok {
			iradLen = len(k)
		}
		if iradLen != w {
			b.Fatalf("prefix mismatch hashicorp-iradix(%q) = %d, sutrie = %d", q, iradLen, w)
		}
	}

	b.Run("sutrie", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			idx := i % qn
			if got := f.suRoot.SearchPrefix(queries[idx]); got != want[idx] {
				b.Fatalf("sutrie SearchPrefix = %d, want %d", got, want[idx])
			}
		}
	})

	b.Run("dartsclone", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			idx := i % qn
			var got int
			_ = f.da.CommonPrefixSearchCallback(queries[idx], 0, func(_, size int) { got = size })
			if got != want[idx] {
				b.Fatalf("dartsclone prefix = %d, want %d", got, want[idx])
			}
		}
	})

	b.Run("armon-radix", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			idx := i % qn
			got := 0
			if k, _, ok := f.rad.LongestPrefix(queries[idx]); ok {
				got = len(k)
			}
			if got != want[idx] {
				b.Fatalf("armon-radix LongestPrefix = %d, want %d", got, want[idx])
			}
		}
	})

	b.Run("hashicorp-iradix", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			idx := i % qn
			got := 0
			if k, _, ok := f.iradRoot.LongestPrefix(qBytes[idx]); ok {
				got = len(k)
			}
			if got != want[idx] {
				b.Fatalf("hashicorp-iradix LongestPrefix = %d, want %d", got, want[idx])
			}
		}
	})
}

func BenchmarkSearchExactParallel(b *testing.B) {
	f := buildFixture(b)
	_, _, mixed, mixedWant := makeQuerySets(f.c, f.mapIdx)
	qBytes := toByteSlices(mixed)
	qn := uint64(len(mixed))

	runPar := func(b *testing.B, lookup func(idx uint64) bool) {
		b.Helper()
		b.ReportAllocs()
		var workerID uint64
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			id := atomic.AddUint64(&workerID, 1)
			idx := (id * 997) % qn
			for pb.Next() {
				if got := lookup(idx); got != mixedWant[idx] {
					b.Fatalf("parallel lookup mismatch at %d: got %t, want %t", idx, got, mixedWant[idx])
				}
				idx++
				if idx == qn {
					idx = 0
				}
			}
		})
	}

	b.Run("sutrie", func(b *testing.B) {
		runPar(b, func(idx uint64) bool { return f.suRoot.Search(mixed[idx]).Leaf() })
	})

	b.Run("dartsclone", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			id, _, err := f.da.ExactMatchSearch(mixed[idx])
			return err == nil && id >= 0
		})
	})

	b.Run("armon-radix", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			_, ok := f.rad.Get(mixed[idx])
			return ok
		})
	})

	b.Run("hashicorp-iradix", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			_, ok := f.iradRoot.Get(qBytes[idx])
			return ok
		})
	})

	b.Run("plar-art", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			_, ok := f.artTree.Search(art.Key(qBytes[idx]))
			return ok
		})
	})

	b.Run("derekparker-trie", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			_, ok := f.derek.Find(mixed[idx])
			return ok
		})
	})

	b.Run("map", func(b *testing.B) {
		runPar(b, func(idx uint64) bool {
			_, ok := f.mapIdx[mixed[idx]]
			return ok
		})
	})
}

func BenchmarkMarshalUnmarshal(b *testing.B) {
	c := loadCorpus(b)
	tr := sutrie.BuildSuccinctTrieSorted(c.sorted)

	var encoded bytes.Buffer
	if err := tr.Marshal(&encoded); err != nil {
		b.Fatalf("Marshal: %v", err)
	}
	wire := encoded.Bytes()

	b.Run("Marshal", func(b *testing.B) {
		b.ReportAllocs()
		var buf bytes.Buffer
		buf.Grow(len(wire))
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			buf.Reset()
			if err := tr.Marshal(&buf); err != nil {
				b.Fatalf("Marshal: %v", err)
			}
		}
		b.ReportMetric(float64(len(wire))/float64(len(c.sorted)), "B/key")
	})

	b.Run("Unmarshal", func(b *testing.B) {
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			var restored sutrie.SuccinctTrie
			if err := restored.Unmarshal(bytes.NewReader(wire)); err != nil {
				b.Fatalf("Unmarshal: %v", err)
			}
		}
		b.ReportMetric(float64(len(wire))/float64(len(c.sorted)), "B/key")
	})
}
