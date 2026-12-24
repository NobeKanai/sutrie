# sutrie

`sutrie` is an immutable, succinct LOUDS byte trie in Go with zero external dependencies. It packs tree topology into flat bitsets and sorted edge bytes—using less RAM than the raw input strings with almost no heap objects for GC—while delivering fast, zero-allocation exact and longest-prefix lookups.

Ideal for large, mostly-static dictionaries: reversed domain lists, routing prefixes, protocol keywords, and content filters. There are no mutations after construction; read-only traversal is concurrency-safe without locking.

On `amd64`, lookups dispatch at init across three assembly tiers (Hybrid AVX2+BMI2, SSE2+BMI2, and baseline SSE2+Broadword with automatic AMD Zen 1/2 & Hygon slow-`PDEP` fallback); on `arm64`, lookups use a baseline ARMv8.0-A NEON + zero-ranks packed `sel16` assembly backend with no runtime feature dispatch required. Both assembly backends are formally verified with Z3 SMT and Lean 4 (see [`verification/`](verification/README.md)). Other architectures use a portable branchless broadword scalar backend.

## Install

Requires **Go 1.21+**.

```bash
go get github.com/nobekanai/sutrie@latest
```

## Usage

```go
keys := []string{"hat", "is", "it", "a"}
root := sutrie.BuildSuccinctTrie(keys).Root()

root.Search("hat").Leaf()    // true
root.Search("ha").Exists()   // true (internal prefix, Leaf() == false)
root.Search("miss").Exists() // false
root.SearchPrefix("hatt")    // 3 ("hat")
root.Children()              // "ahi"
```

- **Construction**: `BuildSuccinctTrie(dict)` sorts `dict` in place (`slices.Sort`, ascending byte order); `BuildSuccinctTrieSorted(dict)` reads pre-sorted input without modifying or validating it. Duplicate keys are deduplicated, empty strings are supported, and strings are indexed as raw UTF-8 bytes (up to `math.MaxInt32/2 - 32` nodes).
- **Traversal**: `Node` is a lightweight value handle safe to copy across goroutines. Check `Exists()` before calling `Children()` or continuing from an optional `Next(b)`/`Search(s)`. `SearchPrefix(key)` returns the byte length of the longest stored entry under the node that prefixes `key` (`0` if none).
- **Suffix / Domain Matching**: Reverse keys byte-for-byte before building (e.g., `"example.com"` → `"moc.elpmaxe"`) to turn suffix matching into standard prefix traversal.

## Serialization

`Marshal(io.Writer)` and `Unmarshal(io.Reader)` use `encoding/gob`. `Unmarshal` validates LOUDS structural invariants before replacing the receiver (leaving it untouched on error):

```go
var buf bytes.Buffer
if err := trie.Marshal(&buf); err != nil {
	return err
}

var restored sutrie.SuccinctTrie
if err := restored.Unmarshal(&buf); err != nil {
	return err
}
```

## Benchmarks

Comparative benchmarks live in the isolated [`bench/`](bench/) module so the root package stays dependency-free. They load the first 100,000 unique reversed domains from [1Hosts Xtra `domains.txt`](https://raw.githubusercontent.com/badmojr/1Hosts/refs/heads/master/Xtra/domains.txt) (place at repo root or set `SUTRIE_BENCH_DOMAINS`):

```bash
go test ./...
go test -C bench -run '^$' -bench BenchmarkMemoryFootprint -benchtime=1x
go test -C bench -run '^$' -bench 'Benchmark(Build|Search|Marshal)' -benchmem -count=5
```

Medians of 5 runs on Linux `amd64` (Intel Core i5-13500, Go 1.26.12; `[]byte`-keyed libraries use pre-converted queries outside timed loops):

### Memory Footprint & Build (100,000 reversed domains)

| Implementation | Retained Heap | B/key | Heap Objects | Build Time | Build Allocs |
| --- | ---: | ---: | ---: | ---: | ---: |
| **`sutrie` (sorted)** | **1.00 MiB** | **10.5** | **8** | **5.08 ms** | **7** (1.00 MiB) |
| **`sutrie` (unsorted)** | **1.00 MiB** | **10.5** | **8** | **20.3 ms** | **7** (1.00 MiB) |
| `dartsclone` (Double-Array, sorted) | 3.29 MiB | 34.5 | 19 | 1,288 ms | 5,982,873 (1.65 GiB) |
| *Raw `[]string` input (reference)* | *3.96 MiB* | *41.5* | *96,604* | — | — |
| `map[string]struct{}` | 5.78 MiB | 60.6 | 96,878 | 3.35 ms | 257 (3.33 MiB) |
| `plar/go-adaptive-radix-tree` | 12.48 MiB | 130.8 | 377,825 | 35.9 ms | 392,946 (13.0 MiB) |
| `armon/go-radix` | 13.98 MiB | 146.6 | 366,347 | 32.1 ms | 460,772 (16.5 MiB) |
| `hashicorp/go-immutable-radix` | 42.54 MiB | 446.0 | 615,843 | 100.8 ms | 897,737 (60.8 MiB) |
| `derekparker/trie` | 191.1 MiB | 2,004 | 2,205,926 | 201.3 ms | 2,123,052 (191.2 MiB) |

Serialized `sutrie` (`gob`) size: **0.83 MiB** (**8.7 B/key**), `Marshal` **0.54 ms**, `Unmarshal` **0.70 ms**.

### Query Latency (10,000+ pseudo-random queries, 0 allocs/op except noted)

| Implementation | Exact Hit | Exact Miss | Exact Mixed | Longest Prefix | Parallel Mixed (20T) |
| --- | ---: | ---: | ---: | ---: | ---: |
| **`sutrie`** | **318 ns** | **152 ns** | **225 ns** | **201 ns** | **16.6 ns** |
| `dartsclone` | 74.1 ns | 51.9 ns | 56.4 ns | 100 ns* | 5.05 ns |
| `plar/go-adaptive-radix-tree` | 421 ns | 158 ns | 214 ns | — | 19.9 ns |
| `armon/go-radix` | 447 ns | 229 ns | 273 ns | 254 ns | 25.6 ns |
| `hashicorp/go-immutable-radix` | 685 ns | 218 ns | 276 ns | 249 ns | 26.5 ns |
| `derekparker/trie` | 1,405 ns† | 570 ns† | 747 ns† | — | 79.0 ns† |
| `map[string]struct{}` *(no prefix)* | 16.8 ns | 23.2 ns | 20.4 ns | — | 2.98 ns |

*\* `dartsclone` `CommonPrefixSearchCallback` allocates 24 B (2 allocs/op); † `derekparker/trie` allocates 18–25 B/op.*

### ARM64 (`sutrie` on macOS `darwin/arm64`, Apple M3 Pro, Go 1.27.5, medians of 5 runs)

| Retained Heap | Heap Objects | Build (Sorted / Unsorted) | Exact Hit | Exact Miss | Exact Mixed | Longest Prefix | Parallel Mixed (11T) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **1.07 MiB** (11.3 B/key) | **6** | **3.53 ms** / **15.4 ms** (6 allocs) | **342 ns** | **175 ns** | **245 ns** | **216 ns** | **29.0 ns** |

Serialized `sutrie` (`gob`) size: **0.89 MiB** (**9.3 B/key**), `Marshal` **0.29 ms**, `Unmarshal` **0.46 ms**.

**Positioning**: `sutrie` uses **3.3x less RAM than a Double-Array Trie** (with **253x faster, 1,645x lighter builds**), **5.8x less RAM than `map[string]struct{}`**, and **12–190x less RAM than pointer-based radix/ART/map tries** while outperforming all pointer-based tries on `amd64` exact hits, longest-prefix search, and parallel reads. Choose `map` if you only need exact membership and have RAM to spare, or `dartsclone` if build time is offline/unconstrained and 3.3x more RAM is acceptable for maximum static lookup speed.
