module github.com/nobekanai/sutrie/bench

go 1.21

replace github.com/nobekanai/sutrie => ..

require (
	github.com/armon/go-radix v1.0.0
	github.com/derekparker/trie v0.0.0-20230829180723-39f4de51ef7d
	github.com/hashicorp/go-immutable-radix/v2 v2.1.0
	github.com/ikawaha/dartsclone v1.0.0
	github.com/nobekanai/sutrie v0.0.0
	github.com/plar/go-adaptive-radix-tree/v2 v2.0.4
)

require (
	github.com/hashicorp/golang-lru/v2 v2.0.0 // indirect
	golang.org/x/sys v0.0.0-20181213200352-4d1cda033e06 // indirect
)
