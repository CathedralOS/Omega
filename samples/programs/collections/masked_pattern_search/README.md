# Masked pattern search

Search a borrowed byte snapshot using exact, wildcard and nibble-masked bytes.
Results carry the actual matched slice and its position, not copied bytes.
Searching one byte after a match finds overlapping windows. The authored
oracle checks three overlapping windows, an exact pattern that skips an earlier
near-match, a masked rejection, short/empty input,
an empty pattern, a start beyond the input, and untouched boundary sentinels.

```sh
omega packages update --project samples/cli/collections/masked_pattern_search --target macos_arm64 --offline --dangerously-accept-all
omega run samples/cli/collections/masked_pattern_search/main.omg
```

To compare the published native program with the interpreter, run
`./target/release/xtask sample-gate --filter samples/cli/collections/masked_pattern_search` from the repository root.

Expected exit: 0, no output. Empty patterns deliberately produce no match.
The Linux x86-64 executable exits 0 on omega-linux and matches Psi on stdout
and stderr. The previously recorded macOS ARM64 run also passed. The program
exercises cross-state returned-window custody and temporary view arguments to
structural-result calls; neither requires copying the matched bytes.
