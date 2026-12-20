# Checked template substitution gate

Run `sh tests/bootstrap/proofs/derivation-substitution/run.sh` from the repository
root on macOS arm64, Linux x86-64, or Windows x64 (Git Bash). An `omega`
compiler binary (`OMEGA_BIN` or `target/release/omega`) and the selected
checked-in Alpha seed are required; macOS also requires `codesign`.
Providing a portable entry point does not imply Windows runtime validation.

This gate tests [SUBSTITUTION.md](../checker/SUBSTITUTION.md) on top of
[COMPARISON.md](../checker/COMPARISON.md). It assembles the production checker
once; each diagnostic concatenates `diagnostic.gamma`, one `entries/<name>.gamma`
file, and that closure. `source.tsv` pins each composition in `fixtures/fixtures.omg`
order. Gate-local prefix files are pinned in
`tests/bootstrap/proofs/sources_env.sh` and verified by
`require_derivation_substitution_prefixes_identity` before packing:

| file | bytes | SHA-256 |
| --- | --- | --- |
| `diagnostic.gamma` | 1,638 | `3b312fed1fc8a87293c04102e55e247c342109594b89483b19a5e717251e2d9d` |
| `entries/budget.gamma` | 864 | `08fa1b7b60291529108122ff06d652cd45e92f08867bad8c132dcb643c4baede` |
| `entries/bulk.gamma` | 1,030 | `376603ce42d18ed36d637b08b142ae7eb355c7a8faa9eb456ce5bcf78ac8fad1` |
| `entries/case.gamma` | 213 | `ca69d2d53087b8fd1ddf74ff8cdc7c362cc590a9a3637cad9b018d0d12b9b349` |
| `entries/clause.gamma` | 333 | `6b2b2e30a2f5c2e473b32c64069ddd8269f1d97bf76b13d8c99417860af3b596` |
| `entries/invalid.gamma` | 622 | `b2263856681d7bb35e47d9603cb0302ddd0499ede5a8ab0620501e62ce6fbfbf` |
| `entries/retention.gamma` | 714 | `3361c3bec3523f6efe65f7128b512a9275462e225e63f8fc78266b47e35ecf54` |
| `entries/root.gamma` | 213 | `e45f7f499e2bd67dde939e2a80ad4ca5d75778d94b22c94570f3ed52a1615263` |
| `entries/session.gamma` | 1,003 | `65f9a5a88735fc72aa8baba81500738305ff5e8d1515300bed0cad39eb090201` |
| `entries/witness.gamma` | 306 | `5b199af8fd19f3f93c5235182b32917d250ffb978845a18937da92d08f5fd860` |

Host code reuses only the layout gate's literal field encoder; it never decodes
terms, builds binding maps, substitutes templates, or decides equality.

Every entry calls ground validation first and passes failures through unchanged,
then threads one session forward without resuming failed sessions. Compared
outputs tag 6 plus Boolean and cumulative work as two little-endian u64 values
(17 bytes); Rejected and Incomplete output tag 1 or 2 plus four u64 fields (33
bytes). Exit status zero and empty stderr are required. False means the
substituted template differs syntactically, not malformed proof data. Proof
semantics stay unchecked, though physical proof layout errors still reject.

Test entries and caller offsets:

| Entry | Source-owned calls |
| --- | --- |
| `root`, `case` | Unfold checked owner roots with ordinal 1 or 2; offsets 901/902/903 for left/right/clause. |
| `clause` | Same roots with ordinal equal to right-root ID minus 1, testing invalid local ordinals. |
| `invalid` | Checked root selectors 1/2/3 pick operands 0/N+1/1, then run one unfolding call. |
| `witness` | Unfold global N against N−1 (final witness function against preceding witness target). |
| `session` | Unfold 2→1; structurally compare 2/1; unfold 4→1 then 4→3. Expected cumulative outcomes: true 7 / false 8 / false 13 / true 20. |
| `retention` | Unfold 6→7, compare ground 3/4, unfold 6→7 again. Expected: false 14 / true 16 / false 28. |
| `bulk` | Right-root selector 1 starts empty, 2 reserves 67108864, 3 reserves 1; left-root selector picks the next amount at offset 907. |
| `budget` | Reserve a fixed amount, then unfold identity 2→1; selectors 5/6 replace left/right operand with 0. An exact-limit unfolding is followed by a 1-unit reserve at 907. |

Bulk left-root selectors 1..8 pass `0`, `-1`, `2147483648`, `2147483647`,
`67108864`, `67108865`, `1`, and `INT64_MIN`. Invalid amounts reject with code
11 even after exhaustion. Requesting the maximum valid amount after one used
unit reports 2,147,483,648 without truncation. These selectors coordinate tests
over checked root IDs and do not change the request format.

Expected step counts, derived directly from the spec:

- Mode-0 identity with one variable row costs 7: ordinal 1 + index 2 + template
  visit/resume 2 + ground identity check 2. A constant costs 5.
- Mode-1 ordinal-2 variable costs 8 (constructor ID may be 3); a two-row table
  using an unselected parameter costs 9.
- A false template keeps completed ground-child memo entries, while each new
  unfolding starts a fresh clause/binding-local memo. Definitional equality
  never populates the structural `(left,right)` memo.
- Pre-reserving 67108857 lets identity unfolding finish at 67108864. At
  67108858, variable comparison reaches the limit and final template resume
  fails. At 67108863, index bulk reservation requests 67108866; at 67108864,
  clause scanning fails at offset 903. Invalid IDs still reject first.
- A 46,484-row unary template with variable base costs `3T+4 = 139456`
  (1,859,508-byte request); a 1,024-row shared binary DAG costs `5T+2 = 5122`
  (49,312-byte request). Neither expands trees on host or native stacks.

The gate runs 59 vectors once each: 57 small vectors with 60-second watchdogs
and two large ones with 600-second watchdogs. The Gamma entries keep in-process
unfolding and session reuse. Watchdogs are host limits, not language bounds or
checker refusals. Coverage spans mode 0 and mode 1, local clause ordinals,
constructor-child and other-parameter bindings, wrong target children,
constructor/function heads, cross-space ID collisions, environment changes,
witness rows, layout-error forwarding, and semantically invalid but physically
valid proof rows. This gate does not check full proofs or accept the Beta
encoding certificate.
