# Structural comparison gate

Run `sh tests/bootstrap/proofs/derivation-comparison/run.sh` from the repository
root on macOS arm64, Linux x86-64, or Windows x64 (Git Bash). An `omega`
compiler binary (`OMEGA_BIN` or `target/release/omega`) and the selected
checked-in Alpha seed are required; macOS also requires `codesign`.
Providing a portable entry point does not imply Windows runtime validation.

This gate tests [COMPARISON.md](../checker/COMPARISON.md). It assembles the
canonical checker implementation once; each test program concatenates
`diagnostic.gamma`, one file from `entries/`, and that implementation.
`source.tsv` pins each composition in `fixtures/fixtures.omg` order. The gate-local
prefix files are pinned in `tests/bootstrap/proofs/sources_env.sh` and verified
by `require_derivation_comparison_prefixes_identity` before packing:

| file | bytes | SHA-256 |
| --- | --- | --- |
| `diagnostic.gamma` | 2,999 | `84e7a38014645379516949ce58fb9fb6f93ef87abb6b2bd2539b1f5795ccccd3` |
| `entries/budget.gamma` | 569 | `335eb658f739240d4b5f6101562872c158b8cf04ceeeb16c7ac7ef63eb04aca4` |
| `entries/invalid.gamma` | 750 | `9eee13b41741dafed34df7c3eed902c4fa1d26a4dc3cf2fdf6083250249a2a8d` |
| `entries/pending.gamma` | 420 | `ff3cb286d0946d8930013783020ab39d99174f4c522878f88da79fcfbf6e170a` |
| `entries/resume.gamma` | 655 | `e496e6a604c1a461952a8ca38c317bf90cb28a44d74a24a449280c67cf5d92f3` |
| `entries/retention.gamma` | 1,017 | `7a84754c984ca008e8408210cbc2be2710bdb459fa851a66a676bbe854f2a94a` |
| `entries/root.gamma` | 390 | `8f4783644bc40aa45a1f58a1bdc4a11d7a1022e5f6e2d0f61a40fb0dc33ef1ad` |
| `entries/session.gamma` | 368 | `8f1ea6dd838b0c770cdfc56d745a1bfa7f493fef677118378d376bc103a47a4b` |
| `entries/witness.gamma` | 349 | `2ba9d62188b05e802231ab0da5be0add5751e866bb2b4a2342d1a7019ccc0375` |

No functions are extracted. Host code only encodes literal wire fields, frames
inputs, and checks exact output bytes; it never walks terms to decide equality
or builds semantic proofs.

Every entry checks Grounded first and passes earlier failures through unchanged.
Compared outputs tag 6 plus Boolean and cumulative steps as two little-endian
u64 words (17 bytes); failures output tag 1 or 2 plus four u64 words (33 bytes).
Exit status zero and empty stderr are required. A false Compared result means
the terms differ syntactically, not a rejection. Definitions are not evaluated:
`identity(zero)` and `zero` differ here even though unfolding can equate them.

Test entries:

| Entry | Comparison sequence |
| --- | --- |
| `root` | Checked owner left/right roots; one output. |
| `session` | Roots, repeated ordered pair, reversed pair; one threaded session. |
| `witness` | Left owner root vs. last global ID, repeated and reversed. |
| `retention` | Fixed `(6,7)`, `(3,4)`, `(6,7)`, `(4,3)`; cumulative 6/8/12/16 steps prove child memo retention and no false-parent memo. |
| `invalid` | Checked root values 1/2/3 select operands 0/N+1/1; one failing call at literal offsets 701/709. |
| `budget` | Seeded reservation reaches 67,108,858, then three same-ID calls reach 67,108,864; right root 1 picks invalid IDs, root 2 picks the next valid call. Outputs exact-bound result, then failure. |
| `resume` | Seeded reservation plus one same-ID call reach 67,108,862, one head mismatch reaches 67,108,863; the next visit fits, then terminal resume fails. |
| `pending` | Seeded reservation plus one same-ID call reach 67,108,862, then two distinct unary parents share one child; parent and child visits fit, then parent resume fails. |

Every returned session threads forward without restarting or continuing after
failure. Invalid IDs reject before identity shortcuts and exhausted budgets.
The last two entries emit no Boolean or session for the interrupted call;
`resume` emits only its earlier mismatch before failing. Selector roots add no
request fields and are not part of the production comparison API.

The gate runs 39 vectors once each: 33 small vectors with 60-second watchdogs
and six larger ones with 600-second watchdogs. The Gamma entries keep their
in-process repeated comparisons and session reuse. Large inputs include two
distinct 46,484-node chains (92,968 steps) and separately encoded 1,024-level
shared DAGs (4,094 steps), matching the visit/resume cost model: two steps per
unary node, two for the shared nullary base, and four per binary level because
the second child hits the memo. Neither host code nor the checker recursively
expands trees.

Coverage spans ordered children, same-head differing suffixes, tag and symbol
mismatches, duplicate subtrees, cross-owner/witness keys, reversed memo keys,
unrecorded failed parents, and earlier layout, formation, and ground failures.
Host timeouts and evaluator crashes are not comparison verdicts. This gate does
not test substitution, verify proof rows, or accept the full Beta certificate.
