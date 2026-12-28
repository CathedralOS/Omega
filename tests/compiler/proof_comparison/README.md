# Compare proof decisions

A small change to a call can make the Omega checker lose a fact that the Rust compiler still proves. This test command runs both on standalone source files and reports differences in the first failed obligation. It checks source without running the input programs.

## Run from the repository root

Build the Rust CLI and the native test executable from the same checkout. Rebuild the executable after changing the Omega checker. It links the checkout's source-to-Psi pipeline.

```sh
cargo build --release -p omega
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
target/release/omega build --build-dir target/proof-comparison tests/compiler/proof_comparison/build.omg
target/proof-comparison/proof_comparison ./target/release/omega tests/compiler/proof_comparison/cases/*.omg
```

The twenty-two controls should exit 0 with eight acceptances and fourteen matching refusals. Check the individual rows too.

| File | Expected from both |
| --- | --- |
| `adjacent.omg` | Accept |
| `layout.omg` | Accept for both byte and record specializations |
| `wrong_size.omg` | Precondition on the stride |
| `wrong_alignment.omg` | Precondition on the alignment |
| `returned_sum.omg` | Accept the sum of two lengths preserved by return contracts |
| `duplicated_sum.omg` | Precondition when the first length is counted twice |
| `weaker_sum.omg` | Precondition when the caller admits a sum of 2⁶⁴ |
| `result_variant.omg` | Accept a single result case through a generic call |
| `wrong_variant.omg` | Postcondition when the forwarding machine promises the other case |
| `constructor_order.omg` | Accept the length and capacity supplied by the caller |
| `reversed_order.omg` | Domain violation when the capacity bound is reversed |
| `paired_writes.omg` | Accept two writes that restore field order |
| `reversed_writes.omg` | Domain violation when the assigned values have the opposite bound |
| `buffer_extent.omg` | Accept paired writes under an unchanged nested capacity bound |
| `missing_capacity.omg` | Domain violation when the capacity bound is missing |
| `stale_capacity.omg` | Domain violation when a previous write changed the capacity |
| `forward_capacity.omg` | Accept a nested bound after writing its sibling |
| `changed_capacity.omg` | Precondition when the caller changed the bounded field |
| `missing_adjacency.omg` | Precondition |
| `bounds.omg` | Bounds |
| `overflow.omg` | Arithmetic overflow |
| `postcondition.omg` | Postcondition |

To check the [allocator regression cases](../../fixtures/contracts/pass/slab_merge), run

```sh
target/proof-comparison/proof_comparison ./target/release/omega tests/fixtures/contracts/pass/slab_merge/*.omg
```

Both allocator cases should be accepted. Start with `adjacency.omg` to isolate record forwarding from the addition in `main.omg`. Any remaining disagreement produces a nonzero status.

## Read the report

Each tab-separated row gives the comparison, Rust result, Omega result and path. The last line counts each category. Files are checked serially in argument order.

| Exit | Meaning |
| --- | --- |
| 0 | Every pair accepted or reported the same refusal kind. |
| 1 | At least one `omega-refused`, `omega-accepted` or `different-kind` result. Investigate unexpected acceptances first. |
| 2 | At least one inconclusive result, input error or usage error. This takes precedence over exit 1. |

Pass stable, self-contained `.omg` files without imports, using ordinary paths to the files. Put them in a directory without a `build.omg` file. The Rust CLI can select that file even when given a source path. The runner reports `not-standalone` if a sibling `build.omg` exists or its absence cannot be confirmed. The Rust CLI reads each file with `--check` and has a 30-second timeout. Omega reads its bytes through `parse_through_check_text` in the test process. Use a bounded outer test timeout for the batch. Use only a trusted Rust executable.

The runner recognizes Rust preconditions, postconditions, data requirements, overflow and index bounds from the first error line. Unknown diagnostics, unsupported proofs, failures before Stage 06, and process or workspace failures are inconclusive. Rerun the Rust command on a single file for its full diagnostic. Numeric Omega refusals are defined in [checked_program_verdict.omg](../../../source/subsystems/compiler/source-to-psi/representations/checked-program/checked_program_verdict.omg).

A matching refusal kind can cover different sites. Keep expected outcomes in regression tests and check which obligation failed before concluding that a case is correct.
