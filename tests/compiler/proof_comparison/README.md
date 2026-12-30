# Compare proof decisions

A small change to a call can make the Omega checker lose a fact that the Rust compiler still proves. This test command runs both on standalone source files and reports differences in the first failed obligation. It checks source without running the input programs.

## Run from the repository root

Build the Rust CLI and the native test executable from the same checkout. Rebuild the executable after changing the Omega checker. It links the checkout's source-to-Psi pipeline.

```sh
mbx build --release -p omega
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
target/release/omega build --build-dir target/proof-comparison tests/compiler/proof_comparison/build.omg
target/proof-comparison/proof_comparison ./target/release/omega tests/compiler/proof_comparison/cases/*.omg
```

Check the individual rows against the expected decisions below. A zero exit code indicates agreement, not that both compilers made the intended decision.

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
| `decrease_length.omg` | Accept a smaller length under an unchanged upper bound |
| `wrong_extent.omg` | Domain violation when only the backing size bounds the length |
| `stale_extent.omg` | Domain violation after the field bound changes |
| `restore_from_field.omg` | Accept a nested capacity bound through a moved immutable subrecord |
| `wrong_source_field.omg` | Domain violation when a guard names a sibling field |
| `field_no_wrap.omg` | Accept an address and length whose sum is bounded at entry |
| `wrong_address.omg` | Precondition when a sibling address is forwarded |
| `generic_window.omg` | Accept two guarded reads and writes on both byte and word slices |
| `short_window.omg` | Bounds on the second read under a one-element contract |
| `weak_window.omg` | Precondition when only one element was checked |
| `guarded_mapping.omg` | Accept a payload after both competing cases were excluded |
| `guarded_empty_mapping.omg` | Accept the alignment check in the remaining case |
| `guarded_wrong_field.omg` | Precondition when the guard constrains the wrong field |
| `guarded_wildcard.omg` | Precondition when another variant can still reach the fallback |
| `fallback_payload.omg` | Accept a returned buffer whose size is bounded by the failed guard on the same variant |
| `fallback_missing.omg` | Domain violation without a guard establishing the bound |
| `fallback_reversed.omg` | Domain violation when the guard excludes smaller sizes instead |
| `fallback_other_field.omg` | Domain violation when the guard checks a sibling of the required field |
| `zeroed_slab.omg` | Accept a default array with a specialized extent |
| `zeroed_join.omg` | Accept default array storage in generic concatenation |
| `zeroed_nested_array.omg` | Accept a nested record containing a concrete array |
| `guarded_move.omg` | Accept the checked capacity when moving a buffer into a call |
| `wrong_run.omg` | Precondition when the branch checks a different run |
| `guarded_nested.omg` | Accept a nested bound after writing a sibling field |
| `stale_run.omg` | Precondition when the caller replaces the guarded run |
| `stale_lower.omg` | Precondition when a call replaces the checked scalar through a mutable reference |
| `width_matched.omg` | Accept the same checked modular sum |
| `width_scalar.omg` | Precondition when a wider sum can exceed its narrower checked result |
| `widened_window.omg` | Accept an unsigned field widened to the slice endpoint type |
| `wrong_window_field.omg` | Bounds when a different field selects the endpoint |
| `narrowed_window.omg` | Arithmetic overflow when a conversion loses high bits |
| `positive_alignment.omg` | Accept nonzero alignment even for empty storage |
| `reversed_alignment.omg` | Accept a lower bound on either side of an alignment comparison |
| `excluded_alignment.omg` | Precondition when a concrete alignment is forbidden |
| `untouched_scalar.omg` | Accept a checked scalar that still has its original value |
| `stale_scalar.omg` | Precondition when a call replaced the checked scalar for a direct field |
| `unconditional_step.omg` | Accept an unconditional strict decrease on the successful path |
| `nondecreasing_step.omg` | Postcondition when the callee can return the input unchanged |
| `different_step_guard.omg` | Postcondition when the callee uses a different success condition |
| `forwarded_variant_constant.omg` | Accept a forwarded result whose length matches the guarded parameter |
| `wrong_variant_constant.omg` | Postcondition when the parameter differs from the returned length |
| `short_circuit_align_or.omg` | Accept alignment proved on the false edge of a short-circuit disjunction |
| `short_circuit_align_wrong_op.omg` | Precondition when a short-circuit disjunction guards the wrong polarity |
| `short_circuit_align_ambiguous.omg` | Precondition when a short-circuit boolean join leaves alignment ambiguous |
| `swap_buffer_lower_bound.omg` | Accept mutable-parameter nested lower bound through `swap_buf` and bool-guarded callers |
| `swap_buffer_missing_guard.omg` | Postcondition when the entry lower-bound guard on the replacement record is missing |
| `swap_buffer_clobbered.omg` | Postcondition when a later call clobbers the mutable parameter after `swap_buf` |
| `bool_guarded_wrong_uncond.omg` | Postcondition when an unconditional callee ensures a different parameter than required |
| `shrink_local_copy.omg` | Accept shrinking a mutable local copied from an entry parameter |
| `shrink_local_copy_clobbered.omg` | Domain restoration refusal when shrinking a local copy without an entry bound |
| `clear_dirty_join_preserve.omg` | Accept record construction whose nested field comes from a join of preserving calls |
| `clear_dirty_join_unproved.omg` | Domain restoration refusal when one arm of a join does not preserve the nested field |
| `commit_growth_field_order.omg` | Accept record construction ordered by an entry bound between a field and a nested field |
| `commit_growth_missing_req.omg` | Domain restoration refusal when the field-to-nested-field entry requirement is missing |
| `column_set_preserves_length.omg` | Accept `old(param.field)` preservation across slice element writes from a preserving call |
| `column_set_mutates_length.omg` | Postcondition when a later write mutates the promised `old(param.field)` scalar |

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
- `embed_joined_return_disj.omg`, `embed_joined_return_disj_bad.omg`: positive/negative twin for 2-level joined-return (`OP_BLOCK_PARAM`) `EmbedEquation`, `ResultFieldIdentity`, and `EnsuresFieldBound` discharge.
- `embed_nonzero_unsigned_branch.omg`, `embed_nonzero_unsigned_branch_missing.omg`: positive/negative twin for unsigned `!(x == 0)` dominance edges feeding `residual_le_zero` and guarded `EMBED_GUARD_ATOM_ZERO` record disjunctions.
- `embed_subtract_guarded_call.omg`, `embed_subtract_guarded_call_weak.omg`: positive/negative twin for exact checked `embed(a - b)` lowering, 2-pass fixpoint guarded `EstablishedEmbed` discharge, parameter `EntryRange` bounds, and call-site `ParameterFieldBound` discharge via `embed_equations`.
- `embed_subrecord_field_bound.omg`, `embed_subrecord_field_bound_missing.omg`: positive/negative twin for subrecord/scalar `FieldBound` discharge during `OP_STRUCT_INIT` from parameter `EntryRange` bounds and active `EmbedEquation`s.
- `embed_deep_field_precond_disj.omg`, `embed_deep_field_precond_disj_bad.omg`: positive/negative twin for depth-3 plain unsigned precondition lowering, 8-step nested field resolution through destructured bindings, and cross-record `EMBED_GUARD_ATOM_ZERO` invariant transfer.
