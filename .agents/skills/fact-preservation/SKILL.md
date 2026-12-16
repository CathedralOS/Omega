---
name: fact-preservation
disable-model-invocation: true
description: Use when explicitly asked to trace an Omega proof through native emission, run a fact-preservation iteration for a particular family, or audit existing evidence with --audit. Carry verified lessons into later iterations.
---

# Follow one proof to the executable

Read [the repository rules](../../../AGENTS.md) and the [evidence ledger](../../../wiki/development/fact_preservation.md). Use the compiler's [fact transport inventory](../../../wiki/development/fact_transport_inventory.md) to identify the producer. Check current sources before relying on a historical measurement.

## Choose the question

- Check recent PRs and ongoing claims first. With a family argument, restrict the investigation to that family. Otherwise choose an open ledger question with a plausible cost in an application. Replay its control and the closest known regression before choosing a fix.
- With `--audit`, run the saved cases, compare their controls and final bodies to the recorded revision, and report regressions or stale measurements. Keep this mode read-only unless the user asks for repairs.
- Write one falsifiable prediction. Name the exact value, carrier width, relation, point of use and the instruction or memory operation that can disappear. Identify a legal input on which doing so would break the control.

## Get a decisive result early

1. Run the smallest existing test that reaches the suspected consumer. If a helper passes while the executable still contains the work, call the default pipeline with the same input. Save the first differing output and the exact filter in the ledger.
2. Check the distinguishing input on both twins before changing production code. Reuse the same build of the compiler for fixture-only edits. If the baseline already takes the predicted shortcut, choose a case that still fails.
3. After a fix, run that filter first. If the intermediate result changes but the executable does not, follow the next boundary before adding another optimization. Once the focused result holds, batch the surrounding tests, application check, target emissions and lint. Repeat affected checks after a rebase.
4. Finish edits to compiler sources, test fixtures and the library before starting the compiler build or its integration tests. The `compiler-identity` build script watches the `source-rust` and `source/library` trees. Changing even a fixture during compilation can cause `mbx` to discard the result. Prepare extra probes in a temporary directory outside those trees and rerun any discarded build after inputs settle.
5. Finish edits to a test executable before running its suite. The fact transport telemetry test relaunches its own binary. A simultaneous rebuild can replace the file and break the child launch. If that happens, verify the executable path and rerun the suite alone.
6. When tightening a shared verifier, replay a small set of different consumers before the full suite. For an unknown input, use `widened_sum` for conversions, `generics_heavy` for shifted products and `masked_pattern_search` for hoisted lengths. A passing local mutation test only shows that the verifier caught that substitution. Check that the unchanged programs still pass at each rewrite. Run those three transport tests in a single invocation.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 1620 mbx test --locked -p compiler --test fact_transport -- tier4_native_fact_transport_widened_sum tier4_native_fact_transport_closure_gate_generics tier4_native_fact_transport_hoisted_lengths --nocapture --test-threads=2 </dev/null
```

### Count each live workload once

Save both streams from one successful [transport run](../../../wiki/development/fact_preservation.md#live-fact-accounting) in `$log`. Check the names against the ledger before adding the counts. The suite also reports each individual validator, deliberately damaged inputs and self-hosted comparisons. Adding these to the live rows would count some inputs twice.

```sh
grep -E 'impl=rust boundary=(stage00_to_stage11_live_retained_body|end_to_end_combo) ' "$log" | grep -oE 'workload=[^ ]+' | sort | uniq -c
grep -E 'impl=rust boundary=(stage00_to_stage11_live_retained_body|end_to_end_combo) ' "$log"
grep 'impl=omega boundary=rust_vs_omega_self_host_parity ' "$log"
```

Require one live row per workload. Check every row for unresolved facts, unsupported inputs and unexpected outcomes even when the totals balance. Keep provenance separate from usable proofs. Report the self-hosted row independently.

## Establish the baseline

1. Use a detached worker and a recorded main revision. Build with `mbx`, keep a copy of the compiler outside the checkout and set `OMEGA_LIBRARY_ROOT` to that worker's library. Save build profile, target, validators and optimization settings. Keep baseline and candidate outputs separate.
2. Put a runtime-input pair in the owning crate's `tests/fixtures/fact_preservation/`. Change one premise (a cutoff, edge, storage path or recurrence). Include an independent expected answer at the distinguishing boundary and a direct implementation where helpful. Make the result observable. If the control is invalid, require the specific checker refusal instead of running it.
3. Choose a real application with the same operation. Explain whether it supplies the same proof. Check its documented outputs and status separately. An unchanged binary gives a regression check but no application speedup evidence.

## Find the first divergence

Follow the same program and value from the checker's proposition through published Psi, native admission, legalization, selection, rewrites, allocation, framing and encoding. Record actual observations at the boundaries relevant to the decision. Never use a single snapshot as evidence for several stages.

- Check signedness, extension and ABI normalization before using an integer range. At joins require the implication on every incoming edge. Translate simultaneous block arguments once.
- Keep exact operation, obligation, source value, descriptor, access path, memory version and effect chain wherever applicable. Do not identify equal-looking loads by type or offset alone.
- For loop motion, prove unchanged inputs on every back edge, legal execution on zero trips, flag safety and available register capacity. Inspect the final loop back edge and any spills.
- Identify where a fact is lost, correctly expires, remains unused or produces a benefit erased later. If the evidence is insufficient, keep the operation and record the smallest missing fact. Never weaken the checker, a validator or an obligation to obtain a shorter sequence.

## Diagnose an apparent loss

When the checker and the final instruction disagree, find the first differing pair of representations. Write down both operand lists, the operation and obligation IDs, proof fingerprint, machine, block or edge, and any immediate. Reconstruct the translation from the upstream program. Test a mutation that would make that translation false.

| Observation | What to check | Regression to replay |
| --- | --- | --- |
| The endpoints agree | Make the relevant function reachable. Inspect the original selected plan, each normalization, structural rewrites, optimization, allocation, register homes and the encoder's input. Delete a fact at just one intermediate step and restore it later. The audit must fail. | `cross_stage_accounting_rejects_transient_losses_even_when_allocation_restores_the_fact` |
| Two exact operations share a register | Match both typed SSA definitions, operators and operands. Keep each accepted proof identity separately. Change a type or reuse one proof twice. | `mut_2_duplicate_exact_defs` |
| Fewer exact facts are classified as preserved | Compare the old and new reports on the same base. Check whether a folded instruction left its exact token as provenance. Compare the actual emitted arithmetic with the independent result. Remove a proof identity and make sure the audit still rejects the loss. | `tier4_native_fact_transport_closure_gate`, `mut_2_duplicate_exact_defs` |
| A field read looks like an old value after a call | Distinguish the captured SSA value from a fresh load. Verify place, field, type and the absence of intervening effects before capture. Try using the initializer for the load after the write. | `mut_3_mutating_write_and_call` |
| A loop increment uses a different register and a literal | Check the incoming edge and typed binding. Resolve simultaneous arguments once. At joins check every predecessor. Match the literal to the source operation and change the increment in the control. | `tier4_native_fact_transport_packet_checksum_loop`, `a_forwarded_cursor_must_use_the_same_argument_and_increment` |
| A graph helper succeeds but the default optimizer keeps an extension | Check whether the pass receives the selected table on this function. Compare an untouched function with one whose definitions, register IDs or block IDs can change. | `selected_value_ranges_seed_aegraph_and_without_selected_drops_them`, `baseline_graph_uses_selected_ranges_only_when_the_word_fits` |
| A bound reaches the optimizer but has no effect | Follow the call result, canonical copy and graph class separately. Check the actual operand of the first use. The baseline graph runs inside address normalization. Check selection and the SIMD output for the live range. Compare instructions after addressing, structural rewrites and final optimization. A rewrite can retire a register ID. A full-word copy preserves all bits. An extension establishes a new value. Try 255, 256 and a bound only on the extension result. Compare the optimized callers and execute both. | `baseline_graph_uses_selected_ranges_only_when_the_word_fits`, `tier4_native_fact_transport_returned_range` |
| A caller proves a bound but the helper receives a full word | Enumerate checked sites independently. Match each selected call or tail call by caller, operation, target, argument slot, scalar type, source value and ABI register. Read the actual normalized word. Join inputs only for a closed entry. Test a missing or repeated site, a missing range and a third path passing 256. Assert the parameter range before comparing optimized work. | `private_ranges_require_every_distinct_site_and_argument`, `tier4_native_fact_transport_private_range` |
| A helper has the right bound but loses it on a later call | Read the entry, the word used by the call and the next entry separately. A copy can still have the original full range. Match the immutable value, type and parameter position within the caller, then check the callee ABI separately. Reverse two arguments. Add a second caller with a larger value. Test a chain in reverse order and a cycle with no independent bound. | `tier4_native_fact_transport_forwarded_range`, `forwarding_waits_for_every_input_in_reverse_order`, `circular_or_missing_proofs_cannot_bound_a_word` |
| The argument is bounded only on the path to a call | Compare the register’s definition range with its range in the block containing the actual call or tail call. Verify the selected block still has the checked predecessors. Widen the guard by one, then pass the word on the opposite arm. Neither control can borrow the original true arm’s proof. | `tier4_native_fact_transport_guarded_argument`, `block_refinements_include_valid_guarded_branch_and_exclude_duplicated_or_altered_blocks` |
| A scalar bound disappears when another argument is a slice | Compare the checked scalar and structural lists with the callee’s ABI. Legalization puts scalars first. Match the scalar by its value, type, slot, placement and selected register. Move it past a second scalar and a slice, then widen just its guard. Keep the slice length live and vary it separately. A switched slot must fail the range assertion even if execution agrees. | `tier4_native_fact_transport_mixed_argument` |
| The checked and selected calls name different values inside a loop | Use `--dump-psi` to trace the entry jump, each back edge and the actual call. A tail-recursive machine can be a block loop by this point. For an eliminated parameter require the exact caller, original ID and dominating root recorded by legalization. Change one back edge to 256. For a surviving parameter join the final register transfer on every incoming edge, including split edges. Test a missing or duplicate transfer. | `each_reachable_edge_must_supply_the_same_call_operand`, `block_inputs_require_distinct_transfers_and_a_matching_definition`, `tier4_native_fact_transport_carried_range` |
| Two or more loop parameters wait on one another | Draw the copies in both directions and list the independently established inputs. For a strongly connected component, check that every internal edge is a typed copy and every outside source is resolved. Require at least one incoming value. Seed each word with a different number, use a nonzero minimum and place 256 in each slot in turn. Check every exit position in a full rotation. For a small graph enumerate initial values and edges, track sets of reachable values with simultaneous updates, then compare both endpoints with the inferred interval. | `every_three_word_copy_graph_preserves_the_hull_of_reachable_inputs`, `a_missing_base_case_or_recursive_call_blocks_loop_inference`, `tier4_native_fact_transport_rotating_range` |
| A subtraction uses an earlier length after selection | Locate both definitions in Psi and in the legalized plan. Check whether an invariant block argument became the very same entry descriptor. Separate writes to the bytes from replacement of the descriptor. Compare path, offset, access and result width. Change the target place and require the audit to reject the substitution. | `only_a_shared_whole_byte_length_is_an_entry_extent`, `tier4_native_fact_transport_view_extent` |
| A second index check survives a successful byte read or write | Keep the original seal, index, length definition and accepting proof together. Insert an integer widening and measure a different slice before the comparison. Use two views with the same starting address and different lengths. At the first index outside the prefix, compare against each length separately. For a write, use separate backing storage and check the changed byte on both outcomes. Change only the length register of an exact subtraction and require the audit to reject it. | `a_sealed_index_order_applies_only_after_its_exact_access`, `tier4_native_fact_transport_distinct_views`, `test_checked_byte_comparison` |
| The last array check disappears and a previous one survives | Give two reads separate seals. Share only the index, then only the descriptor. Check the accepted identity for each comparison including the reversed operands. Cross the two subjects at an index outside the shorter view. Swap only the two proof identities in a real plan and require two substitutions even with a balanced total. | `a_sealed_index_order_applies_only_after_its_exact_access`, `tier4_native_fact_transport_paired_reads`, `test_paired_read_bounds` |
| The audit reports two wrong operands of a wide addition | Run the application normally and with the validator. Trace both definitions through the incoming edges and conversions. Check register normalization at the calling convention, carrier type and definition site. Keep a third live input of the same type. Replace just one addend with it and require rejection. Test an input with a carry past the original width. | `widening_requires_a_value_preserving_single_register_conversion`, `tier4_native_fact_transport_widened_sum` |
| The validator reports a late failure and an unknown addend | Compare the first distinct selected plans. The encoder can share the same plan as an earlier rewrite. Trace a temporary to its defining instruction before the use in that block and check for a later definition. Match the original operator, proof and type or recover the exact literal. Drop one producer, then both. The opcode and seal alone must never justify a missing source. | `an_exact_temporary_needs_one_matching_typed_producer_and_two_known_inputs`, `tier4_native_fact_transport_widened_sum` |
| A multiplication vanishes and a later addition loses one operand | Read both registers of a shifted sum. For the same word used twice, derive the multiplier as one plus the shifted unit. Check the original literal, result, operation, proof and width. Change just the shift or the input. | `a_shifted_sum_requires_the_original_factor_and_multiplicand`, `tier4_native_fact_transport_closure_gate_generics` |
| A length register has no source value in the use block | Inspect the entry block for a hoisted load. Check the recorded memory read, address register, parameter, field, width and borrowing contract. Keep two descriptors of different element types alive. Change the base address register while leaving the access record intact. | `tier4_native_fact_transport_hoisted_lengths` |
| A call fails an index bound after constructing a slice | Remove the slice first. Try the same argument as a parameter, a local copy, an addition of zero and a mask. Keep the witness inside both ranges. Check direct and transitive guards, then a direct load and a call. A slice starting one byte later supplies the negative control. | [Masked index at a call](../../../wiki/development/fact_preservation.md#a-masked-index-at-a-call) |
| A control gets shorter during a replay | Compare the same fixture revision first. Follow all calls to the changed body and check the distinguishing output. In [the three-path control](../../../wiki/development/fact_preservation.md#run-10-a-guard-on-the-path-to-a-call), every caller passed salt 1. A literal 256 could replace the shift. The AND still had to keep bit eight observable. Vary the other operand independently in the sweep. | `tier4_native_fact_transport_private_range` |
| One target still emits the work | Inspect the selected instruction before graph construction. A shift may already be part of another operand. Compare known zeros and ones for fused and separate forms, including an overlapping bit and both directions of right shift. Verify both binaries. | `fused_shifted_operands_keep_the_same_known_bits` |

Use [the live compiler tests](../../../source-rust/subsystems/compiler/tests/fact_transport/) for end-to-end cases and [the object verifier](../../../source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/) for focused mutations. To replay a case, substitute its test-name fragment in the relevant command.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_corpus_and_telemetry::tier4_native_fact_transport_closure_gate -- --exact --nocapture </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_packet_checksum_loop -- --nocapture </dev/null
timeout 1200 mbx test --locked -p published-object-verification --lib a_forwarded_cursor_must_use_the_same_argument_and_increment </dev/null
timeout 1200 mbx test --locked -p selected-instructions-to-selected-instructions --lib selected_value_ranges_seed_aegraph_and_without_selected_drops_them </dev/null
timeout 1200 mbx test --locked -p selected-instructions-to-selected-instructions --lib baseline_graph_uses_selected_ranges_only_when_the_word_fits </dev/null
timeout 1200 mbx test --locked -p selected-instructions-to-selected-instructions --lib fused_shifted_operands_keep_the_same_known_bits </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_returned_range -- --nocapture </dev/null
timeout 1200 mbx test --locked -p target-operations-to-selected-instructions --lib private_ranges_require_every_distinct_site_and_argument </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_private_range -- --nocapture </dev/null
timeout 1200 mbx test --locked -p target-operations-to-selected-instructions --lib caller_ranges::forwarding </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_forwarded_range -- --nocapture </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_guarded_argument -- --nocapture </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_mixed_argument -- --nocapture </dev/null
timeout 1200 mbx test --locked -p abstract-operations-to-target-operations --lib each_reachable_edge_must_supply_the_same_call_operand </dev/null
timeout 1200 mbx test --locked -p target-operations-to-selected-instructions --lib block_inputs_require_distinct_transfers_and_a_matching_definition </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport -- tier4_native_fact_transport_carried_range tier4_native_fact_transport_rotating_range --nocapture </dev/null
timeout 1200 mbx test --locked -p published-object-verification --lib only_a_shared_whole_byte_length_is_an_entry_extent </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_view_extent -- --nocapture </dev/null
timeout 1200 mbx test --locked -p target-operations-to-selected-instructions --lib a_sealed_index_order_applies_only_after_its_exact_access </dev/null
timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_native_fact_transport_distinct_views -- --nocapture </dev/null
timeout 1200 mbx test --locked -p published-object-verification --lib widening_requires_a_value_preserving_single_register_conversion </dev/null
timeout 1200 mbx test --locked -p published-object-verification --lib an_exact_temporary_needs_one_matching_typed_producer_and_two_known_inputs </dev/null
timeout 1200 mbx test --locked -p published-object-verification --lib a_shifted_sum_requires_the_original_factor_and_multiplicand </dev/null
timeout 1620 mbx test --locked -p compiler --test fact_transport -- tier4_native_fact_transport_paired_reads tier4_native_fact_transport_widened_sum --nocapture --test-threads=2 </dev/null
```

When a matching [Omega implementation](../../../source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/scoped_ranges_relations_and_queries/scoped_ranges_relations_and_queries.omg) exists, check the distinguishing case there too. Confirm which code actually calls the implementation. Compare the two executions of its registered tests and report package coverage separately from compiler agreement. Run native stage validators on the executable fixture. A source package with no target operations cannot run `TargetOperationCorrespondence`.

```sh
timeout 420 target/debug/omega build --target linux_x86_64 --compare-tests --build-dir "$(mktemp -d)/relations" source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/scoped_ranges_relations_and_queries/build.omg </dev/null
```

A standalone snapshot has no independently verified table of proof origins. Use it to challenge an operand change that needs no other evidence. For a checked cast or an exact temporary, confirm the result again on the bound object. If a service such as the console prevents a standalone probe, isolate the calculation in a new application and retain the original program for the CLI test. [Replay the carry sweep](../../../wiki/development/fact_preservation.md#replay-the-carry-sweep) to check the cast, constant and word boundary together.

If a larger debug probe overflows a libtest worker, check that the CLI and an isolated run with `RUST_MIN_STACK=8388608` agree. For a confirmed stack-size issue use the scoped worker pattern in the checksum test. Rerun the suite without the override.

## Measure three outcomes separately

1. **Preservation.** Use [the live audit](../../../wiki/development/fact_preservation.md#live-fact-accounting). Derive the input count before the stage being checked. Count each record once in the final inventory, distinguish the proof token from its obligation and state the workloads and families covered. Record preserved, translated, invalidated with reason, discharged with witness, provenance, unsupported and unresolved counts. A retained origin cannot authorize reuse. For a derived fact, check that the audit counts it. When it counts only the original proof, assert the new bound directly on the receiving value and its canonical copies through the last plan before use.
2. **Use.** Name the pass that consulted the proof and compare with the one-premise control. Trace the default path even if an explicitly enabled optimization works.
3. **Machine code.** Compare final instructions and bytes after allocation and encoding. Record which targets were emitted, executed locally or run under emulation. Report Rust/Omega compiler agreement separately. It requires a real Omega-written compiler, seal fingerprints with multiplicity and rejection of tampered input. Leave missing results unresolved. Before a full self-host build, check that its driver can execute the explicit [floor manifest](../../../wiki/development/fact_preservation.md#why-ten-seals-remain-unresolved). Test emission of that manifest with the supplied compiler before running the strict comparison.

## Repair and verify

Make the smallest general fix at the owner. Demonstrate that a regression fails on the untouched compiler and passes with the change. Keep the negative control. Run focused checks and affected-crate Clippy. Use the [ledger's commands](../../../wiki/development/fact_preservation.md#reproduction) to compare registered Psi and native tests, run the published executable and inspect machine code. Find addresses anew from calls and jumps. Count through return without padding. Report both bytes and instructions.

When the distinguishing cases fit in a small domain, sweep it with an independent formula. Keep that test entry separate from the one used for size or timing. The [countdown sweep](../../../wiki/development/fact_preservation.md#replay-the-countdown-sweep) tests all trip counts, words and salts in its domain. The [swap sweep](../../../wiki/development/fact_preservation.md#replay-the-swap-sweep) uses the parity of the trip count to predict which slot reaches the consumer. For [overlapping slices](../../../wiki/development/fact_preservation.md#replay-the-prefix-sweep), fix the backing array and vary the prefix length and the index independently. For [two reads](../../../wiki/development/fact_preservation.md#replay-the-paired-read-sweep), count legal inputs independently. If a guard uses a derived slice length, check the skipped cases against the original size too. A wrong guard could silently skip the counterexample. Run the published entry too. A registered test can finish without entering the sweep.

For timings alternate baseline-first and candidate-first in pairs. Save each pair in execution order. Require one row per compiler per pair, group by the first recorded compiler and compute candidate minus baseline inside the pair. Reversing the starting compiler reverses the meaning of odd and even pair numbers. Separate timing runs from concurrent rebuilds and test suites. Label any overlap and report noisy runs as inconclusive. Place both compilers in the same directory. Keep host, affinity, inputs and caller layout comparable. If an unchanged stage moves, repeat after isolating the workload and record both results. Report sample counts, medians, order effects, and selection/optimization cost separately. For a tiny probe without a timed loop, report only static results and measured compilation costs. Never extrapolate a synthetic result to applications.

### Check the input cache for each timing pair

A fresh output directory can still reuse a prechecked typing base. Compare `Product (source)` rows for `prechecked core / missed lookup`, `prechecked base / restore` and `prechecked core / store` in both TSV logs. Also check `Build` separately. A mismatch can dominate elapsed time before the native change runs. Preserve that result as inconclusive. For a cold comparison, run each sample with a new private artifact directory and verify equal cache events. The cache byte limit controls eviction and still permits writes.

```sh
sample=$(mktemp -d)
mkdir -m 700 "$sample/store"
OMEGA_ARTIFACT_STORE_BASE="$sample/store" timeout 240 "$compiler" build --target linux_x86_64 --timings-tsv --build-dir "$sample/image" "$manifest" </dev/null >"$sample/build.log" 2>&1
grep -E 'prechecked (core|base)|Native 0[56]:' "$sample/build.log"
```

## Improve the next iteration

Before closing each repair, review what surprised you and what would have caught it sooner. Keep the following evidence together in the same change when applicable.

- **Regression.** Save the smallest failing case and a control that would expose an unsound fix. For an audit change, demonstrate that a deliberately dropped or substituted fact still fails.
- **Ledger.** Update the family row with the revision, target, fixture, counterexample, application, first divergence, consumer, disposition, bytes, instructions and cost. Record inconclusive experiments too. Leave one testable next question with the smallest input that distinguishes the outcomes. Link new producers or transport contracts from the inventory.
- **This skill.** When a reusable technique emerges, add or refine a row under “Diagnose an apparent loss” with the symptom, independent check, counterexample and runnable test. Replace stale advice. Keep run-specific numbers in the ledger. Verify the links and rerun the named check.

Report what changed in the compiler, ledger, tests and skill. If no new diagnostic emerged, say which existing check worked. When two applications fail at the same operation with different machine IDs, compare the operand definitions, service and loop edges. Minimize the shared helper and rerun both applications. Keep the ordinary output and the explicit validator result separately. For a read-only `--audit`, report proposed corrections and the next experiment without editing files. Follow the requested PR scope and verify the published revision.
