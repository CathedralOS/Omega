# Fact preservation in native code

This ledger records individual native code experiments. The [transport inventory](fact_transport_inventory.md) describes which representations carry the facts. The [fact-preservation skill](../../.agents/skills/fact-preservation/SKILL.md) describes how to extend this table. A proof can justify correctness even when the native optimizer leaves the operation in place.

## Preservation matrix

| Run | Established fact and witness | Consumer and scope | Outcome on Linux x86-64 | Application check |
| --- | --- | --- | --- | --- |
| [1](https://github.com/CathedralOS/Omega/pull/17285) | Unsigned word below 256 clears bit eight. At 256 XOR can differ from OR. | Guarded interval → demand at selection → return if-conversion using the incoming word on the other path | Both guarded masks fell from nine instructions to four. All nine widened controls kept their bytes. | Bitset and string hash gave the same binaries in the initial comparison. |
| 2 | For `512 ≤ word < 768`, bit eight is clear, so `word & 767` preserves the whole word. At 768 it returns 512. | The entry interval reached selection. Check the complement of the AND mask before demanding operands. | `masked` fell from 3 instructions / 8 bytes to 2 / 4. `masked_wider` retained the AND at 3 / 8. | [Masked pattern search](../../samples/programs/collections/masked_pattern_search/main.omg) takes its masks from input. |
| 3 | `low < middle ≤ high` implies `low < high`. With two weak bounds, all three can equal 5. | The native contract table kept both pairs. Comparison selection can follow one shared formal. | `ordered` fell from 4 / 10 to 2 / 6. `ordered_equal` retained the compare and set at 4 / 10. | [Record range search](../../samples/programs/algorithms/record_range_search/main.omg) compares search bounds and a descriptor length. |
| 4 | A sealed byte read proves `index < length`. Index 1 of two bytes is valid and index 2 is outside. | Selection now recognizes a second length of the exact shared descriptor immediately after the checked read. | `read_here` fell from 6 / 22 to 3 / 8. `read_next` retained the conditional result at 7 / 26. | [Segmented packet checksum](../../samples/programs/collections/segmented_packet_checksum/main.omg) checks before reading. |
| 5 | A store to bytes 0–7 of a record preserves bytes 8–15. Writing 6 over 10 in the same field must give XOR 12. | Local load elimination keeps one single-definition base and disjoint byte spans. The existing cleanup transfers work. | `sibling` fell from 5 / 15 to 4 / 11. `same_field` retained both loads at 5 / 16. | [Round-robin jobs](../../samples/programs/systems/round_robin_jobs/main.omg) updates worker fields and moves owned tickets. |
| 6 | The loop passes `word` unchanged. Shifting it on the back edge changes the result for 56 over two iterations from 0 to 4. | Scalar loop motion checks the inputs, preheader, flag uses and register pressure. | The `invariant` loop fell from 8 / 28 to 5 / 18 per taken iteration. `varying` retained 9 / 31. | [Byte pattern search](../../samples/programs/text/byte_pattern_search/main.omg) changes the slice as it walks. |
| [7](https://github.com/CathedralOS/Omega/pull/17561) | A return value at most 255 has no bits in common with `salt << 8`. At `(256, 1)` the wider callee gives 257 instead of 1. | Selection → stable register copy → graph result class → known bits. | The bounded caller fell from 8 instructions / 27 bytes to 5 / 17. The control stayed at 8 / 27. | `heat_grid` returned 45. |
| [8](https://github.com/CathedralOS/Omega/pull/17634) | Every direct caller passes 7 or a return at most 255. A wider return or a third path passing 256 keeps bit eight live. | Selection joins all checked sites at the matching private parameter. The graph uses the resulting range. | `byte_merge` fell from 5 instructions / 14 bytes to 2 / 4. Both controls stayed at 5 / 14. | `heat_grid` returned 45. |
| [9](https://github.com/CathedralOS/Omega/pull/17674) | A byte passes through a chain of private helpers with reordered arguments. Changing 255 to 256 or adding a second caller can set bit eight. | Propagate only through copies of the same typed parameter after accounting for all inputs. | The last helper fell from 5 instructions / 14 bytes to 2 / 4. Both controls stayed at 5 / 14. | `heat_grid` returned 45. |
| [10](https://github.com/CathedralOS/Omega/pull/17674) | Only the true arm of `word <= 255` passes the word. Widening the guard or switching arms can pass 256. | Read the selected range in each call's own block before joining the inputs. | The bounded helper fell from 5 instructions / 14 bytes to 2 / 4. Both controls stayed at 5 / 14. | `heat_grid` returned 45. |
| [11](https://github.com/CathedralOS/Omega/pull/17674) | A slice length and a guarded word travel together. Only the wider guard can return 259 at word 256, salt 1 and length 2. | Check the scalar and structural ABI positions before joining the scalar. Test both orders of the two words. | Both bounded helpers fell from 7 instructions / 21 bytes to 3 / 8. Both controls stayed at 7 / 21. | `heat_grid` returned 45. |
| [12](https://github.com/CathedralOS/Omega/pull/17674) | A countdown carries a bounded word to a helper. The back edge can also replace it with 256. | Match the checked call to its legalized argument and join every incoming transfer for surviving parameters. | The bounded helper fell from 5 instructions / 14 bytes to 2 / 4. The wider and changed cases stayed at 5 / 14. | `heat_grid` returned 45. |
| [13](https://github.com/CathedralOS/Omega/pull/17674) | The pair 9 and 255 stays inside [9, 255] under a swap. Replace 255 with 256 and odd trip counts expose bit eight. | Prove a common interval from independent arrivals and all the internal copies, then publish both results together. | The bounded helper fell from 5 instructions / 14 bytes to 2 / 4. The control stayed at 5 / 14. | `heat_grid` returned 45. |
| [14](https://github.com/CathedralOS/Omega/pull/17674) | A write to a borrowed slice can change a byte and keep its length fixed. | Reconcile the two length reads feeding the exact subtraction in the loop rank. Change the target place and require rejection. | The original 66 encoded instructions and the entire image were unchanged. | `euclid_gcd` and `fibonacci_golden` returned 12 and 161. |
| [15](https://github.com/CathedralOS/Omega/pull/17674) | A checked byte access establishes the index bound for that view. A prefix ending at the same index excludes it. | Preserve the seal through widening and other shared length observations. Keep the two lengths distinct even at one address. | The read helper fell from 9 instructions / 24 bytes to 5 / 15. The write helper fell from 9 / 26 to 5 / 17. Both controls kept their bytes. | `masked_pattern_search` exited zero. |
| [16](https://github.com/CathedralOS/Omega/pull/17674) | Two shared byte reads prove independent bounds. Index 2 is valid in a three-byte view and outside its two-byte prefix. | Retain both orders and pick the seal for the requested index and length. | Both helpers using the earlier read fell from 10 instructions / 28 bytes to 6 / 19. The later and crossed checks kept their bytes. | `masked_pattern_search` exited zero. |
| [17](https://github.com/CathedralOS/Omega/pull/17674) | Widening two words before addition must preserve the carry. A third word of the same type cannot stand in for either operand. | Check register origins, exact casts, materialized literals and temporaries independently of the selected operator. | The validator accepts the widened sum and rejects a substituted register. The full sweep retained its executable bytes. | `fixed_limb_bignum` printed its expected result and exited zero. |
| [18](https://github.com/CathedralOS/Omega/pull/17674) | A guarded masked index lies below the full view length. An inclusive guard or wider mask can exceed the last valid index. | The lowered checker chains an exact expression through a value bound. | All three validators passed. Psi and native execution agreed on byte 6. | The prefix variant still fails. |

## Run 1. Guarded masks

[Range sweep](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/range_sweep/main.omg) covers nine guarded, direct and widened groups. The registered checks cover cutoffs. The native entry compares each pair for 65,536 inputs. [The measured change](https://github.com/CathedralOS/Omega/pull/17285) on `d20f562f19c` reduced the two mask bodies from 35 bytes each to 11 and 13 bytes through return. Independent calls and dependent calls responded differently. Keep the [profitability study](../drafts/measurements/guarded_profitability.md) separate from the measurements on that PR.

## Runs 2–6. Five proof families

[The shared fixture](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/fact_probes/main.omg) makes every result observable. Its registered check verifies boundary answers, record contents and zero, even and odd loop counts. Use `case_name=fact_probes` in the reproduction commands. [The change](https://github.com/CathedralOS/Omega/pull/17378) compares the compiler at `ba1122c971c` with `7a97c2afd8f` using identical source. Counts for a leaf include its return and exclude alignment padding.

### Where the proofs took effect

- **Masks.** The selector knew both endpoints. Its old query rejected any interval extending above the mask’s first zero bit. The new query checks whether every bit in the complement is zero throughout the interval. The interval 0–512 is a counterexample to checking only the endpoints. The regression enumerates all 8,421,376 byte interval and mask combinations.
- **Order.** Both requirements survived as exact, separate rows. The comparison query can use two rows sharing an immutable formal when the table has at most 16 pairs. The original lookup still reports a missing direct row. Tests cover all 64 combinations of possible orders against concrete triples, reverse lookups, contradictory premises and the search limit.
- **Bounds.** The accepted seal named the index and the first length. In the trace the checked read used `ValueId(3)` for length, then the same descriptor produced `ValueId(5)`. In run 4 selection accepted a fresh ID only for an adjacent length, shared read and identical length with one effect chain and no ownership changes. A different place, effect gap or stale seal ended the proof. [Run 15](fact_preservation.md#run-15-two-views-starting-at-the-same-byte) lets another shared observation intervene and still requires the exact admitted seal. The deleted comparison implemented a source conditional after the read. The checked access remains.
- **Storage.** Two reads of offset 8 shared a pointer and carried work. The intervening store wrote offset 0. Local load elimination now transfers that work through the existing cleanup and keeps disjoint windows on the same base. A different pointer can alias. The remaining first load and self-XOR are a separate optimization opportunity.
- **Loops.** The selected shift used an unchanged input. Baseline scalar normalization now calls the existing loop analysis for shifts and extensions. On x86-64 the shift clobbers the flags. It can cross the preheader jump only when that jump ignores them and a comparison replaces them before use. The shift and extension move above the loop without a spill. Including setup and return, the loop function fell from 45 to 35 bytes with alignment. The second loop still shifts the input on the back edge. This experiment measures scalar motion. Vectorization of a reduction needs a separate test.

### Native results

The two compilers produced 146 target operations each. The full fixture went from 337 to 328 selected instructions and from 306 to 297 optimized instructions. The latter counts survived framing and encoding. Emitted bodies fell from 992 to 976 bytes, and the Linux x86-64 executable fell from 5,128 to 5,112 bytes. Comparing the five control bodies at their new addresses gave identical bytes. Enabling `SelectedPackedVectorPromotion` in a separate build also moved the invariant shift and left the varying shift in the loop.

Both stage validators passed on Linux x86-64, Linux Arm64, macOS Arm64 and Windows x86-64. We ran the published executable and compared the registered Psi and native results on Linux x86-64. Each sample in the table exited successfully with empty output on Psi and Linux x86-64, and its native image matched the baseline byte for byte. Those applications provide correctness checks. These measurements establish no application speedup.

On a shared Xeon Platinum 8573C, the invariant loop ran faster in 29 of 32 paired process timings. We used 500,000,001 iterations so the last XOR affects the checked result. Both builds enter the timed loop at offset `0x12e0`. The table shows median elapsed milliseconds and the median paired difference (candidate minus baseline) for each run order. Negative differences favor the change.

| Loop | CPU | Baseline ms | Candidate ms | Faster pairs out of 16 | Baseline first, Δ ms | Candidate first, Δ ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Invariant | 1 | 246.5 | 206 | 14 | -37.5 | -43.5 |
| Invariant | 2 | 231 | 195.5 | 15 | -36 | -28 |
| Varying | 1 | 317.5 | 315.5 | 10 | -10.5 | 0.5 |
| Varying | 2 | 299 | 303.5 | 7 | 6 | 12.5 |

The invariant medians fell by 16.4% and 15.4%. The varying loop's median moved in opposite directions on the two CPUs. The timings include process launch and result checks.

We timed six alternating pairs of fresh builds of the whole fixture. Median selection time fell from 27.23 to 18.69 ms and optimization time from 30.15 to 26.32 ms. Their combined median went from 57.38 to 44.18 ms, with four faster pairs. The paired median difference was +3.11 ms when the baseline ran first and −11.90 ms when the candidate ran first. Median elapsed build time went from 2.825 to 2.680 seconds, with three faster pairs. The order effect and small sample leave the compilation cost uncertain.

### Lessons from the first six runs

Trace both the default optimization selection and any explicitly enabled pass. A trace inside the packed promotion pass alone missed the baseline scalar path. When two descriptor lengths get distinct IDs, record the exact reads and intervening effects before considering reuse. Check work settlements on ordinary field reads even if the obligation list is empty.

### Timing procedure

For compiler costs, pin each compiler process to CPUs 1 and 2 with `taskset -c 1,2`. Use fresh build directories for six pairs and alternate which compiler runs first. Record the third TSV column in microseconds for Native 05 and 06 and measure elapsed process time separately. Omit the validator flags for this timing run.

To time the loop, make two temporary copies of `fact_probes`. In the entry only, replace `check();` with the following code. For the second copy replace `invariant` with `varying` and `7` with `5`. Build each with the two validators. The timed entry still runs the registered checks after verifying the long loop.

```omg
    transition invariant(56, 500000001) == 7 {
        true -> check(),
        false -> wrong()
    }
    machine wrong() crashes Trap {
        crash Trap;
    }
```

Run each executable with `time timeout 5 taskset -c "$cpu" "$out/image/omega-program" </dev/null` for 16 pairs per CPU on logical CPUs 1 and 2. Alternate which binary goes first and keep the raw process times.

## Run 7. A bound on a returned word

[The live audit](https://github.com/CathedralOS/Omega/pull/17467) left a question about the default graph optimizer. In [the paired callers](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/returned_range/main.omg) a byte-sized return makes `(bounded(word) & (salt << 8)) ^ salt` equal to `salt`. Both callers require `salt <= 255`. The callees return the input through their bound and zero above it. Only the control admits 256.

### Two places the range stopped

1. The graph helper accepted a range, but the default optimizer discarded the register table unconditionally. On `791c8930bb9`, `baseline_graph_uses_selected_ranges_only_when_the_word_fits` kept `ZeroExtendU8` before `BitwiseNotI64` for 255. Keeping the table on an unchanged function fixed the direct-input test. Both callers in the executable still contained the shift, AND and XOR.
2. In a trace of that partial repair, selection assigned the call result to register 4. Only its canonical copy in register 5 carried the word bound. The optimizer combined them into the graph class for register 4 and ignored the range on the copy. The same test with the bound only on the copy failed. Refining each scalar result class at its definition lets known-bits analysis prove the AND is zero. A bound only on the result of an extension cannot remove that extension.

Addressing cleanup and conditional conversion can invalidate the mapping. In those cases the pass drops selected ranges and keeps source facts. The graph still ignores multi-definition ranges and treats vector lanes separately. `tier4_native_fact_transport_returned_range` checks x86-64 accounting and compares the optimized callers by name on x86-64 and Arm64. It runs the distinguishing inputs through Psi and, on Linux x86-64, through the published program.

### Measured result

We compared `e5b4bcb5144` with [the patch](https://github.com/CathedralOS/Omega/pull/17561) on the same base. Both compilers used the dev profile at opt-level 0. The fixture used the default optimization settings. Only the bounded caller can discard the intersection. The call itself remains.

| Linux target | Bounded body, instructions / bytes | Wider body, instructions / bytes | Whole fixture, selected | Optimized through encoded | Image bytes |
| --- | --- | --- | ---: | --- | --- |
| x86-64 | 8 / 27 → 5 / 17 | 8 / 27, identical bytes | 70 | 54 → 52 | 4,392 → 4,392 |
| Arm64 | 8 / 32 → 7 / 28 | 8 / 32, identical bytes | 68 | 52 → 51 | 4,392 → 4,388 |

On x86-64 the shift, AND and XOR disappeared. Padding absorbed the ten saved bytes. On Arm64, selection had already combined the shift and AND. The first patch left the Arm64 image byte-identical because the graph knew no bits for that combined instruction. `fused_shifted_operands_keep_the_same_known_bits` reported zero known bits where all 64 bits should be zero. Applying the existing shift and arithmetic rules to both forms replaced `and x0, x0, x1, lsl #8` and `eor x0, x1, x0` with `mov x0, x1`. Both forms still treat subtraction conservatively.

All three validators passed for both compilers on Linux x86-64, Linux Arm64, Windows x86-64 and macOS Arm64. We ran the Linux binaries locally on x86-64 and under QEMU on Arm64. The registered x86-64 test agreed with Psi. We checked emission only on Windows and macOS. The x86-64 `heat_grid` application also uses a return bound of 255. Its image stayed byte-identical and returned 45. This is a regression check. We did not measure an application speedup.

As an additional check, a temporary entry visited indices 66,047 through zero, with `word = index >> 8` and `salt = index & 255`. For all 66,048 pairs it required `mix == salt`. It required `control == (salt | 256)` when the word was 256 and the salt was odd, and `control == salt` otherwise. Both Linux targets passed with all three validators. This sweep is separate from the size measurements.

### Compilation cost

All runs used fresh Linux x86-64 build directories, the same dev binaries and alternating order on logical CPUs 1 and 2 of a shared Xeon Platinum 8573C. Times are medians. The last two columns report median paired changes in the sum of selection and optimization, candidate minus baseline. Each program ran after its timed build.

| Conditions | Pairs | Selection ms | Optimization ms | Combined ms | Process s | Baseline first Δ ms | Candidate first Δ ms |
| --- | ---: | --- | --- | --- | --- | ---: | ---: |
| Other suites running | 6 | 30.26 → 25.72 | 61.53 → 36.29 | 95.62 → 70.64 | 9.90 → 8.66 | −43.90 | −29.24 |
| Suites finished | 6 | 12.41 → 17.46 | 13.72 → 17.06 | 26.42 → 33.78 | 2.72 → 3.04 | +16.93 | +3.89 |
| Suites finished, binaries side by side | 12 | 13.38 → 15.23 | 13.94 → 16.59 | 27.24 → 32.18 | 2.56 → 2.60 | +5.32 | +5.44 |

The first run is inconclusive. In the last run the combined stages took longer in 10 of 12 pairs. Median elapsed process time increased by 43 ms. Median process CPU time (user plus system) went from 3.837 to 3.850 s, with six pairs faster and six slower. Selection and several earlier stages also moved, so the timings cannot isolate the cost of the new graph logic. Count this as a measured compile-time cost on the fixture. The shorter machine code establishes no runtime speedup on its own.

### The move to a private machine

Two follow-up probes on Linux x86-64 used the same patch on `791c8930bb9`. Adding an XOR with a field at offset 8 kept the improvement. Moving the expression into a nested machine exposed a different case. Each caller passed 7 when `word < 10` and the callee result otherwise. Both helpers required only `salt <= 255` and kept the shift, AND and XOR. Explicitly requiring `value <= 255` in the first helper and `value <= 256` in the control reduced only the first helper from 5 instructions / 14 bytes to 2 / 4. All three validators passed and both variants executed successfully.

The two incoming edges and a third, wider edge became the controls in run 8.

## Run 8. A bound across private calls

[The test](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/private_range/main.omg) moves the expression from run 7 into three nested machines. All three require `salt <= 255`. None requires a bound on `value`. In `mix` the two tail calls pass 7 or a return bounded by 255. In `control` the return can reach 256. In `extra` a third call passes 256 when the input is 10. With salt 1 the last two must return 257 at words 256 and 10 respectively.

### The first lost bound

On the original compiler the two selected argument words in `mix` had intervals [7, 7] and [0, 255]. Both occupied the first argument register. At the helper's entry the same parameter had the full unsigned 64-bit interval. All three helpers retained the intersection. The live audit already accounted for all 80 records. It could not detect this missed use of a caller fact.

[Selection](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges.rs) now counts the resolved direct sites in the prepared Psi invocation summary. Each selected call must match a distinct checked site by caller, operation and target. For each parameter, match the scalar argument's position, value and type to one complete register use in the expected ABI view. Use the already normalized, single-definition range. Take the smallest interval containing every input and intersect it with the existing entry range. Read the original tables before publishing any changes so a cycle cannot supply its own proof.

External entries, indirect targets, incomplete site sets, missing arguments and unknown ranges cannot justify the join. The checker contract is unchanged. The live regression checks the selected upper bounds of 255, 256 and 256 independently of how many instructions survive optimization. The unit regression removes and duplicates sites and deletes an input proof.

### Measured result

Both dev compilers used `ee163c3066d` and the same fixture. Follow the tail jumps to find each helper and count instructions through the return. Stage counters count compiler instructions for the whole fixture. A compiler instruction may emit multiple CPU instructions.

| Linux target | Bounded helper, instructions / bytes | Each control | Selected | Optimized through encoded | Emitted body bytes | Image bytes |
| --- | --- | --- | ---: | --- | --- | --- |
| x86-64 | 5 / 14 → 2 / 4 | 5 / 14 | 161 | 126 → 124 | 528 → 528 | 4,664 → 4,664 |
| Arm64 | 3 / 12 → 2 / 8 | 3 / 12 | 158 | 123 → 122 | 484 → 480 | 4,644 → 4,640 |

The bounded helper became a move and a return. The x86-64 shift, AND and XOR disappeared. Alignment padding absorbed ten bytes. Arm64 lost its shifted AND and XOR. Both controls retained identical bytes on each architecture.

All three validators passed for the original and changed compilers on Linux x86-64, Linux Arm64, Windows x86-64 and macOS Arm64. The registered x86-64 test agreed with Psi. The Linux programs ran locally on x86-64 and under QEMU on Arm64. Windows and macOS were emission checks only.

A separate temporary entry swept `word = index >> 8` and `salt = index & 255` for indices 66,047 through zero. For each pair, `mix` must equal `salt`. For odd salts, only `control(256, salt)` and `extra(10, salt)` must set bit eight. Otherwise both controls must equal `salt`. Both Linux targets passed all 66,048 pairs.

[Heat grid](../../samples/programs/collections/heat_grid/main.omg) passes a bounded maximum between nested machines. It also passes a mutable grid. That structural argument keeps the program outside the scalar-only join. It returned 45 and the entire image was byte-identical.

### A change in the audit totals

The [duplicate additions](../../source-rust/subsystems/compiler/tests/fixtures/fact_transport/tier3/duplicate_exact_defs/main.omg) call the helper once with 3,000 and 23. The old x86-64 helper calculated the sums and difference with three LEAs and a return (16 bytes). The new one returns 5,023 with a move and a return (6 bytes). Both executables returned success and passed the three validators. The independent baseline audit counted 29 preserved and 17 provenance records. With the arithmetic gone, three exact tokens remain only as provenance. The 46 inputs still balance. This is why a falling preserved count requires checking both the recorded dispositions and the actual code.

### Compilation cost

Six fresh Linux x86-64 pairs alternated the first compiler on CPUs 1 and 2 after the test suites finished. Median selection cost went from 14.41 to 14.51 ms and optimization from 17.61 to 15.96 ms. Combined stage medians went from 32.22 to 30.26 ms. The paired median difference was −1.86 ms with the baseline first and −3.49 ms with the patch first. Process medians were 2.45 and 2.37 seconds. The candidate was faster in four of six pairs. The first pair took over 3.8 seconds for both builds. Treat the timing difference as inconclusive. No application runtime speedup was measured.

### The second call

In a separate probe insert a private `forward(value, salt)` between `mix` and `byte_merge`. Give it only the precondition on salt. On Linux x86-64 the shifted intersection returned. The direct join reads one snapshot, so a bound established at `forward` cannot yet reach the next entry. Check the identity of the forwarded word. Include a second caller passing 256, an argument swap and a cycle with no independent bound.

## Run 9. Forwarded private arguments

[The matched routes](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/forwarded_range/main.omg) send the value in the second argument and use it in the first. The last call to the bounded route passes 255. Changing only this input to 256 gives the wide control. A second control forwards bytes and also takes a direct call with 256.

In the original run 8 follow-up, the forwarding parameter had [0, 255] at selection. The `CopyI64` of that same immutable parameter still had the full unsigned range. That copy fed the next tail call. The receiving parameter had a full range too. The new regression failed on the entry interval before the optimizer ran.

[Forwarding](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges/forwarding.rs) identifies a parameter by machine, position, SSA value and scalar type. Only existing, canonical single-definition words qualify. After checking every site as in run 8, the selector waits for all incoming arguments before forwarding the joined interval. It processes each ready parameter once and intersects the result with its previous range. An entry outside the inference retains its own independent proof. A cycle cannot strengthen itself. Selection publishes the result for the entry and matching projected copies together. Source contracts remain unchanged.

### Matched controls

The first wide control always passed salt 1. On x86-64 the optimizer could replace the shift with a constant even though bit eight was still needed. The final pair passes the same salts, uses the same number of calls and changes just the last value. Check the actual operation that must remain. In both controls `(256, 1)` at the helper still yields 257.

The baseline was [the direct join](https://github.com/CathedralOS/Omega/pull/17634) at `9239a340f78`. Both dev compilers built the same source. The bounded helper returned the salt with a move and return on both Linux architectures. Both controls kept identical bytes.

| Linux target | Bounded helper, instructions / bytes | Each control | Selected | Optimized through encoded | Emitted body bytes | Image bytes |
| --- | --- | --- | ---: | --- | --- | --- |
| x86-64 | 5 / 14 → 2 / 4 | 5 / 14 | 120 | 93 → 91 | 400 → 400 | 4,536 → 4,536 |
| Arm64 | 3 / 12 → 2 / 8 | 3 / 12 | 117 | 90 → 89 | 328 → 324 | 4,488 → 4,484 |

Both compilers passed the three validators for Linux x86-64 and Arm64, macOS Arm64 and Windows x86-64. The registered x86-64 tests matched Psi. Linux x86-64 ran locally and Arm64 under QEMU. Windows and macOS were emission checks. The run 8 forwarding probe also fell to a move and return on x86-64. Heat grid returned 45 with an identical binary.

A separate entry swept all 66,048 pairs of words 0–257 and salts 0–255 on both Linux targets. Byte arguments used `word & 255`. The wide controls used the full word. Only words 256 and 257 combined with an odd salt can set bit eight. All four calls agreed with that independent formula.

### Compilation cost

We built the forwarded fixture in two groups of six fresh pairs on CPUs 1 and 2. Each group alternated order. The second reversed the starting compiler. The table gives medians. The last two columns give the paired change in combined stage time by order.

| Six pairs | Selection ms | Optimization ms | Both ms | Process seconds | Baseline first, Δ ms | Patch first, Δ ms |
| --- | --- | --- | --- | --- | --- | --- |
| First group | 21.10 → 16.91 | 19.62 → 15.41 | 39.74 → 30.98 | 7.65 → 8.19 | −3.64 | −10.47 |
| Repeat | 17.78 → 15.68 | 18.67 → 15.36 | 36.97 → 30.98 | 6.81 → 6.06 | −5.07 | −3.46 |

The combined stages were faster in eight of twelve pairs. Elapsed process time improved in two pairs in the first group and five in the repeat. Median user plus system time in the repeat was 8.56 → 8.01 seconds. The wall time changed direction, so the overall difference is inconclusive.

## Run 10. A guard on the path to a call

In [the guarded case](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/guarded_argument/main.omg), all three callers receive 0, 255 and 256. One passes the word through only when it is at most 255, otherwise it passes 7. The wider guard allows 256. The other control passes the word on the opposite arm. With word 256 and salt 1 both controls must produce 257.

The first trace used the run 8 fixture with its return bound replaced by a guard. In the true block the actual argument had interval [0, 255]. In the false block the same register had lower bound 256. The call lookup used the definition range, so 256 reached the joined interval even though the other call passed a literal. The final regression failed on [0, 256] versus [0, 255] at the helper's first parameter.

[The argument lookup](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges.rs) now queries the actual selected block of each call, including a call in a terminator. The existing projection checks the block's origin and predecessors. A missing refinement leaves the global range in effect. The local guard never narrows the caller on other paths. Only the union over all accepted sites can narrow the helper.

### Machine code

We compared the forwarding checkpoint `2308e32d61e` and the same compiler with the block lookup enabled. Both emitted the same input program. The two wider helpers retained identical bytes. The byte helper became a move and return.

| Linux target | Bounded helper, instructions / bytes | Each control | Selected | Optimized through encoded | Emitted body bytes | Image bytes |
| --- | --- | --- | ---: | --- | --- | --- |
| x86-64 | 5 / 14 → 2 / 4 | 5 / 14 | 132 | 102 → 100 | 416 → 416 | 4,552 → 4,552 |
| Arm64 | 3 / 12 → 2 / 8 | 3 / 12 | 129 | 99 → 98 | 332 → 328 | 4,492 → 4,488 |

The three validators passed before and after on Linux x86-64, Linux Arm64, macOS Arm64 and Windows x86-64. The registered Linux x86-64 test agreed with Psi in both versions. We ran the Linux programs locally on x86-64 and under QEMU on Arm64. The other two were emission checks.

The final compiler passed the sweeps from runs 8 and 9 and a third sweep over the same 66,048 pairs. For odd salts the wider guard sets bit eight only at word 256. The opposite arm sets it at both 256 and 257. The bounded result is always the salt. This gives 396,288 program, target and input combinations across the three sweeps.

The heat grid program returned 45 with identical bytes. The run 9 Linux images stayed identical. The original run 8 three-path control always passes salt 1. In the final x86-64 build its shifted value became a literal 256, reducing the control to 4 instructions / 12 bytes. The AND and XOR stayed live. The run 8 Arm64 image stayed identical.

### Compilation cost and cache state

Three groups alternated the first compiler in six fresh build pairs each. The first two used the default artifact store. In every baseline run the product frontend missed the prechecked core and restored the typing base. In every candidate run those two events were absent. Median wall times changed from 7.28 to 3.65 seconds on two CPUs and 7.23 to 4.64 on one. Both comparisons are inconclusive. The cache behavior differed before native selection.

We repeated on CPUs 1 and 2 with an empty `OMEGA_ARTIFACT_STORE_BASE` for every build and `OMEGA_CACHE_MAX_BYTES=0`. The directory isolates each sample. The byte cap controls eviction. It still permits writes. For each compiler, all six product builds and all six Build compilations reported a core miss and zero typing-base restores.

| Six pairs | Selection ms | Optimization ms | Both ms | Process seconds | Baseline first, Δ ms | Patch first, Δ ms |
| --- | --- | --- | --- | --- | --- | --- |
| Two CPUs, different cache paths | 24.81 → 22.81 | 23.68 → 17.48 | 45.46 → 43.04 | 7.28 → 3.65 | +8.52 | −10.96 |
| One CPU, different cache paths | 22.21 → 18.70 | 19.87 → 17.83 | 44.03 → 36.18 | 7.23 → 4.64 | −7.22 | +1.65 |
| Two CPUs, fresh stores | 15.74 → 18.79 | 14.77 → 21.90 | 31.16 → 40.69 | 12.76 → 13.74 | +15.36 | −3.81 |

Columns show medians. For runs 9 and 10 we grouped pairs by the first compiler recorded in each pair and corrected three reversed order labels. The last two columns give the paired change in combined stage time, patch minus baseline. In the cold comparison the changed compiler was faster in two of six pairs for both combined stages and total elapsed time. Median process CPU time increased from 15.03 to 15.92 seconds. The combined stage change switched sign with run order. Treat this as a possible compile-time regression. The samples do not isolate a stable cost for the lookup. We did not time application runtime.

## Run 11. An integer and a borrowed slice

In [the mixed call](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/mixed_argument/main.omg), each helper computes `(value & (salt << 8)) ^ salt ^ bytes.length`. One caller passes the word only through 255 and substitutes 7 otherwise. Changing the guard to 256 admits bit eight. At word 256, salt 1 and length 2, the outputs must be 3 and 259. The second pair moves the word from the first scalar slot to the second while keeping the slice live.

At [`39a3da6ff4f`](https://github.com/CathedralOS/Omega/commit/39a3da6ff4fa80b75e43cad53f51731d8f3bfd56) all 86 records in this workload balanced. The new entry assertion still failed on x86-64 with [0, 18446744073709551615] in place of [0, 255]. The audit counts the original facts. The tighter range inferred from the incoming calls needs its own test at the receiving register.

[Legalization](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/preparation/legalization/source/scalar_graph/instruction/call_instructions.rs) puts the scalar arguments first and the structural arguments last. The old join compared the total argument count with the checked scalar count, rejecting a call as soon as it saw a slice. [Selection](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges.rs) now checks the split against the callee’s scalar and structural parameters, the checked call and the ABI placements. Only the scalar prefix enters the range lookup. A proof about the word grants no access to the slice contents.

We initially required a register range after address normalization and saw four failures. [Address normalization](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/vector_promotion.rs) already runs the graph. It may delete instructions and renumber registers, invalidating the old table. The tests now check the bound on the entry and its projected copies at selection and after SIMD normalization. They require less work in the bounded helper after addressing, structural rewrites and final optimization. This checks the use of the fact at the first observable output.

### Machine code

Each bounded helper became a load of the length, an XOR with the salt and a return. We followed the tail jumps from both arms and compared the bytes through the return. Both wider helpers kept their original bytes on each Linux target.

| Linux target | Each bounded helper, instructions / bytes | Each control | Selected | Optimized, framed and encoded | Body bytes | File bytes |
| --- | --- | --- | --- | --- | --- | --- |
| x86-64 | 7 / 21 → 3 / 8 | 7 / 21 | 316 | 276 → 272 | 1,088 → 1,056 | 5,224 → 5,192 |
| Arm64 | 5 / 20 → 3 / 12 | 5 / 20 | 308 | 268 → 266 | 720 → 704 | 4,880 → 4,864 |

The middle columns count the whole program’s internal machine operations at each stage. These counts can differ from the disassembled CPU instruction counts. All three validators passed before and after on Linux, macOS and Windows for x86-64 and Arm64. We ran both Linux programs on x86-64 and under QEMU on Arm64. The x86-64 registered test agreed with Psi on both compilers. We checked emission only for macOS and Windows.

A separate executable covered all 258 words from 0 through 257, all 256 byte salts and slice lengths 1 and 2. Both argument orders ran at both cutoffs. The independent expected value is the salt XOR the length, with bit eight set only for the wider guard at word 256 and odd salt. Both compilers passed all 132,096 combinations on each Linux target. The updated compiler also passed the three sweeps from runs 8–10.

[Heat grid](../../samples/programs/collections/heat_grid/main.omg) passes a mutable grid beside bounded coordinates and the hottest cell. It retained identical bytes and exit 45. It does not exercise the exact shifted mask. We measured no application speedup.

### Compilation cost

Six alternating pairs ran on CPUs 1 and 2 after the suites finished. Each build had a new artifact directory. Both the Build and product frontends reported six misses and zero restores per compiler. Median selection time rose from 27.18 to 30.97 ms and optimization from 30.34 to 37.65 ms. The combined stages went from 55.24 to 67.54 ms and took longer in all six pairs. The paired median increase was 11.60 ms with the baseline first and 1.84 ms with the patch first.

Median elapsed time rose from 14.17 to 15.33 seconds and median process CPU time from 16.72 to 17.93 seconds. The earlier product resolution step also moved from 8.96 to 9.70 seconds. This is a measured build cost on the fixture. The experiment cannot attribute the whole change to argument matching.

### The question for run 12

Does an unchanged word keep its bound when a loop carries it to another private call? A countdown that passes a byte through three iterations still emitted the shifted AND. Inspect the jump bindings and the original call in `--dump-psi`. Then check what legalization did to the argument ID. Compare a wider entry and a back edge that replaces the word with 256.

## Run 12. Arguments carried by a loop

In [the countdown](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/carried_range/main.omg) the caller supplies words through 255 and a private helper uses `(value & (salt << 8)) ^ salt` when the countdown finishes. One control changes the last initial word to 256. A second starts with bytes and assigns 256 on the back edge. At word 255 and salt 1 the second control returns 1 on zero trips and 257 after one trip.

### Two places the bound stopped

At [`fc831f1f5d4`](https://github.com/CathedralOS/Omega/commit/fc831f1f5d425b312de982e199df34e6224b4f0f) the input of `relay` had range [0, 255]. The helper's entry had the full unsigned 64-bit range. The 79 original audit records still balanced.

1. The checked Psi dump showed a jump from machine 3's entry to block 2. Value 1 supplies loop parameter 5. The back edge passes 5 unchanged. Operation 7 calls the helper with values 5 and 6. [Legalization](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/preparation/legalization/source/invariant_block_parameters.rs) proved the unique dominating sources and replaced those arguments with 1 and 2. Selection compared them to 5 and 6 and refused the join. The [execution plan](../../source-rust/subsystems/compiler/psi-to-native/representations/target-operations/legalized-operations/src/lib.rs) now retains the final substitutions by machine and original value. Its [validator](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/preparation/legalization/legalization.rs) checks the table against a fresh derivation. Selection translates the checked identity once before matching the call and ABI.
2. This restored the byte and the wide initial input. The changed back edge still produced [0, 18446744073709551615] in place of [0, 256]. Parameter 5 really can change, so it survives legalization. The entry edge carries the word through register 14 and the back edge carries 256 through register 18. Both target register 6. In each case the original jump reaches an intermediate transfer block. [The join](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges/block_inputs.rs) reads the last transfer on every incoming edge to the selected block. It checks each slot, type, argument and destination. A missing or repeated edge, unsupported transport or unproved input prevents the inference. The entry and block parameter keys include their definition sites. Cyclic dependencies retain only their independent direct bounds.

To reproduce the identities, add `--dump-psi --dump-psi-opt` to the build command below. Locate the call by its owner and value IDs, then compare the selected call’s scalar sources and its predecessor bindings. The numbers above describe this fixture revision.

### What the executable does

| Target | Bounded helper before | After | Wider input and changed back edge, each | Selected | Optimized, framed and encoded |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64 | 5 instructions / 14 bytes | 2 / 4 | 5 / 14 | 212 | 179 → 177 |
| Linux Arm64 | 3 / 12 | 2 / 8 | 3 / 12 | 206 | 173 → 172 |

Only the move of the salt into the return register and the return remain in the bounded helper. Each of the four Linux control bodies retained identical bytes. On x86-64 the next body still starts at file offset `0x1210` because padding grew. On Arm64 it moved from `0x11a4` to `0x11a0`. The Linux images stayed at 4,696 bytes on x86-64 and shrank from 4,604 to 4,600 bytes on Arm64.

Linux, Windows and macOS on both architectures passed all three validators before and after. The optimized instruction counts above also held for Windows and macOS. We executed the Linux programs on native x86-64 and Arm64 under QEMU. The x86-64 result agreed with the Psi interpreter.

For a larger check, call all three routes for every byte word, byte salt and trip count from 0 through 3. Expect the salt from the first. Pass 256 to the second and set bit eight in the expected salt only when it is odd. For the third, start with the byte word and set bit eight only for an odd salt after at least one trip. Both compilers passed all 262,144 combinations on each Linux architecture. The updated compiler also passed the four sweeps from runs 8–11. Together the five sweeps exercised 592,384 combinations per architecture. We count one combination per set of inputs, even when it tests several routes. The four earlier fixtures reproduced their last verified Linux binaries, including the constant salt observed in run 10 when replaying the three-path control.

The [heat grid](../../samples/programs/collections/heat_grid/main.omg) executable was byte-identical on Linux x86-64 and returned 45. The smaller helper demonstrates less work in this example. We have no measured application speedup.

### Compilation cost

We measured six cold pairs on CPUs 1 and 2, alternating which compiler went first. Selection rose from a median 22.27 to 24.51 ms and optimization from 24.39 to 32.72 ms. The median of the combined stages rose from 46.66 to 66.66 ms. Four of six pairs took longer. The paired median increase was 20.62 ms with the baseline first and 3.69 ms with the patch first.

Median wall time went from 14.82 to 14.31 seconds and process CPU time from 17.26 to 16.80 seconds. Wall time improved in three pairs. The paired median change reversed from −0.75 seconds to +0.66 seconds with the patch first. Even the earlier product resolution step moved from 9.01 to 8.34 seconds.

We repeated six pairs pinned to CPU 1, starting with the patch. Median selection moved from 23.62 to 27.00 ms and optimization from 25.28 to 27.63 ms. Combined time went from 49.38 to 54.63 ms and rose in four pairs. The paired median increases were 9.65 ms with the baseline first and 2.33 ms with the patch first. Median wall time fell from 15.39 to 14.30 seconds, process CPU time from 15.02 to 13.99 seconds and product resolution from 8.91 to 8.46 seconds.

Each of the 24 builds used a fresh artifact directory, with a miss and no restore for both the Build and product frontends. Every output exited zero. Both experiments suggest a cost in the native stages. The size of that cost depends on the run order. Variation in earlier stages makes the whole-build difference inconclusive.

### The question for run 13

In a temporary copy of `carried_range`, add a second word after `value`. Replace the back edge with `relay(other, value, salt, left - 1)`. Pass 9 and 255 initially. Give the control the same arguments except for 256 in place of 255. Use salt 1 for trip counts 0 and 1 and salt 23 for counts 2 and 3. The results were 1, 1, 23, 23 for the first route and 1, 257, 23, 279 for the control. All three validators passed.

The checked back edge swapped values 7 and 6. The exit call read value 6. Both helpers still took five instructions and 14 bytes. The forwarding pass waits for all inputs, so neither of the dependent parameters can supply the other’s bound. Can we show that both words stay in [9, 255] by checking every initial value and every simultaneous assignment? A cycle without an independent input supplies no such proof.

## Run 13. Swapping two bounded values

At [`8be2d73a81f`](https://github.com/CathedralOS/Omega/commit/8be2d73a81f2cd277cd219a75f62ab538c1e9dcd) the [rotation](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/rotating_range/main.omg) passed all three validators. All 68 source records balanced. The new test failed at the receiving parameter of `byte_merge` with [0, 18446744073709551615] in place of [9, 255]. The existing countdown test still passed.

### Why the loop stalled

After all independent arguments had arrived, each block parameter still depended on the other. The [selector](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges/forwarding.rs) now handles ordinary forwarding first. If some block parameters are still waiting, [the second pass](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/construction/caller_ranges/forwarding/cycles.rs) identifies strongly connected components of the remaining graph using two iterative walks. It processes them in dependency order.

The base case consists of all the inputs from outside a component. Each one must be proved, and there must be at least one. Their smallest enclosing interval includes every initial value. An internal edge must copy a scalar of the same type in the same machine between block parameters. All those copies read the previous values, so the new values stay in the interval. Publish the results together and resume ordinary forwarding. Retain any tighter direct bound on an individual slot. A recursive function call cannot establish this block invariant.

The independent test enumerates 512 directed graphs of copies among three slots and seven nonempty subsets of initial values 9, 255 and 256. In 2,432 combinations every slot is reachable from a source. Of these, 2,353 have cycles. The test tracks individual reachable values through simultaneous steps, then checks both endpoints against the selector. Separate cases cover a cycle with no seed, an unresolved predecessor and recursion through a function call.

### What survived into the image

| Linux target | Bounded helper before | After | Wider control | Selected | Optimized, framed and encoded | Image bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| x86-64 | 5 instructions / 14 bytes | 2 / 4 | 5 / 14 | 202 | 166 → 164 | 4,680 → 4,680 |
| Arm64 | 3 / 12 | 2 / 8 | 3 / 12 | 198 | 162 → 161 | 4,600 → 4,596 |

The bounded helper returns the salt. Both wider controls retained their original bytes. The total instruction counts also held for macOS and Windows on both architectures. All three validators passed on all six targets. Linux x86-64 agreed with the Psi interpreter. Linux Arm64 ran under QEMU.

For the [swap sweep](fact_preservation.md#replay-the-swap-sweep), use the same trip counts, words and salts as the countdown. Pass `word` and `word ^ 255` to the bounded route. It must return the salt. Call the control twice, placing 256 in either slot and the word in the other. Set bit eight of the expected salt only for odd salt and a trip count that puts 256 in the first slot at exit. Both compilers passed all 262,144 combinations on each Linux architecture. Each combination tests the three routes.

The final compiler also passed the five earlier sweeps. Across all six sweeps it passed 854,528 input combinations on each Linux architecture, or 1,709,056 input and target combinations. The Linux x86-64 [heat grid](../../samples/programs/collections/heat_grid/main.omg) retained identical bytes and exited 45. We measured the change in the helper's code size. We did not measure an application speedup.

### Compilation cost

We alternated the order of the two compilers over six cold pairs on CPUs 1 and 2. Median selection moved from 26.11 to 23.79 ms, optimization from 22.57 to 24.69 ms and the combined stages from 48.68 to 48.75 ms. Three pairs took longer. The paired median change for the combined stages was +6.31 ms with the baseline first and −7.21 ms with the patch first.

Median wall time moved from 13.32 to 12.41 seconds and process CPU time from 15.38 to 14.67 seconds. Five pairs finished sooner. Product resolution alone fell from 8.50 to 7.75 seconds, even though it runs before the changed code.

For six more pairs on CPU 1, we reversed the starting order. Median selection went from 20.49 to 22.18 ms, optimization from 20.96 to 21.71 ms and the combined stages from 41.45 to 43.89 ms. Four pairs took longer. The paired median change for the combined stages was +7.60 ms with the baseline first and −0.18 ms with the patch first. Median wall time moved from 14.49 to 15.39 seconds, process CPU time from 14.02 to 14.56 seconds and product resolution from 8.60 to 8.92 seconds.

All 24 builds used fresh stores. The Build and product frontends each recorded one miss and no restore per build. Every executable matched the corresponding validated image and exited zero. Combined time increased in seven of twelve pairs, with a strong order effect in both experiments. The data allow a small compilation cost but give no stable estimate of its size. The whole-build result is inconclusive.

## Run 14. The length of a borrowed view

### Finding the common cause

On Linux x86-64, [Euclid](../../samples/programs/arithmetic/euclid_gcd/main.omg) and [Fibonacci](../../samples/programs/arithmetic/fibonacci_golden/main.omg) both ran correctly with the compiler from run 12. Enabling `FactTransportAccounting` rejected both at selection. The machine numbers differed, but the exact subtraction for obligation 2 had the same mismatch. Both applications included [the console reader](../../source/library/system/console.omg). Its loop terminates by `out_line.length - position`.

In the checked Psi dump, value 3 reads the length of entry place 1. The loop reads value 5 from place 3. The entry jump supplies place 1 and every back edge passes place 3 unchanged. A byte write changes the contents. The [view descriptor](../spec/terminal-psi/byte_views.md#values-and-observations) retains its length. Legalization removes the invariant parameter and selection reuses the entry length. That leaves the verifier expecting `5 - 2` and finding `3 - 2` in terms of value IDs.

The [smaller case](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/view_extent/main.omg) fills a three-byte slice starting at position 3 and then position 1. The two calls must both return 3, and the array must change from [5, 6, 8] to [5, 7, 7]. It reproduced the same rejection with value 4 replacing 6 in the subtraction. The right operand stayed at value 3.

### Which observations may share a proof

The [verifier](../../source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/fact_transport/entry_lengths.rs) checks the first length in the entry block against later reads in the same machine. It requires a direct borrowed byte view with the same parameter place, position, type, access and multiplicity across the semantic and target descriptions. Only a shared read of the whole view at byte offset 8 with an unsigned 64-bit result and no indices or ownership effects qualifies. A writable descriptor slot, an owned buffer or a path through a field cannot supply this identity.

The [regression](../../source-rust/subsystems/compiler/tests/fact_transport/tier4_corpus_and_telemetry.rs) checks that the audit accepted equivalent inputs. Then it changes just the target place of the formal parameter, keeping the proof intact. The audit reports `SilentSubstitution` even though the input counts still balance. The unit test varies the path, access, width and offset independently.

### Results

All three validators passed on Linux, macOS and Windows for x86-64 and Arm64. We executed the Linux images on native x86-64 and emulated Arm64. The x86-64 test agreed with Psi. Both Linux images were byte-identical to the earlier builds with the two other validators. Each had 66 encoded instructions. The files occupied 4,408 bytes on x86-64 and 4,392 on Arm64. The verifier change allowed the same code to pass the audit.

Euclid and Fibonacci then passed all three validators on Linux x86-64. Their binaries and output matched the ordinary baseline builds byte for byte. Their exit codes were 12 and 161. These checks cover compilation of the console routine. The small slice case exercises the writes directly.

### The question for run 15

Can the audit distinguish two views starting at the same byte with different lengths? Use a three-byte backing array, compare a two-byte prefix with the whole view and subtract position 1 from each length. The answers must be 1 and 2. Replacing one length with the other while retaining the exact proof must fail.

## Run 15. Two views starting at the same byte

### An identity check and a missed use

The [fixture](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/distinct_views/main.omg) passes a two-byte prefix and the entire three-byte view to `remaining`. Subtracting position 1 from their lengths must give 1 and 2. Swapping the arguments changes the result. On [`f6e3bb851bc`](https://github.com/CathedralOS/Omega/commit/f6e3bb851bc241453096be76e1c2631ca7bd6142) these checks already passed. The [test](../../source-rust/subsystems/compiler/tests/fact_transport/tier4_corpus_and_telemetry.rs) also substitutes the length register from one subtraction into the other, without changing its position operand or proof. The verifier must report a silent substitution and still account for every input.

The same views expose a separate problem. In `full_check`, a successful read at `index` proves `index < whole.length`. After widening the byte and measuring the prefix, the function compares the original index with the whole length again. In `prefix_check`, only the descriptor used in that last comparison changes. For [5, 6, 8] and index 2, the first helper returns 8 XOR 2, or 10. The second must return zero.

All three native validators passed for the baseline. In the Psi dump the read used `ValueId(3)` for the length and `ValueId(1)` for the index. The conversion produced `ValueId(5)`. The prefix length was `ValueId(6)`. The final comparison used `ValueId(7)`, a fresh observation of the whole view in the first helper and of the prefix in the second. Both helpers still compared at run time. The [selector](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/scalar_graph/arithmetic/scoped_ranges/relations.rs) had required the length, read and repeated length to be adjacent.

### What can change between observations

A [byte write](../spec/terminal-psi/byte_views.md#values-and-observations) changes one byte and preserves the length. The second pair of helpers writes 7 to a separate mutable array, observes the length of another slice and compares the index with one of those lengths. At index 2 the write must occur in both helpers. Only `write_here` may return the other length, 2, unconditionally. `write_other` must return zero at that index.

Selection checks the machine, operation, obligation, proof identity, index and original length against the seal. To use a later length it also checks that the preceding shared observation supplied this access, including the place, path and runtime index operands. The read must borrow that view for shared access. The write needs mutable access to its destination.

The selector keeps the original length while tracking later shared observations of that same descriptor. Each must have the same path, indices and byte offset and yield an unsigned 64-bit value. A shared observation of a different descriptor can intervene without becoming a substitute. The sequence must stay in the same block, with continuous effect links and no ownership changes. An unknown operation or a new access ends the previous proof.

The [unit test](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/scalar_graph/arithmetic/integer_arithmetic/tests.rs) now checks the original length and the fresh length independently against the same accepted proof. The original selector returned no decision for the fresh length. A different descriptor, a different offset, an interrupted effect chain or a missing seal must never provide that proof.

### Effects on the executable

| Linux helper | x86-64 before | x86-64 after | Arm64 before | Arm64 after |
| --- | ---: | ---: | ---: | ---: |
| `full_check` | 9 instructions / 24 bytes | 5 / 15 | 8 / 32 | 5 / 20 |
| `prefix_check` | 8 / 25 | 8 / 25 | 8 / 32 | 8 / 32 |
| `write_here` | 9 / 26 | 5 / 17 | 11 / 44 | 5 / 20 |
| `write_other` | 9 / 25 | 9 / 25 | 10 / 40 | 10 / 40 |
| `remaining` | 13 / 44 | 13 / 44 | 8 / 32 | 8 / 32 |

All six control bodies retained their original bytes. The two shorter paths kept the requested load and store. Both dropped the second comparison and the choice of a fallback. Counts cover the whole function including both arms, with alignment padding excluded.

Across Linux, Windows and macOS, x86-64 selection went from 378 instructions to 368. The optimized, framed and encoded plans went from 348 to 340. On Arm64 the respective counts went from 371 to 361 and 339 to 331. Linux images shrank from 5,672 to 5,656 bytes on x86-64 and from 5,152 to 5,104 on Arm64.

Before and after the change, all three validators passed on all six targets. We executed the Linux images on native x86-64 and via QEMU on Arm64. The x86-64 tests agreed with Psi.

The [prefix sweep](fact_preservation.md#replay-the-prefix-sweep) exercised 65,792 pairs of index and prefix length per Linux target before and after. The new compiler also passed the six earlier sweeps. All twelve earlier sweep binaries matched run 14 byte for byte. The seven sweeps covered 920,320 inputs per architecture and 1,840,640 input and target combinations in total.

The [masked pattern search](../../samples/programs/collections/masked_pattern_search/main.omg) also uses overlapping slices and empty prefixes. Its Linux x86-64 executable retained the same bytes, exited zero and produced no output. The smaller helpers establish a code-size improvement. We did not measure an application speedup.

### Compilation cost for the two views

Each row summarizes six cold pairs for the unmodified fixture. We alternated which compiler ran first, starting with the baseline on CPUs 1 and 2 and the patch on CPU 1. Each cell gives medians for baseline → patch. We summed the stage times for each build before taking the combined median.

| CPU affinity | Selection (ms) | Optimization (ms) | Combined (ms) | Wall time (s) | Process CPU (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 and 2 | 68.37 → 45.37 | 52.18 → 37.92 | 119.31 → 88.56 | 18.52 → 18.72 | 21.71 → 21.99 |
| 1 | 37.00 → 45.19 | 31.71 → 32.61 | 68.12 → 77.01 | 20.83 → 18.67 | 20.30 → 18.10 |

On two CPUs, selection and optimization together took less time in four pairs. The paired median change was −51.39 ms with the baseline first and +6.66 ms with the patch first. Product resolution, which runs before selection, moved from 11.15 to 12.02 seconds. On CPU 1 the combined stages took less time in three pairs. The paired median change was +29.17 ms with the baseline first and −8.64 ms with the patch first. Product resolution moved from 11.65 to 10.96 seconds.

The Build and product frontends each recorded a miss and no restore for every build. All 24 programs exited zero and matched the corresponding validated executable byte for byte. The sign of the change depended on build order and CPU affinity. Neither experiment gives a stable estimate of the compilation cost.

### The Omega package

The [Omega comparison package](../../source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges_relations_and_queries/scoped_ranges_relations_and_queries.omg) already carried the original index, length and proof identity through scalar steps. It had no representation for a later observation of the same length. The package now takes explicit view identities for the place, path and runtime index list, with the byte offset on each length observation. These identify the view inside one machine. A shared address cannot establish that two lengths are equal.

The Rust selector collects the matching SSA values during a block walk. The Omega query follows the same effect chain for one comparison, so it need only normalize its two operands. It returns the original identity and length. The [test](../../source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges_relations_and_queries/scoped_ranges_relations_and_queries_test.omg) checks both operand orders and varies one premise at a time.

All three registered tests in this package and the five in [scoped_ranges](../../source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges/build.omg) passed on Linux x86-64 with the same results in native execution and Psi. The new test supplies its own observations. The CLI rejected a separate request for `TargetOperationCorrespondence` on the source package because it produces no target operations. The six-target checks above apply to the executable fixture. Compiling the package with the Rust compiler cannot establish agreement with a self-hosted compiler.

### The question for run 16

In run 15 an intervening access ended the current proof. What survives if two independent shared byte reads have separate seals and the later comparison needs the first one? Pass the same index into both reads, then change just the second index. Check which seal justified the comparison, including the operation and obligation. A shorter helper alone would miss a substituted identity.

## Run 16. Two checked reads

### Which read proved the bound

The [paired read fixture](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/paired_reads/main.omg) reads `left[first]` and `right[second]` and returns their XOR if a bound holds. In one call, the views start at the same address. The inputs are [5, 6, 8], the prefix of length 2, and indices 2 and 1. The two valid bounds give 14. Comparing the first index with the second length must give zero. A fourth helper uses the same index with two different arrays.

On `3a7c76e4e67` the original audit passed. In the first helper the checked operations were 2 and 5 with obligations 1 and 2. The comparison at operation 8 used the first index and a fresh length from operation 7. The selector had replaced the first proof with the second. A test asking for the identity of the first proof got no decision.

### Keeping the subjects separate

The [selector](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/scalar_graph/arithmetic/scoped_ranges/relations.rs) keeps the latest access and indexes earlier shared reads by the SSA index. It records each new length once, including the descriptor and position. An exact index and length pair takes precedence. For another observation of the length, the most recent matching read must precede that observation. Check the place, access, path, runtime indices, length offset and effect links. The second read needs its own matching seal. A write starts a new proof. An unknown operation, an ownership change, a missing seal or a broken effect link closes the earlier proof.

The tests reuse just the index, then just the descriptor, and reverse the operands. Exchanging the two accepted identities in a real plan produces two substitutions even though the total stays balanced. The [Omega query](../../source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges_relations_and_queries/scoped_ranges_relations_and_queries.omg) also follows the original proof across an independently sealed shared read. Its new test failed on native and Psi before the change. All four registered queries now agree on Linux x86-64. This tests the package with the Rust compiler.

### Effects on the executable

Both loads are still necessary. The redundant comparison and the path returning zero disappear in `first_bound` and `same_index`.

| Helper | Linux x86-64 instructions / bytes | Linux Arm64 instructions / bytes |
| --- | ---: | ---: |
| First bound | 10 / 28 → 6 / 19 | 9 / 36 → 6 / 24 |
| Second bound | 6 / 19 unchanged | 6 / 24 unchanged |
| Crossed bound | 10 / 28 unchanged | 9 / 36 unchanged |
| Same index | 10 / 28 → 6 / 19 | 9 / 36 → 6 / 24 |

The selected x86-64 instruction count fell from 251 to 241 and the encoded count from 228 to 220. Arm64 went from 248 to 238 and from 222 to 216. Alignment kept the x86-64 image at 5,064 bytes. The Arm64 image shrank from 4,784 to 4,768 bytes. The second and crossed bodies matched the baseline byte for byte on each architecture. The [paired read sweep](#replay-the-paired-read-sweep) checked 8,421,376 legal triples per architecture. The [masked search](../../samples/programs/collections/masked_pattern_search/main.omg) checks several bytes in its result. It has no matching repeated bound. Its x86-64 executable kept the same bytes, returned zero and produced no output.

### Compilation cost for the paired reads

Both compilers built the same `paired_reads` fixture. Each row shows the median for `3a7c76e4e67` followed by the median for the patch, across six pairs of cold Linux x86-64 builds with validation off. The order alternated, starting with the baseline on CPUs 1 and 2 and the patch on CPU 1. The combined column uses the sum of selection and optimization within each build.

| CPU affinity | Selection (ms) | Optimization (ms) | Combined (ms) | Wall time (s) | Process CPU (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 and 2 | 42.08 → 38.50 | 43.49 → 37.38 | 90.93 → 75.88 | 23.24 → 23.30 | 27.10 → 26.83 |
| 1 | 52.01 → 38.26 | 37.30 → 37.16 | 92.20 → 84.44 | 23.38 → 21.90 | 21.93 → 21.10 |

On two CPUs, the combined stages took less time in 3 of 6 pairs. The median paired change was +13.73 ms with the baseline first and −21.07 ms with the patch first. Median product resolution before native work changed from 15.85 to 14.69 seconds. On one CPU, the combined stages took less time in 3 of 6 pairs. The median paired change was +1.06 ms with the baseline first and −15.62 ms with the patch first. Median product resolution before native work changed from 12.87 to 12.67 seconds.

Each build used its own cache. The Build and product frontends each recorded one miss, one store and no restore. All 24 executables exited zero and matched the corresponding validated image. The transport suite ran concurrently on separate CPUs for part of the experiment. The paired change reversed with run order on both CPU sets. Shared machine load and variation before selection make the timing comparison inconclusive.

## Run 17. Wide addition and carry

### Two losses in the same application

On `3a7c76e4e67` the [fixed limb arithmetic example](../../samples/programs/arithmetic/fixed_limb_bignum/main.omg) ran correctly, but the audit reported four substitutions at selection. One addition expected values 36 and 38 and got 26 and 27. Selection had reused the normalized words that fed two unsigned widenings. The [smaller test](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/widened_sum/main.omg) adds two widened inputs and applies XOR with a third. At 4,294,967,295 plus 1 with salt 7 the answer is 4,294,967,303. Adding in the original width loses the carry.

After verifying those widenings, two failures remained at address normalization. One addition now expected 40 and 39 and got an unnamed temporary and 5. In an isolated copy of `bignum_add`, the temporary was the result of the preceding exact addition. The other input was the carry, supplied through a single edge. Neither addition had changed its mathematical inputs.

### What establishes operand identity

* The [conversion audit](../../source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/fact_transport/widening.rs) checks the source and destination types, the selected carrier and its definition site. It follows at most one unambiguous edge into a widening. It declines conversion aliases for a machine requiring entry normalization.
* The optimizer also reused the result of an exact cast in the sweep. The verifier checks the operation, obligation and accepted identity in the same machine against independently verified evidence. A mask alone cannot justify the cast.
* The [object verifier](../../source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/fact_transport.rs) checks the defining instruction of a temporary earlier in the same block, excludes intervening definitions and matches the arithmetic result by proof, operator and type. It compares literals against the original operands, whether they occur in an instruction or a temporary. The sweep materialized 4,294,967,295 separately on x86-64.
* A regression with the correct operation and seal but no source for one register passed before the stricter check. The selected arithmetic audit now rejects one or two missing operands. Changing an addend to the live third word also produces a substitution. The tests vary the producer, width, obligation and accepted identity and include a duplicate producer.

### What the stricter audit exposed

Treating an unknown operand as a failure caught two more transformations. The first full run with that rule passed 108 tests and failed two. Both failures involved [the same arithmetic workload](../../tools/bench/workloads/generics_heavy/main.omg). The weighted mix and the linear step compute products by 3 and 5. Address normalization replaced each product by an addition of a word and a shifted copy of that word. The [verifier](../../source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/fact_transport.rs) checks that the two inputs really are the same register and that the original verified product has the same typed input, result and operation. The original multiplier has to equal `1 + (1 << shift)`. A different register, shift or operation fails the check.

The [search sample](../../samples/programs/collections/masked_pattern_search/main.omg) exposed the second transformation at selection. The two lengths used in a subtraction and an addition are both at offset 8. One counts bytes and the other counts pattern elements. Selection moved both loads into the entry block, giving them temporary registers with no source value. The [entry checks](../../source-rust/subsystems/compiler/psi-to-native/verification/published-objects/src/fact_transport/entry_lengths.rs) verify the structural parameter, descriptor type, access, instruction, result width and memory record. They check for intervening definitions of the base or result. Only observations of the same fixed shared descriptor get the same name. Replacing the load's base while preserving the record now fails. The published search program agrees with the interpreter.

### Application and sweep

The x86-64 application now passes all three validators. It matches the [expected output](../../samples/programs/arithmetic/fixed_limb_bignum/expected_stdout.txt), produces no stderr and exits zero. The image matches the original build with the other two validators. The [carry sweep](#replay-the-carry-sweep) checks 65,536 input pairs in both orders and a small sum on each Linux architecture. The sweep images also match their baselines. This repair changes verification. It gives no evidence of a speedup.

Both new fixtures passed all three validators for Linux, macOS and Windows on x86-64 and Arm64. Native and interpreted tests agreed on Linux x86-64. The Linux Arm64 programs ran under QEMU. The other four targets were checked at emission.

## Run 18. A masked index at a call

At `311acca6e56` the checker refused a call that needed `index < bytes.length`. The guard supplied `(trial & 255) < size` and the contract supplied `size <= bytes.length`. Tracing the call showed both premises and the same unfolded mask in the goal. The order search only started from a value ID. The separate integer difference solver could not express the mask as a value plus a constant.

In a temporary copy of `paired_reads` at `/tmp/index`, replace the read helpers with the following code. Keep the trait, `main`, `done` and `wrong`. In `check`, keep the original three bytes and test `observe(@bytes[..], 2, 1) == 6`.

```omega
machine fetch(
    view: @[u8],
    index: u64
) -> u8
    requires index < view.length
{
    transition {
        _ -> view[index]
    }
}

machine observe(
    bytes: @[u8],
    size: u64,
    trial: u64
) -> u8
    requires size <= bytes.length
{
    let index: u64 = trial;
    let value: u8 = match index < size {
        true -> {
            fetch(bytes, index)
        },
        false -> 0
    };
    transition { _ -> value }
}
```

The [order search](../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/proofs/prove/ordering/comparison.rs) now uses one operand of an expression to look up candidate facts. It checks the entire expression for equality before taking an order or equality step. The remaining search still goes through value IDs and the kernel checks the resulting proof.

The [regression](../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/tests/proofs/required_floor.rs) uses `trial & 255` in place of `trial`. The strict guard passes with the required rules alone. With `index <= size`, index 1 can equal a one-byte view’s length. With the strict guard but `trial & 511` at the call, trial 256 and size 1 give a guarded index of zero and an actual index of 256. Both calls fail their precondition.

```sh
timeout 650 mbx test -p source-compiler --features test-support --test checking_required_floor --test checking_equation_facts </dev/null
timeout 300 mbx clippy -p lowered-program-to-checked-program --all-targets -- -D warnings </dev/null
```

On Linux x86-64 the masked example returned the expected byte 6. Psi and native execution both exited zero with empty streams. The registered test agreed and all three validators passed. After making the temporary copy above with `trial & 255`, run the following commands.

```sh
timeout 1500 mbx build -p omega </dev/null
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 180 target/debug/omega run /tmp/index/main.omg </dev/null
timeout 240 target/debug/omega build --target linux_x86_64 --validator FactTransportAccounting --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir /tmp/index-native /tmp/index/build.omg </dev/null &&
    timeout 10 /tmp/index-native/omega-program </dev/null
timeout 90 target/debug/omega build --compare-tests --target linux_x86_64 --build-dir /tmp/index-comp /tmp/index/build.omg </dev/null
```

The prefix case remains open. Create `let prefix: @[u8] = @bytes[..size];` inside the true arm and pass it to `fetch`. A plain index passes, but the masked call and the direct read `prefix[index]` still fail. Compare the length equation at prefix creation with the endpoint required by each obligation. Keep the negative control with `1 <= size` and `@bytes[1..size]`. At size 2 and index 1 that slice has length 1 and the checker correctly refuses the call.

Use identical inputs for the positive controls. In an earlier probe, removing the mask on 513 while expecting the byte at index 1 made the program trap. The unmasked index correctly took the zero branch. With trial 1 the expected byte stays the same in both cases.

## Live fact accounting

A comparison of two endpoints can miss a fact that disappears during a rewrite and returns before allocation. With `--validator FactTransportAccounting`, the Rust compiler retains the actual selection output and the plans after SIMD normalization, addressing, structural rewrites and selected optimization. It checks the accepted site, proof identity, contract clause and scope through allocation and the physical program read back from the encoder. The audit also checks exact operations at each distinct selected plan. A shared arithmetic result needs matching typed SSA definitions and both original proofs. A read immediately after record construction can use the scalar initializer of the same field. A block parameter can use the value supplied by its unique incoming edge. The verifier checks a folded immediate or a materialized literal against the original operation. For conversions and temporaries it reconstructs the identity of each operand as described in run 17.

These counts come from the Linux x86-64 [fact transport tests](../../source-rust/subsystems/compiler/tests/fact_transport/). Each row counts the final inventory once. An exact token and the obligation associated with it are separate records. Provenance identifies the original check even if a rewrite removed its opcode. It grants no new permission to use the proof.

| Workload | Preserved | Translated | Retained as provenance | Unresolved | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| `combined_boundaries` | 38 | 0 | 42 | 0 | 80 |
| `duplicate_exact_defs` | 26 | 0 | 20 | 0 | 46 |
| `generics_heavy` | 240 | 36 | 437 | 0 | 713 |
| `fact_probes` | 66 | 0 | 31 | 0 | 97 |
| `range_sweep` | 112 | 0 | 84 | 0 | 196 |
| `segmented_packet_checksum` | 57 | 1 | 28 | 0 | 86 |
| `returned_range` | 33 | 0 | 21 | 0 | 54 |
| `private_range` | 45 | 0 | 35 | 0 | 80 |
| `forwarded_range` | 47 | 0 | 31 | 0 | 78 |
| `guarded_argument` | 41 | 0 | 32 | 0 | 73 |
| `mixed_argument` | 47 | 0 | 39 | 0 | 86 |
| `carried_range` | 47 | 0 | 32 | 0 | 79 |
| `rotating_range` | 41 | 0 | 27 | 0 | 68 |
| `view_extent` | 29 | 0 | 21 | 0 | 50 |
| `distinct_views` | 39 | 0 | 39 | 0 | 78 |
| `paired_reads` | 42 | 0 | 39 | 0 | 81 |
| `widened_sum` | 31 | 3 | 23 | 0 | 57 |
| `masked_pattern_search` | 60 | 2 | 40 | 0 | 102 |
| **Total** | **1,041** | **42** | **1,021** | **0** | **2,104** |

The combined fixture previously left 31 records unresolved. The duplicate-add fixture left eight. Both now preserve their origins. The packet checksum exercises an increment after the cursor passes to a successor block. These eighteen workloads cover the audited ranges, orders and obligations. They cannot establish coverage of every source fact, target, optimizing rewrite or self-hosted compiler. Instruction counts in the preservation matrix measure a separate property.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 2400 mbx test --locked -p compiler --test fact_transport -- --nocapture --test-threads=2 </dev/null
```

The live native tests require complete accounting even in a normal test run. The separate comparison with the Omega-written compiler left ten seals unresolved during runs 13–17 because no self-hosted binary was available. For the additional cross-compiler check, set `OMEGA_SELF_HOST_BIN` to a built Omega-written compiler and `OMEGA_FACT_TRANSPORT_STRICT=1`. Export both variables before running the suite. The differential compares individual seal fingerprints with multiplicity.

### Why ten seals remain unresolved

The [differential test](../../source-rust/subsystems/compiler/tests/fact_transport/tier4_corpus_and_telemetry.rs) needs the Omega-written compiler to inspect Rust output, reject a damaged artifact and independently emit Psi from [the floor manifest](../../tools/bench/workloads/floor/build.omg). The manifest has an explicit `build` machine. In this checkout [`plan_target`](../../source/application/commands/build_command.omg) prepares that machine and returns false because execution is unavailable. [The command driver](../../source/application/commands/compile.omg) stops before `save_portable` if any target fails. [Upstream at `fec45439824`](https://github.com/CathedralOS/Omega/blob/fec4543982448fb58074bd2cf14e0adc76ddfeec/source/application/commands/build_command.omg#L617-L621) also stops at this point.

This is a source inspection. No Omega-written executable was supplied to the test. When a compiler with Build execution is available, use the exact manifest and a fresh output path. Compiling `main.omg` on its own would change the program being measured.

```sh
out=$(mktemp -d)
timeout 240 "$OMEGA_SELF_HOST_BIN" --emit-psi "$out/floor.psi" --target linux_x86_64 tools/bench/workloads/floor/build.omg </dev/null &&
    test -s "$out/floor.psi" &&
    OMEGA_FACT_TRANSPORT_STRICT=1 timeout 1200 mbx test --locked -p compiler --test fact_transport tier4_rust_vs_omega_self_host_differential -- --nocapture </dev/null
```

## Reproduction

From a clean worker, set `case_name=range_sweep` for the first run, `case_name=fact_probes` for runs 2–6, `case_name=returned_range` for run 7, `case_name=private_range` for run 8, `case_name=forwarded_range` for run 9, `case_name=guarded_argument` for run 10, `case_name=mixed_argument` for run 11, `case_name=carried_range` for run 12, `case_name=rotating_range` for run 13, `case_name=view_extent` for run 14, `case_name=distinct_views` for run 15, `case_name=paired_reads` for run 16 or `case_name=widened_sum` for run 17. Use a separate output directory for each compiler and record the revision, target and profile. These measurements used dev compilers with `CARGO_PROFILE_DEV_OPT_LEVEL=0`. The generated native program uses the fixture's normal optimization settings.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
timeout 1200 mbx build --locked -p omega --bin omega </dev/null
compiler=target/debug/omega
case_name=${case_name:-range_sweep}
cases=source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive
out=$(mktemp -d)
timeout 240 "$compiler" build --target linux_x86_64 --compare-tests --build-dir "$out/tests" "$cases/$case_name/build.omg" </dev/null
timeout 240 "$compiler" build --target linux_x86_64 --timings-tsv --validator FactTransportAccounting --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir "$out/image" "$cases/$case_name/build.omg" </dev/null
timeout 10 "$out/image/omega-program" </dev/null
objdump -D -b binary -m i386:x86-64 --start-address=4096 "$out/image/omega-program"
```

Use the call targets in the emitted entry to locate each function. Follow jumps to loop bodies and count work inside the back edge separately. Compare selected, optimized, framed and encoded counts in the timing table. A change in a leaf can disappear into alignment padding. An unchanged application can still be useful as a correctness control.

To reproduce the shared console check from run 14, use the same compiler and a new output directory for each program. Compare the executable, output and exit status with a build from the baseline without `FactTransportAccounting`.

```sh
for app in euclid_gcd fibonacci_golden; do
    timeout 240 "$compiler" build --target linux_x86_64 --validator FactTransportAccounting --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir "$out/$app" "samples/programs/arithmetic/$app/build.omg" </dev/null || exit 1
    code=0
    timeout 10 "$out/$app/omega-program" </dev/null || code=$?
    printf '%s exited %s\n' "$app" "$code"
done
```

### Replay the countdown sweep

In a temporary copy of `carried_range`, keep `build.omg` and everything before `public machine main()` in `main.omg`. Replace that entry with the following code. The expected result depends only on parity and trip count. It never computes the shifted mask. The loop also checks index zero.

```omega
machine raised(
    salt: u64,
    left: u64
) -> u64
    requires salt <= 255
{
    transition left > 0 && (salt & 1) == 1 {
        true -> salt | 256,
        false -> salt
    }
}

public machine main()
    crashes? Trap
{
    check();
    transition {
        _ -> visit(262143)
    }
    machine visit(index: u64)
        crashes? Trap
        terminates by index
    {
        let left: u64 = index >> 16;
        let word: u64 = (index >> 8) & 255;
        let salt: u64 = index & 255;
        let same: bool = relay(word, salt, left) == salt && wide(256, salt, left) == raised(salt, 1) && changed(word, salt, left) == raised(salt, left);
        transition same && index > 0 {
            true -> visit(index - 1),
            false -> finish(same)
        }
    }
    machine finish(ok: bool)
        crashes? Trap
    {
        transition ok {
            true -> done(),
            false -> wrong()
        }
    }
    machine done() {
    }
    machine wrong()
        crashes Trap
    {
        crash Trap;
    }
}
```

Build this copy with the same three validators. Run the published application for each target. The registered test alone calls only `check()`. Require exit zero with empty output. Use the unmodified fixture for instruction counts and timing.

### Replay the swap sweep

Start with a temporary copy of `rotating_range` and the countdown sweep above. Replace `raised` with this independent expectation.

```omega
machine expected(
    salt: u64,
    wide: bool
) -> u64
    requires salt <= 255
{
    transition wide && (salt & 1) == 1 {
        true -> salt | 256,
        false -> salt
    }
}
```

Replace the `let same` statement inside `visit` with these two statements. Keep the rest of the loop and the build and exit checks unchanged.

```omega
        let even: bool = (left & 1) == 0;
        let same: bool = relay(word, word ^ 255, salt, left) == salt
            && wide(256, word, salt, left) == expected(salt, even)
            && wide(word, 256, salt, left) == expected(salt, !even);
```

### Replay the prefix sweep

In a temporary copy of `distinct_views`, keep `check` and its helpers. Replace the entry with a call to `check()`, create two 256-byte arrays and pass them as a shared and a mutable slice to `visit` with trial 65,791. Byte `i` in the first array is `255 - i`. Fill the second with zeros. Reuse `finish`, `done` and `wrong` from the countdown sweep.

```omega
    machine visit(bytes: @[u8], dest: @mutable [u8], trial: u64)
        crashes? Trap
        requires bytes.length == 256 && dest.length == 256 && trial <= 65791
        terminates by trial
    {
        let size: u64 = trial >> 8;
        let index: u64 = trial & 255;
        let prefix: @[u8] = @bytes[..size];
        let expected: u64 = (index ^ 255) ^ size;
        let full: u64 = full_check(bytes, prefix, index);
        let short: u64 = prefix_check(bytes, prefix, index);
        dest[index] = 5;
        let here: u64 = write_here(@mutable dest[..], prefix, index);
        let touched: bool = dest[index] == 7;
        dest[index] = 5;
        let other: u64 = write_other(@mutable dest[..], prefix, index);
        let ok: bool = full == expected && here == size && touched && dest[index] == 7
            && ((index < size && short == expected && other == size)
            || (index >= size && short == 0 && other == 0));
        transition ok && trial > 0 {
            true -> visit(bytes, dest, trial - 1),
            false -> finish(ok)
        }
    }
```

The expected byte comes directly from the index. The two resets to 5 ensure one successful store cannot hide a missing store in the other helper. There are 257 prefix lengths and 256 valid indices in the whole view. Each combination calls all four helpers. Use the published entry to execute the loop, check for exit zero with empty output, and keep the original fixture for timing and code size.

### Replay the paired read sweep

Make a temporary copy of `paired_reads`. Keep `check` and its helpers. In `main`, call `check()` and declare two arrays of 256 bytes. Initialize `data` in descending order from 255 through 0 and `other` in ascending order from 0 through 255. Use this entry transition and loop, then the same `finish`, `done` and `wrong` helpers as the countdown sweep.

```omega
    transition {
        _ -> visit(@data[..], @other[..], 16842751)
    }
    machine visit(bytes: @[u8], other: @[u8], trial: u64)
        crashes? Trap
        requires bytes.length == 256 && other.length == 256 && trial <= 16842751
        terminates by trial
    {
        let size: u64 = trial >> 16;
        let first: u64 = trial & 255;
        let second: u64 = (trial >> 8) & 255;
        let prefix: @[u8] = @bytes[..size];
        let parallel: @[u8] = @other[..size];
        let ok: bool = match second < prefix.length && second < parallel.length {
            false -> second >= size,
            true -> {
                let expected: u64 = first ^ second;
                let early: u64 = first_bound(bytes, prefix, first, second);
                let late: u64 = second_bound(bytes, prefix, first, second);
                let control: u64 = crossed(bytes, prefix, first, second);
                let shared: u64 = same_index(bytes, parallel, second);
                second < size && early == expected && late == expected && shared == 255
                    && ((first < size && control == expected) || (first >= size && control == 0))
            }
        };
        transition ok && trial > 0 {
            true -> visit(bytes, other, trial - 1),
            false -> finish(ok)
        }
    }
```

The loop visits 257 lengths and all 256 × 256 pairs of indices. The second index must lie inside both shorter views. Exactly 256 × (0 + 1 + … + 256) triples reach the four helpers. Check the skipped inputs against `size` too. The expected XOR of two descending bytes is the XOR of the indices. A descending and an ascending byte at one index give 255.

### Replay the carry sweep

The committed `widened_sum` entry starts at trial 257 to keep interpreter runs short. In a temporary copy replace the initial call `visit(257)` with `visit(65535)`. The high byte gives the distance from the maximum unsigned 32-bit word and the low byte gives the second addend. Check addition in both orders against the 64-bit expression `(4294967295 + delta) - distance`. The third call adds the two small words. XOR each result with the trial number to keep the spare input live.

For both sweeps, build the copy with the three validators in [Reproduction](#reproduction). Execute the published program and require exit zero with empty streams. To check the application with the same compiler and output directory, run the following commands.

```sh
sample=samples/programs/arithmetic/fixed_limb_bignum
timeout 620 "$compiler" build --target linux_x86_64 --validator FactTransportAccounting --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir "$out/bignum" "$sample/build.omg" </dev/null &&
    timeout 20 "$out/bignum/omega-program" </dev/null >"$out/actual" 2>"$out/errors" &&
    test ! -s "$out/errors" &&
    cmp "$sample/expected_stdout.txt" "$out/actual"
```
