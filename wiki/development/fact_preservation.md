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

## Run 1. Guarded masks

[Range sweep](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/range_sweep/main.omg) covers nine guarded, direct and widened groups. The registered checks cover cutoffs. The native entry compares each pair for 65,536 inputs. [The measured change](https://github.com/CathedralOS/Omega/pull/17285) on `d20f562f19c` reduced the two mask bodies from 35 bytes each to 11 and 13 bytes through return. Independent calls and dependent calls responded differently. Keep the [profitability study](../drafts/measurements/guarded_profitability.md) separate from the measurements on that PR.

## Runs 2–6. Five proof families

[The shared fixture](../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/fact_probes/main.omg) makes every result observable. Its registered check verifies boundary answers, record contents and zero, even and odd loop counts. Use `case_name=fact_probes` in the reproduction commands. [The change](https://github.com/CathedralOS/Omega/pull/17378) compares the compiler at `ba1122c971c` with `7a97c2afd8f` using identical source. Counts for a leaf include its return and exclude alignment padding.

### Where the proofs took effect

- **Masks.** The selector knew both endpoints. Its old query rejected any interval extending above the mask’s first zero bit. The new query checks whether every bit in the complement is zero throughout the interval. The interval 0–512 is a counterexample to checking only the endpoints. The regression enumerates all 8,421,376 byte interval and mask combinations.
- **Order.** Both requirements survived as exact, separate rows. The comparison query can use two rows sharing an immutable formal when the table has at most 16 pairs. The original lookup still reports a missing direct row. Tests cover all 64 combinations of possible orders against concrete triples, reverse lookups, contradictory premises and the search limit.
- **Bounds.** The accepted seal named the index and the first length. In the trace the checked read used `ValueId(3)` for length, then the same descriptor produced `ValueId(5)`. Selection accepts a fresh ID only for an adjacent length, shared read and identical length with one effect chain and no ownership changes. It still requires the exact admitted seal. A different place, effect gap or stale seal closes the window. The deleted comparison implemented a source conditional after the read. The checked access remains.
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

### What to check next

Does an unchanged word keep its bound when a loop carries it to another private call? A countdown that passes a byte through three iterations still emitted the shifted AND. Inspect the jump bindings and the original call in `--dump-psi`. Then check what legalization did to the argument ID. Compare a wider entry and a back edge that replaces the word with 256.

## Live fact accounting

A comparison of two endpoints can miss a fact that disappears during a rewrite and returns before allocation. With `--validator FactTransportAccounting`, the Rust compiler retains the actual selection output and the plans after SIMD normalization, addressing, structural rewrites and selected optimization. It checks the accepted site, proof identity, contract clause and scope through allocation and the physical program read back from the encoder. The audit also checks exact operations at each distinct selected plan. A shared arithmetic result needs matching typed SSA definitions and both original proofs. A read immediately after record construction can use the scalar initializer of the same field. A block parameter can use the value supplied by its unique incoming edge. The verifier checks a folded immediate against the literal from the original operation.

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
| **Total** | **752** | **37** | **800** | **0** | **1,589** |

The combined fixture previously left 31 records unresolved. The duplicate-add fixture left eight. Both now preserve their origins. The packet checksum exercises an increment after the cursor passes to a successor block. These eleven workloads cover the audited ranges, orders and obligations. They cannot establish coverage of every source fact, target, optimizing rewrite or self-hosted compiler. Instruction counts in the preservation matrix measure a separate property.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 2400 mbx test --locked -p compiler --test fact_transport -- --nocapture --test-threads=2 </dev/null
```

The live native tests require complete accounting even in a normal test run. For the additional cross-compiler check, set `OMEGA_SELF_HOST_BIN` to a built Omega-written compiler and `OMEGA_FACT_TRANSPORT_STRICT=1`. The differential compares individual seal fingerprints with multiplicity and checks that the self-host rejects a tampered artifact.

## Reproduction

From a clean worker, set `case_name=range_sweep` for the first run, `case_name=fact_probes` for runs 2–6, `case_name=returned_range` for run 7, `case_name=private_range` for run 8, `case_name=forwarded_range` for run 9, `case_name=guarded_argument` for run 10 or `case_name=mixed_argument` for run 11. Use a separate output directory for each compiler and record the revision, target and profile. These measurements used dev compilers with `CARGO_PROFILE_DEV_OPT_LEVEL=0`. The generated native program uses the fixture's normal optimization settings.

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
