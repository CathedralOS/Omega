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

### What to check on the next run

Trace both the default optimization selection and any explicitly enabled pass. A trace inside the packed promotion pass alone missed the baseline scalar path. When two descriptor lengths get distinct IDs, record the exact reads and intervening effects before considering reuse. Check work settlements on ordinary field reads even if the obligation list is empty.

**Open question from [the live audit](https://github.com/CathedralOS/Omega/pull/17467).** Does baseline scalar optimization receive a callee's return bound when no addressing or control-flow rewrite changed the function? Compare `(bounded(word) & (salt << 8)) ^ salt` with a callee that admits 256 instead of 255. Use `salt <= 255` and have each callee return the input within its bound and zero above it. At `word = 256`, `salt = 1`, the answers must be 1 and 257. The Linux x86-64 probe on `b767796eec5` kept a shift, AND and XOR in both bodies. Trace the return range from selection to the graph optimizer and check the first point where the register identity may change.

### Timing procedure

For compiler costs, pin each compiler process to CPUs 1 and 2 with `taskset -c 1,2`. Use fresh build directories for six pairs and alternate which compiler runs first. Record the third TSV column in microseconds for Native 05 and 06 and measure elapsed process time separately. Omit both validator flags for this timing run.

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

## Live fact accounting

A comparison of two endpoints can miss a fact that disappears during a rewrite and returns before allocation. With `--validator FactTransportAccounting`, the Rust compiler retains the actual selection output and the plans after SIMD normalization, addressing, structural rewrites and selected optimization. It checks the accepted site, proof identity, contract clause and scope through allocation and the physical program read back from the encoder. The audit also checks exact operations at each distinct selected plan. A shared arithmetic result needs matching typed SSA definitions and both original proofs. A read immediately after record construction can use the scalar initializer of the same field. A block parameter can use the value supplied by its unique incoming edge. The verifier checks a folded immediate against the literal from the original operation.

These counts come from the Linux x86-64 [fact transport tests](../../source-rust/subsystems/compiler/tests/fact_transport/). Each row counts the final inventory once. An exact token and the obligation associated with it are separate records. Provenance identifies the original check even if a rewrite removed its opcode. It grants no new permission to use the proof.

| Workload | Preserved | Translated | Retained as provenance | Unresolved | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| `combined_boundaries` | 38 | 0 | 42 | 0 | 80 |
| `duplicate_exact_defs` | 29 | 0 | 17 | 0 | 46 |
| `generics_heavy` | 240 | 36 | 437 | 0 | 713 |
| `fact_probes` | 66 | 0 | 31 | 0 | 97 |
| `range_sweep` | 112 | 0 | 84 | 0 | 196 |
| `segmented_packet_checksum` | 57 | 1 | 28 | 0 | 86 |
| **Total** | **542** | **37** | **639** | **0** | **1,218** |

The combined fixture previously left 31 records unresolved. The duplicate-add fixture left eight. Both now preserve their origins. The packet checksum exercises an increment after the cursor passes to a successor block. These six workloads cover the audited ranges, orders and obligations. They cannot establish coverage of every source fact, target, optimizing rewrite or self-hosted compiler. Instruction counts in the preservation matrix measure a separate property.

```sh
export OMEGA_LIBRARY_ROOT=$PWD/source/library
timeout 2400 mbx test --locked -p compiler --test fact_transport -- --nocapture --test-threads=2 </dev/null
```

The live native tests require complete accounting even in a normal test run. For the additional cross-compiler check, set `OMEGA_SELF_HOST_BIN` to a built Omega-written compiler and `OMEGA_FACT_TRANSPORT_STRICT=1`. The differential compares individual seal fingerprints with multiplicity and checks that the self-host rejects a tampered artifact.

## Reproduction

From a clean worker, set `case_name=range_sweep` for the first run. Use a separate output directory for each compiler and record the revision, target and profile. These measurements used dev compilers with `CARGO_PROFILE_DEV_OPT_LEVEL=0`. The generated native program uses the fixture's normal optimization settings.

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
