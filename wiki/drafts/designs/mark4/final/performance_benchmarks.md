# Mark IV Performance & Memory Benchmarks (Wave 3 `cfa113d07ad` & Wave 5 `bcfceb508470`)

**Cohort isolation rule:** Measurements across `windows_x86_64`, `macos_arm64`, and `linux_x86_64` — and between the contended local Windows desktop (`worker-82` at Wave 3) and the dedicated LAN VMs (`omega-win`, `omega-mac`, `omega-linux` at Wave 5) — are reported in strictly separate cohorts. `PipelineStats` (`--stats`) was OFF on every timed run; paired runs used 1 warmup pair followed by `N = 5` counterbalanced `AB / BA / BA / AB / BA` pairs (`t_{0.975, df=4} = 2.776445`). Speedups from fail-fast aborts (`rc != 0`) are never credited as compilation speedups.

**Evaluated binaries & commits:**
- **`windows_x86_64` (`omega-win` LAN VM, 16 cores, 11.9 GiB RAM, Wave 5 on `bcfceb508470`):**
  - `Rust0_ea3`: pre-built clean `origin/main` Rust binary at `ea3c39c164505293ce54b2328340271850896227` (`172,749,312 B`), `OMEGA_LIBRARY_ROOT` pointing to `bcfceb508470`.
  - `Stage1_w4_win`: Wave 4 native `windows_x86_64` binary compiled from `bcfceb508470` `source/application/build.omg` by `Rust0_ea3` (`7,799,808 B`, SHA-256 `e0ea1ad87720036eb884385683fa3d543996500ca044c5bd21e9f726317806e2`, Stage-1 build wall `675,057.72 ms`, Peak WS `9,623,662,592 B` = `8.96 GiB`).
- **`windows_x86_64` (Local Windows desktop `worker-82`, Wave 3 on `cfa113d07ad`):**
  - `Rust0_w82`: `e44e1d16b6fa967f5c28ddcc9d2d2719c0409289`; `Stage1_B_win`: `7,653,376 B` (Stage-1 build wall `543.638 s`).
- **`macos_arm64` (`omega-mac` LAN VM, 10 cores, 16 GiB RAM, Wave 5 on `bcfceb508470`):**
  - `Rust0_ca1`: pre-built clean Rust binary at `ca1451072000e67f5d3a2072778c96776e5bd609` (`139 MiB`).
  - `Stage1_mac`: Wave 4 native `macos_arm64` Mach-O binary compiled from `bcfceb508470` `source/application/build.omg` by `Rust0_ca1` (`6,550,208 B`, SHA-256 `ad7634b0c6dfe2d07b46a61cc77142433bee1a074ff0b2c3f3aaa43452094d69`, Stage-1 build wall `303.09 s` real / `2,100.05 s` user / `59.44 s` sys, Max RSS `6,200,803,328 B` = `5.78 GiB`).
- **`linux_x86_64` (`omega-linux` LAN VM, 16 cores, 11 GiB RAM + 4.0 GiB swap):**
  - Wave 3 (`cfa113d07ad`): `Rust0_8c6` (`8c6bed13ff4`, `165,800,904 B`) vs `Rust0_branch` (`cfa113d07ad`, `165,590,664 B`).
  - Wave 5 (`bcfceb508470`): `Rust0_8c6` (`8c6bed13ff4`) vs `Rust0_br` (`cfa113d07ad`) running against Wave 4 `OMEGA_LIBRARY_ROOT` (`bcfceb508470`). Stage-1 ELF64 did not emit on Linux due to the pre-existing `origin/main` Rust `guided.rs:2316:51` panic (`min = 4090, max = 4088`).

---

## 1. Controlled Memory Accounting (`source/subsystems/compiler/mark4_bench/`)

Measured by `source/subsystems/compiler/mark4_bench/probe/build.omg` (`resolve_layouts` oracle verified: `resolve_layouts_match=1`), paired with 4/4 passing tests in `source/subsystems/compiler/mark4_bench/mark4_bench_test.omg` on both Psi interpreter and native execution (`windows_x86_64` at Wave 3 & Wave 5; `macos_arm64` at Wave 5).

**Platform stack-size limit uncovered in Wave 5:** On `omega-mac` (`macos_arm64`), `mark4_bench/probe` compiled through checking and failed at native emission (`r0_mac_probe_build`, `rc=1`, `41.29 s`, Max RSS `4.55 GiB`) because the probe's stack-allocated compiler tables (`StreamDeclIndex` 9.52 MiB + `CheckState` 847 KiB + `CfgStates` 476 KiB = `16,163,264 B` on the call path) exceed the `macos_arm64` 8 MiB loader stack (`8,388,608 B`). On `omega-linux` (`linux_x86_64`), `probe` hit the pre-existing Rust `guided.rs:2316:51` panic (`rc=101`, `1:20.05`, Max RSS `4,384,524 KiB`). On `omega-win` (`windows_x86_64`), `probe` built (`108.412 s`, Peak WS `4,154,503,168 B`) and executed cleanly (`2.993 s`, Peak WS `20,606,976 B`).

### 1.1 Allocated Capacities (Wave 3 Desktop & Wave 5 `omega-win` Agree Byte-for-Byte)

| Representation / Buffer | Storage Class | Base A (`9d46a15a536`) (`B`) | Wave 3 `cfa113d07ad` (`B`) | Wave 5 `omega-win` `bcfceb508470` (`B`) | Delta vs Base A (`B` / `%`) |
| --- | --- | ---: | ---: | ---: | ---: |
| `TerminalMachine` | Stack / leaf IR arena | 161,544 | 161,544 | 161,544 | 0 |
| `CheckState` | Stack / checker state | 847,064 | 847,064 | 847,064 | 0 |
| `CfgStates` | Stack / CFG dataflow | 475,680 | 475,680 | 475,680 | 0 |
| `CheckAux` | Stack / checker aux | 12,112 | 12,112 | 12,112 | 0 |
| `WorkScratch` | Stack / checker scratch | 23,064 | 23,064 | 23,064 | 0 |
| `AeGraph` | Stack / e-graph DP | 58,896 | 58,896 | 58,896 | 0 |
| `MachineValueRanges` | Stack / backend intervals | 1,584 | 1,584 | 1,584 | 0 |
| `ProvedValueRanges` | Stack / proved intervals | 50,952 | 50,952 | 50,952 | 0 |
| `RegAllocPlan` | Stack / regalloc plan | 32,056 | 32,056 | 32,056 | 0 |
| `OutputBuffer` | Stack / machine code buffer | 236,432 | 236,432 | 236,432 | 0 |
| `Pe64Image` | Stack / PE64 emission | 66,584 | 66,584 | 66,584 | 0 |
| `PublishedBodyMeta` | Stack / body meta record | 40 | 40 | 40 | 0 |
| `ProjectPool` buf cap | `META_CAP+32KiB+RETAINED+STREAM_WIN` | 1,474,560 | 1,474,560 | 1,474,560 | 0 |
| `RETAINED_CAP` | Retained metadata slab | 1,179,648 | 1,179,648 | 1,179,648 | 0 |
| `StreamDeclSummary` | Per-decl streaming record | 56 | 104 | 104 | +48 (+85.71%) |
| `StreamDeclIndex` | Streaming index (`65,536` decl cap) | 5,980,216 | 9,519,176 | 9,519,176 | +3,538,960 (+59.18%) |

### 1.2 Live Bytes vs. Allocated Capacity & In-Process Kernel Timings (`omega-win` Wave 5 vs Wave 3 Desktop)

| Probe Metric | Wave 3 Desktop (`cfa113d07ad`) | Wave 5 `omega-win` (`bcfceb508470`) | Notes |
| --- | --- | --- | --- |
| `LIVE TerminalMachine_floor` | `live=144 B` / `cap=161,544 B` (`0.08%`) | `live=144 B` / `cap=161,544 B` (`util_bps=8`) | Deterministic live utilization |
| `LIVE OutputBuffer_floor` | `live=7 B` / `cap=236,432 B` (`<0.01%`) | `live=7 B` / `cap=236,432 B` (`util_bps=0`) | Deterministic live utilization |
| `LIVE StreamDeclIndex_30decls` | `live=891 B` / `cap=9,519,176 B` (`aux=6`) | `live=891 B` / `cap=9,519,176 B` (`aux=6`) | 3-package eviction deduplication |
| `LEDGER` (`ExtentLedger`) | `granted=81,920`, `peak=65,536`, `released=81,920` | `granted=81,920`, `peak=65,536`, `released=81,920` | 0 leaked bytes |
| `TIME check_machine_floor` (50 iters) | `166,500 ns` (`3,330 ns/iter`) | `276,700 ns` (`5,534 ns/iter`) | Separate CPU hardware |
| `TIME emit_pipeline_opt_floor` (50 iters) | `980,100 ns` (`19,602 ns/iter`) | `1,025,000 ns` (`20,500 ns/iter`) | Separate CPU hardware |
| `TIME reset_program` (50 iters) | `5,500 ns` (`110 ns/iter`) | `8,100 ns` (`162 ns/iter`) | Separate CPU hardware |
| `TIME stream_decl_record_3x10` (1 iter) | `125,100 ns` (`aux=6`) | `43,000 ns` (`aux=6`) | Separate CPU hardware |

---

## 2. `macos_arm64` Cohort (`omega-mac`, Wave 5 on `bcfceb508470`, `N = 5` Paired)

### 2.1 Paired Compile Trials (`Rust0_ca1` vs `Stage1_mac`, `paired_mac_exact.tsv`)

Warmup pair `0` is recorded for transparency and excluded from `N = 5` statistics (`pair_idx = 1..5`).

| Workload | Compiler | Exit | Raw 5 Compile Walls (`ms`) | Mean (`ms`) | SD (`ms`) | 95% CI (`ms`) | Max RSS Mean (`MiB`, 95% CI) | Binary (`B`) |
| --- | --- | ---: | --- | ---: | ---: | --- | --- | ---: |
| `floor` | `Rust0_ca1` | `0` | 106.098, 106.456, 107.708, 107.313, 105.782 | **106.671** | 0.814 | [105.660, 107.683] | 218.525 [212.233, 224.817] | 33,056 |
| `floor` | `Stage1_mac` | `0` | 6.335, 5.791, 6.289, 6.546, 5.755 | **6.143** | 0.352 | [5.706, 6.580] | 23.344 [23.344, 23.344] | 66,168 |
| `generics_heavy` | `Rust0_ca1` | `0` | 237.837, 246.940, 237.183, 228.604, 243.201 | **238.753** | 6.948 | [230.125, 247.381] | 286.569 [277.956, 295.181] | 33,056 |
| `generics_heavy` | `Stage1_mac` | `-11` (SIGSEGV) | 5.990, 5.763, 5.820, 6.203, 5.775 | 5.910 *(crash)* | 0.187 | [5.678, 6.143] | 24.391 [24.391, 24.391] | 0 |
| `math_kernel` | `Rust0_ca1` | `0` | 57980.701, 58009.627, 58281.189, 59020.776, 58454.610 | **58,349.381** | 423.631 | [57,823.373, 58,875.388] | 1,900.241 [1,881.168, 1,919.313] | 0 (lib) |
| `math_kernel` | `Stage1_mac` | `1` (`emit err=6`) | 62.007, 61.372, 64.231, 62.259, 62.214 | 62.417 *(abort)* | 1.074 | [61.083, 63.751] | 26.484 [26.484, 26.484] | 0 |

- **`floor` speedup (`rc=0` both):** `Stage1_mac` compiles `floor` **17.36× faster** than `Rust0_ca1` (`6.143 ms` vs `106.671 ms`, paired diff `-100.528 ms`) at **9.36× lower Max RSS** (`23.34 MiB` vs `218.53 MiB`).
- **Single-shot `omega-mac` Wave 5 runs (`Rust0_ca1`):** `simd` (`rc=0`, `1.43 s`, Max RSS `830,095,360 B`, Mach-O `49,472 B`); `math-kernel --tests` (`rc=0`, `186.96 s`, Max RSS `2,725,330,944 B`, `22/22`); `mark4_phase0_repro --tests` (`rc=0`, `25.26 s`, Max RSS `4,528,586,752 B`, `9/9`); `mark4_adversarial_tests --tests` (`rc=0`, `34.90 s`, Max RSS `5,661,376,512 B`, `20/20`); `mark4_bench --tests` (`rc=0`, `36.63 s`, Max RSS `5,125,373,952 B`, `4/4`); `psi-to-native --tests` (`rc=1`, `30.78 s`, Max RSS `3,042,050,048 B`, `45/46` — single failure `product_combine_arm64_emit` signal 11 on native).

### 2.2 `omega-mac` Emitted Mach-O Runtime Speed (`N = 5`, `rc = 0`, `runtime_mac_exact.tsv`)

| Workload | Compiler | Binary (`B`) | Raw 5 Runs (`ms`) | Mean (`ms`) | SD (`ms`) | 95% CI (`ms`) |
| --- | --- | ---: | --- | ---: | ---: | --- |
| `floor` | `Rust0_ca1` | 33,056 | 6.129, 5.055, 4.843, 4.643, 5.004 | **5.135** | 0.579 | [4.416, 5.853] |
| `floor` | `Stage1_mac` | 66,168 | 5.846, 5.158, 4.723, 4.761, 5.378 | **5.173** | 0.466 | [4.595, 5.751] |
| `generics_heavy` | `Rust0_ca1` | 33,056 | 6.683, 5.096, 4.832, 4.716, 4.982 | **5.262** | 0.807 | [4.259, 6.264] |
| `simd` | `Rust0_ca1` | 49,472 | 10.037, 8.408, 7.463, 6.409, 5.871 | **7.638** | 1.659 | [5.577, 9.698] |

Runtime execution speed on `floor` Mach-O is indistinguishable within noise (`5.173 ms` `Stage1_mac` vs `5.135 ms` `Rust0_ca1`).

---

## 3. `windows_x86_64` Cohorts (`omega-win` Wave 5 + Local Desktop Wave 3)

### 3.1 `omega-win` Wave 5 Single-Shot & Stage-1/Stage-2 (`bcfceb508470`)

`omega-win` (`heavy.lock`) became occupied by an unrelated GUI/audio gate (`win-audio-gui-v4`) immediately before Step 5 `N=5` paired runs could launch; Steps 1–4 completed cleanly and produced exact Wave 5 `omega-win` measurements:

| Run (`omega-win` `bcfceb508470`) | Compiler | Exit | Wall (`ms`) | Peak WS (`B` / `MiB`) | Emitted (`B`) | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `source/application/build.omg` (Stage-1) | `Rust0_ea3` | `0` | 675,057.72 | 9,623,662,592 (`9,177.8 MiB`) | 7,799,808 | `omega_w4_stage1.exe` |
| `floor` (Stage-2 build) | `Stage1_w4_win` | `0` | 40.956 | 1,941,504 (`1.85 MiB`) | `omega-out.exe` | Exec wall `48.371 ms` (`2.01 MiB`) |
| `generics_heavy` (Stage-2 build) | `Stage1_w4_win` | fail | 477.195 | 26,157,056 (`24.95 MiB`) | 0 | `err=6, stage=lex, pos=0` |
| `generics_heavy` (`--emit-psi`) | `Stage1_w4_win` | fail | 1,910.605 | 28,200,960 (`26.89 MiB`) | 0 | `err=7, stage=check` (`fold_ring8`) |
| `math-kernel` (Stage-2 build) | `Stage1_w4_win` | fail | 1,732.798 | 28,475,392 (`27.16 MiB`) | 0 | Reaches `levels.omg:109:16` `stage=emit` |
| `mark4_phase0_repro --tests` | `Rust0_ea3` | `0` | 59,113.056 | 4,271,902,720 (`4,074.0 MiB`) | — | `9/9` Psi + native (199 files) |
| `mark4_adversarial_tests --tests` | `Rust0_ea3` | `0` | 83,307.471 | 6,518,960,128 (`6,217.0 MiB`) | — | `20/20` Psi + native (265 files) |
| `mark4_bench --tests` | `Rust0_ea3` | `0` | 84,450.105 | 4,635,025,408 (`4,420.3 MiB`) | — | `4/4` Psi + native (203 files) |
| `mark4_bench/probe` (build + run) | `Rust0_ea3` | `0` | 108,412.324 + 2,992.870 | `3,962.0 MiB` / `19.65 MiB` | — | `resolve_layouts_match=1` |
| `math-kernel --tests` | `Rust0_ea3` | `0` | 349,634.769 | 2,882,494,464 (`2,749.0 MiB`) | — | `22/22` Psi + native (87 files) |
| `simd` (`tools/bench/runtime/simd`) | `Rust0_ea3` | `0` | 3,629.352 | 774,225,920 (`738.4 MiB`) | `omega-program.exe` | Compiled & published |
| `source-to-psi` (combined 3 groups) | `Rust0_ea3` | `124` (600s timeout) | 600,834.417 | 6,120,255,488 (`5,836.7 MiB`) | — | Timed out inside `SoundnessTests::run` |

### 3.2 Local Desktop Wave 3 `N = 5` Paired Cohort (`Rust0_w82` vs `Stage1_B_win`, `cfa113d07ad`)

| Workload | `Rust0_w82` Mean [95% CI] (`ms`) | `Stage1_B_win` Mean [95% CI] (`ms`) | `Rust0_w82` Bytes | `Stage1_B_win` Bytes | Notes |
| --- | ---: | ---: | ---: | ---: | --- |
| `floor` (`rc=0` both) | **253.759** [235.096, 272.422] | **20.103** [15.219, 24.987] | 1,024 | 66,560 | **12.62× faster**, Peak WS `21.1 MiB` vs `213.2 MiB` (`10.13×` lower) |
| `generics_heavy` | **673.576** [595.407, 751.746] | 20.483 [18.384, 22.582] *(fail)* | 5,120 | 0 (`err=6`) | `Stage1_B_win` aborts at `stage=lex` |
| `math_kernel` | **91,409.674** [81,719.634, 101,099.715] | 49.0 *(fail)* | 0 (lib) | 0 | `Stage1_B_win` hits `ProjectPool` cap |

**Wave 3 Windows PE64 Runtime (`N = 5`, `rc = 0`):** `floor` `Rust0_w82` mean `5.224 ms` (`SD=1.193`, 95% CI `[3.742, 6.705]`) vs `Stage1_B_win` mean `5.294 ms` (`SD=0.605`, 95% CI `[4.543, 6.045]`); `generics_heavy` `Rust0_w82` `4.745 ms` (`[3.689, 5.800]`); `simd` `Rust0_w82` `14.062 ms` (`[13.280, 14.843]`); `mark4_bench/probe` `16.194 ms` (`[14.607, 17.782]`, `2,436,608 B`).

---

## 4. `linux_x86_64` Cohort (`omega-linux`, Wave 3 `cfa113d07ad` & Wave 5 `bcfceb508470`, `N = 5` Paired)

Note: Because Rust Stage-0 panics in `guided.rs:2316:51` on `source/application/build.omg` on Linux, both Wave 3 and Wave 5 Linux paired tables compare `Rust0_8c6` (`8c6bed13ff4`) against branch Rust `Rust0_br` (`cfa113d07ad`), showing `source/library/` impact on `Rust0` compilation stability and runtime output.

### 4.1 Wave 5 Linux Paired Compile (`bcfceb508470` `OMEGA_LIBRARY_ROOT`, `paired_lin_w4.tsv`, `N = 5`)

| Workload | Compiler | Exit | Raw 5 Compile Walls (`ms`) | Mean (`ms`) | SD (`ms`) | 95% CI (`ms`) | Max RSS Mean (`MiB`, 95% CI) | Binary (`B`) |
| --- | --- | ---: | --- | ---: | ---: | --- | --- | ---: |
| `floor` | `Rust0_8c6` | `0` | 292, 244, 230, 300, 241 | 261.400 | 32.137 | [221.496, 301.304] | 538.874 [520.078, 557.670] | 4,152 |
| `floor` | `Rust0_br` | `0` | 195, 198, 191, 188, 185 | 191.400 | 5.225 | [184.912, 197.888] | 503.358 [488.819, 517.897] | 4,152 |
| `generics_heavy` | `Rust0_8c6` | `0` | 472, 538, 820, 841, 739 | 682.000 | 167.638 | [473.850, 890.150] | 625.587 [610.269, 640.904] | 7,944 |
| `generics_heavy` | `Rust0_br` | `0` | 521, 551, 611, 776, 895 | 670.800 | 159.453 | [472.813, 868.787] | 637.465 [624.997, 649.932] | 7,944 |
| `math_kernel` | `Rust0_8c6` | `0` | 89146, 73517, 111493, 115962, 115749 | 101,173.400 | 19,020.908 | [77,555.824, 124,790.976] | 2,442.247 [2,415.891, 2,468.603] | 0 (lib) |
| `math_kernel` | `Rust0_br` | `0` | 83437, 77720, 110676, 110602, 114176 | 99,322.200 | 17,289.973 | [77,853.864, 120,790.536] | 2,424.998 [2,388.860, 2,461.137] | 0 (lib) |

### 4.2 Wave 3 Linux Paired Compile (`cfa113d07ad`, `paired_compile.tsv`, `N = 5`)

| Workload | `Rust0_8c6` Mean [95% CI] (`ms`) | `Rust0_branch` Mean [95% CI] (`ms`) | `Rust0_8c6` RSS (`MiB`) | `Rust0_branch` RSS (`MiB`) | Binary (`B`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `floor` | 218.000 [212.447, 223.553] | 227.000 [223.074, 230.926] | 529.123 [513.225, 545.022] | 547.935 [527.677, 568.194] | 4,152 |
| `generics_heavy` | 454.600 [440.211, 468.989] | 459.600 [439.376, 479.824] | 650.524 [635.120, 665.929] | 647.970 [633.567, 662.372] | 7,944 |
| `math_kernel` | 63,804.6 [63,145.7, 64,463.5] | 63,397.0 [62,695.8, 64,098.2] | 2,478.189 [2,456.151, 2,500.227] | 2,474.441 [2,434.819, 2,514.062] | 0 (lib) |

- **Wave 5 vs Wave 3 `Rust0` compile-time note:** `math_kernel` compile wall on `omega-linux` rose from ~`63.6 s` in Wave 3 to ~`100 s` (`±23 s`) in Wave 5 with `Rust0_8c6` and `Rust0_br` tracking identically (`101.2 s` vs `99.3 s`), matching Wave 4 `source/library/` growth across both `Rust0` binaries (`simd` single-shot remained `2.70 s` vs `2.48..2.80 s`, ELF64 `10,744 B`; `math-kernel --tests` `4:35.96`, `22/22`, Max RSS `3,441,952 KiB`).

### 4.3 Linux ELF64 Runtime Speed (`N = 5`, `rc = 0`, microseconds)

| Cohort | Workload | Compiler | Size (`B`) | Mean (`us`) | SD (`us`) | 95% CI (`us`) |
| --- | --- | --- | ---: | ---: | ---: | --- |
| Wave 3 | `floor` | `Rust0_8c6` / `Rust0_branch` | 4,152 | 1,826.4 / 1,838.8 | 198.0 / 92.8 | [1,580.6, 2,072.2] / [1,723.5, 1,954.1] |
| Wave 3 | `generics_heavy` | `Rust0_8c6` / `Rust0_branch` | 7,944 | 1,651.6 / 1,900.6 | 160.9 / 60.2 | [1,451.8, 1,851.4] / [1,825.9, 1,975.3] |
| Wave 3 | `simd` | `Rust0_8c6` / `Rust0_branch` | 10,744 | 7,193.2 / 7,078.8 | 244.3 / 124.3 | [6,889.8, 7,496.6] / [6,924.5, 7,233.1] |
| Wave 5 | `floor` | `Rust0_8c6` / `Rust0_br` | 4,152 | 2,754.0 / 2,842.8 | 233.0 / 185.8 | [2,464.7, 3,043.3] / [2,612.1, 3,073.5] |
| Wave 5 | `generics_heavy` | `Rust0_8c6` / `Rust0_br` | 7,944 | 2,739.4 / 2,525.0 | 149.4 / 479.5 | [2,553.8, 2,925.0] / [1,929.6, 3,120.4] |
| Wave 5 | `simd` | `Rust0_8c6` | 10,744 | 10,459.0 | 1,012.2 | [9,202.1, 11,715.9] |

---

## 5. Reproduction Commands

```powershell
# Windows local mark4_bench tests & probe (from worker-92)
$env:OMEGA_LIBRARY_ROOT = "C:\Development\Omega\.agents\worktree\worker-92\source\library"
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests source\subsystems\compiler\mark4_bench\build.omg
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --build-dir "$env:TEMP\m4_probe" source\subsystems\compiler\mark4_bench\probe\build.omg
& "$env:TEMP\m4_probe\omega-program.exe"
```

```bash
# macOS paired compile & runtime (omega-mac, Wave 5 bcfceb508470)
~/omega-agent/bin/vm-heavy run wave5-mac-timing -- bash /Users/jarod/omega-agent/mark4-scripts/wave5_mac_timing.sh

# Linux paired compile & runtime (omega-linux, Wave 5 bcfceb508470)
~/omega-agent/bin/vm-heavy run wave5-linux-qual -- bash /home/jarod/omega-agent/mark4-scripts/wave5_linux_qual.sh
```
