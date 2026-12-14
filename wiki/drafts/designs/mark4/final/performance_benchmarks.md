# Mark IV Final Performance & Memory Benchmarks (`cfa113d07ad`)

**Evaluated revisions and binaries:**
- **Linux Rust Stage-0 (`Rust0_8c6`):** clean `origin/main` `8c6bed13ff40c8cac6f1c5bdd02d025bb7f24703`, built via `cargo build --release -p omega` (`165,800,904 B`, SHA-256 `617beebbea61a73dea0060027ea3064661350592af70ac04d743fc8d295c4583`).
- **Linux Branch Rust Stage-0 (`Rust0_branch`):** clean `work/docs-mark4-rfc` `cfa113d07adda82da2d78a2cb076dab8b032fd1e` (`source-rust/` identical to Baseline A `9d46a15a536` verified by empty `git diff --stat 9d46a15a536..cfa113d07ad -- source-rust/`), built via `cargo build --release -p omega` (`165,590,664 B`, SHA-256 `c273f31b67f5a047224be3080b08009ea977ad1eccaca3dd6a669da1e0002507`, wall `3:23.94`, Peak RSS `3,460,608 KiB`).
- **Windows Rust Control (`Rust0_w82`):** `worker-82` `e44e1d16b6fa967f5c28ddcc9d2d2719c0409289` (`origin/main` `8c6bed13ff4` + `e44e1d16b6f backend: keep streamed specializations distinct at calls and definitions`), `OMEGA_LIBRARY_ROOT=C:\Development\Omega\.agents\worktree\worker-92\source\library`.
- **Windows Experimental Stage-1 B (`Stage1_B_win`):** native `windows_x86_64` binary `omega 0.1.0 (mark4)` compiled from `cfa113d07ad` `source/application/build.omg` by `Rust0_w82` (`7,653,376 B`, build wall `543.638 s`).
- **Timing discipline:** `PipelineStats` reporting OFF (`--stats` omitted) on every timed trial; `N = 5` measured pairs after 1 warmup pair per workload in counterbalanced `AB / BA / BA / AB / BA` order; 95% confidence intervals use `t_{0.975, df=4} = 2.776445`.

---

## 1. Controlled Memory Accounting (`source/subsystems/compiler/mark4_bench/`)

Measured by `source/subsystems/compiler/mark4_bench/probe/build.omg` (`omega-program.exe`, `2,436,608 B`, `PROBE_BUILD_EXIT=0`, `PROBE_RUN_EXIT=0`) and verified by 4/4 tests in `source/subsystems/compiler/mark4_bench/mark4_bench_test.omg` on both Psi interpreter and native `windows_x86_64` (`TESTS_EXIT=0`, `FMT_CHECK=0`, `xtask.exe check-boundary` violations in `mark4_bench/`: `0`).

### 1.1 Exact Static/Stack/Scratch/Retained Capacities (`resolve_layouts` Oracle Verified: `resolve_layouts_match=1`)

| Representation / Buffer | Storage Class | Allocated Capacity (`B`) | Base A (`9d46a15a536`) (`B`) | Exp B (`cfa113d07ad`) (`B`) | Delta (`B` / `%`) |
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
| `StreamDeclSummary` | Per-decl streaming record | — | 56 | 104 | +48 (+85.71%) |
| `StreamDeclIndex` | Streaming index (`65,536` decl cap) | — | 5,980,216 | 9,519,176 | +3,538,960 (+59.18%) |

### 1.2 Live Bytes vs. Allocated Capacity, `ExtentLedger`, and In-Process Stage Kernel Timings (`TimeHost`)

Measured inside `mark4_bench/probe` on `windows_x86_64` (`PROBE_RUN_EXIT=0`, single probe execution; standalone `N=5` executable runs below):

- `LIVE TerminalMachine_floor`: `cap=161,544 B`, `live=144 B`, `util_bps=8` (`0.08%`).
- `LIVE OutputBuffer_floor`: `cap=236,432 B`, `live=7 B`, `util_bps=0` (`<0.01%`).
- `LIVE StreamDeclIndex_30decls` (3-package eviction batch, deduplicating to `aux=6` unique entries): `cap=9,519,176 B`, `live=891 B`, `util_bps=0` (`<0.01%`).
- `LEDGER` (`ExtentLedger` conservation): `granted=81,920 B`, `peak_active=65,536 B`, `released=81,920 B` (0 leaked bytes).
- `TIME check_machine_floor` (`50` iters): `total_ns=166,500`, `per_iter_ns=3,330`, `aux=50` (earlier build run: `total_ns=84,800`, `per_iter_ns=1,696`).
- `TIME emit_pipeline_opt_floor` (`50` iters): `total_ns=980,100`, `per_iter_ns=19,602`, `aux=350` (earlier build run: `total_ns=513,900`, `per_iter_ns=10,278`).
- `TIME reset_program` (`50` iters): `total_ns=5,500`, `per_iter_ns=110` (earlier: `2,100` / `42`).
- `TIME stream_decl_record_3x10` (`1` iter): `total_ns=125,100`, `aux=6` (earlier: `26,400`).

---

## 2. Linux Controlled Paired Randomized Compile Trials (`omega-linux`, `N = 5`)

Host: `omega-linux` (`Linux 6.8.0-151-generic x86_64`, `16` CPUs, `11 GiB` RAM + `4.0 GiB` swap). Paired `Rust0_8c6` (`8c6bed13ff4`) vs `Rust0_branch` (`cfa113d07ad`), `N = 5` measured pairs after 1 warmup pair.

### 2.1 Raw Measurements (`job3_artifacts/paired_compile.tsv`)

| Workload | Pair | Order | `Rust0_8c6` Wall (`ms`) | `Rust0_branch` Wall (`ms`) | `Rust0_8c6` RSS (`KiB`) | `Rust0_branch` RSS (`KiB`) | Binary (`B`) |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| `floor` | 0 (W) | WARMUP | 229 | 230 | 551,092 | 546,780 | 4,152 |
| `floor` | 1 | AB | 218 | 226 | 544,644 | 544,128 | 4,152 |
| `floor` | 2 | BA | 224 | 228 | 559,864 | 576,452 | 4,152 |
| `floor` | 3 | BA | 216 | 230 | 545,116 | 541,752 | 4,152 |
| `floor` | 4 | AB | 212 | 222 | 524,668 | 571,312 | 4,152 |
| `floor` | 5 | BA | 220 | 229 | 534,820 | 571,784 | 4,152 |
| `generics_heavy` | 0 (W) | WARMUP | 462 | 449 | 645,608 | 683,476 | 7,944 |
| `generics_heavy` | 1 | AB | 457 | 479 | 647,624 | 667,816 | 7,944 |
| `generics_heavy` | 2 | BA | 455 | 436 | 660,144 | 665,704 | 7,944 |
| `generics_heavy` | 3 | BA | 457 | 470 | 672,568 | 646,728 | 7,944 |
| `generics_heavy` | 4 | AB | 436 | 456 | 680,752 | 678,824 | 7,944 |
| `generics_heavy` | 5 | BA | 468 | 457 | 669,596 | 658,532 | 7,944 |
| `math_kernel` | 0 (W) | WARMUP | 64,903 | 63,335 | 2,506,132 | 2,510,348 | 0 (lib) |
| `math_kernel` | 1 | AB | 63,749 | 62,985 | 2,547,140 | 2,556,400 | 0 (lib) |
| `math_kernel` | 2 | BA | 63,980 | 62,809 | 2,528,732 | 2,514,156 | 0 (lib) |
| `math_kernel` | 3 | BA | 63,997 | 63,829 | 2,542,264 | 2,577,288 | 0 (lib) |
| `math_kernel` | 4 | AB | 62,939 | 63,227 | 2,511,460 | 2,496,316 | 0 (lib) |
| `math_kernel` | 5 | BA | 64,358 | 64,135 | 2,558,732 | 2,524,976 | 0 (lib) |

### 2.2 Paired Summary (`mean ± 95% CI`, `N = 5`)

| Workload | Metric | `Rust0_8c6` Mean (SD) | `Rust0_branch` Mean (SD) | Paired Diff (`Branch - 8c6`) | 95% CI of Diff |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | Wall (`ms`) | 218.000 (4.472) | 227.000 (3.162) | +9.000 (3.606) | [+4.523, +13.477] |
| `floor` | Peak RSS (`KiB`) | 541,822.4 (13,111.2) | 561,085.6 (16,707.1) | +19,263.2 (22,211.4) | [-8,315.9, +46,842.3] |
| `generics_heavy` | Wall (`ms`) | 454.600 (11.589) | 459.600 (16.288) | +5.000 (18.775) | [-18.312, +28.312] |
| `generics_heavy` | Peak RSS (`KiB`) | 666,136.8 (12,704.0) | 663,520.8 (11,877.4) | -2,616.0 (17,307.9) | [-24,106.5, +18,874.5] |
| `math_kernel` | Wall (`ms`) | 63,804.6 (530.7) | 63,397.0 (564.7) | -407.6 (566.8) | [-1,111.4, +296.2] |
| `math_kernel` | Peak RSS (`KiB`) | 2,537,665.6 (18,174.5) | 2,533,827.2 (32,675.5) | -3,838.4 (26,552.0) | [-36,807.0, +29,130.2] |

Single-shot Linux builds of `tools/bench/runtime/simd/build.omg` (note: `tools/bench/runtime/prism_dsp/` does not exist in `worker-92`; `simd` is the SIMD runtime benchmark):
- `Rust0_8c6`: `rc=0`, wall `0:02.80`, Peak RSS `1,152,356 KiB`, emitted ELF64 `10,744 B`.
- `Rust0_branch`: `rc=0`, wall `0:02.48`, Peak RSS `1,145,380 KiB`, emitted ELF64 `10,744 B`.

Single-shot Linux `math-kernel/build.omg --tests` (87 files, 21/21 test groups on Psi + native):
- `Rust0_8c6`: `rc=0`, wall `3:50.08`, Peak RSS `3,384,344 KiB`.
- `Rust0_branch`: `rc=0`, wall `4:04.97`, Peak RSS `3,430,196 KiB`.

Linux `source/application/build.omg` Stage-1 build attempts (all crashed before publishing an ELF64 binary; see `self_hosting_qualification.md` for first divergent stages):
- `Rust0_8c6` on `8c6bed13ff4`: `rc=101`, wall `3:54.02`, Peak RSS `9,561,400 KiB` (`guided.rs:2316:51` panic).
- `Rust0_8c6` on `9d46a15a536`: `rc=101`, wall `3:46.38`, Peak RSS `9,995,828 KiB`.
- `Rust0_8c6` on `cfa113d07ad`: `rc=101`, wall `3:54.36`, Peak RSS `9,713,088 KiB`.
- `Rust0_branch` on `9d46a15a536`: `rc=101`, wall `4:14.49`, Peak RSS `9,795,744 KiB` (`guided.rs:1989:51` panic).
- `Rust0_branch` on `cfa113d07ad`: `rc=101`, wall `3:59.66`, Peak RSS `9,872,324 KiB`.

---

## 3. Windows Controlled Paired Compile Trials (`Rust0_w82` vs `Stage1_B_win`, `N = 5`)

| Workload | Pair / Mode | `Rust0_w82` Wall (`ms`) | `Stage1_B_win` Wall (`ms`) | `Rust0_w82` Bytes | `Stage1_B_win` Bytes | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `floor` | 0 (WARMUP) | 247.865 | 20.800 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | 1 (AB) | 233.984 | 20.722 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | 2 (BA) | 244.553 | 16.279 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | 3 (BA) | 263.799 | 26.098 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | 4 (AB) | 271.823 | 20.584 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | 5 (BA) | 254.635 | 16.832 | 1,024 | 66,560 | Both `rc=0` |
| `floor` | **Mean (95% CI)** | **253.759 [235.096, 272.422]** | **20.103 [15.219, 24.987]** | **1,024** | **66,560** | **Paired diff: -233.656 ms [-251.079, -216.233] (`12.62×` faster)** |
| `generics_heavy` | 1..5 (`rc=0` vs fail-fast `rc=1`) | 646.260, 718.327, 748.647, 667.265, 587.383 | 21.688, 18.778, 20.002, 22.756, 19.189 | 5,120 | 0 (`err=6`) | `Rust0_w82` mean **673.576 [595.407, 751.746]** ms; `Stage1_B_win` fails `stage=lex` in **20.483 [18.384, 22.582]** ms |
| `math_kernel` | 1..5 (`Rust0_w82` only) | 91,430.168, 83,813.131, 98,623.887, 99,769.719, 83,411.466 | fail (`rc=1`, `0.049 s` `--tests`) | 0 (lib) | 0 | `Rust0_w82` mean **91,409.674 [81,719.634, 101,099.715]** ms; `Stage1_B_win` hits `ProjectPool` cap |

**Windows Peak Working Set (`Start-Process` `PeakWorkingSet64`, single run):**
- `floor`: `Rust0_w82` = `223,592,448 B` (`213.2 MiB`), `Stage1_B_win` = `22,077,440 B` (`21.1 MiB`, `10.13×` lower).
- `generics_heavy`: `Rust0_w82` = `335,712,256 B` (`320.2 MiB`).
- `math_kernel`: `Rust0_w82` = `2,488,238,080 B` (`2,373.0 MiB`).

---

## 4. Emitted Native Executable Runtime Speed (`N = 5`, `rc = 0` for all runs)

### 4.1 Linux ELF64 (`omega-linux`, microseconds)

| Workload | Compiler | Size (`B`) | Raw 5 Runs (`us`) | Mean (`us`) | SD (`us`) | 95% CI (`us`) |
| --- | --- | ---: | --- | ---: | ---: | --- |
| `floor` | `Rust0_8c6` | 4,152 | 2025, 1919, 1943, 1545, 1700 | 1,826.4 | 198.0 | [1,580.6, 2,072.2] |
| `floor` | `Rust0_branch` | 4,152 | 1885, 1965, 1831, 1794, 1719 | 1,838.8 | 92.8 | [1,723.5, 1,954.1] |
| `generics_heavy` | `Rust0_8c6` | 7,944 | 1939, 1587, 1572, 1590, 1570 | 1,651.6 | 160.9 | [1,451.8, 1,851.4] |
| `generics_heavy` | `Rust0_branch` | 7,944 | 1931, 1981, 1894, 1820, 1877 | 1,900.6 | 60.2 | [1,825.9, 1,975.3] |
| `simd` | `Rust0_8c6` | 10,744 | 7400, 7343, 7208, 7236, 6779 | 7,193.2 | 244.3 | [6,889.8, 7,496.6] |
| `simd` | `Rust0_branch` | 10,744 | 7104, 7125, 7031, 6899, 7235 | 7,078.8 | 124.3 | [6,924.5, 7,233.1] |

### 4.2 Windows PE64 (`windows_x86_64`, milliseconds)

| Workload | Compiler | Size (`B`) | Raw 5 Runs (`ms`) | Mean (`ms`) | SD (`ms`) | 95% CI (`ms`) |
| --- | --- | ---: | --- | ---: | ---: | --- |
| `floor` | `Rust0_w82` | 1,024 | 7.193, 5.485, 4.370, 4.727, 4.343 | 5.224 | 1.193 | [3.742, 6.705] |
| `floor` | `Stage1_B_win` | 66,560 | 6.104, 5.233, 5.631, 4.971, 4.529 | 5.294 | 0.605 | [4.543, 6.045] |
| `generics_heavy` | `Rust0_w82` | 5,120 | 3.888, 3.795, 5.077, 5.652, 5.312 | 4.745 | 0.850 | [3.689, 5.800] |
| `simd` | `Rust0_w82` | 9,216 | 15.116, 13.607, 13.882, 14.122, 13.581 | 14.062 | 0.630 | [13.280, 14.843] |
| `mark4_bench_probe` | `Rust0_w82` | 2,436,608 | 16.755, 16.486, 15.814, 14.243, 17.674 | 16.194 | 1.279 | [14.607, 17.782] |

---

## 5. Reproduction Commands

```powershell
# Windows mark4_bench tests & probe (from worker-92)
$env:OMEGA_LIBRARY_ROOT = "C:\Development\Omega\.agents\worktree\worker-92\source\library"
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --tests source\subsystems\compiler\mark4_bench\build.omg
C:\Development\Omega\.agents\worktree\worker-82\target\release\omega.exe build --build-dir "$env:TEMP\m4_probe" source\subsystems\compiler\mark4_bench\probe\build.omg
& "$env:TEMP\m4_probe\omega-program.exe"
```

```bash
# Linux paired compile & runtime (omega-linux)
mbx xtask vm start omega-linux mark4-stage1-probe-and-bench -- bash /home/jarod/omega-agent/mark4-scripts/job3.sh
```
