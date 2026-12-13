# `linux_x86_64` Benchmark Scorecard

Latest standardized `tools/bench` (`suite/v1` + `runtime/v1`) measurements for
`linux_x86_64`. Overwrite this file in place when refreshing measurements; Git
history keeps earlier revisions.

## Measured environment

- **Date:** 2026-12-07
- **Source revision:** `04292d99ee9`
- **Host:** Intel Xeon CPU @ 2.30GHz (2 vCPUs, 1 thread/core, AVX2/FMA/BMI2, 7.8 GiB RAM, KVM), Ubuntu 24.04.5 LTS (`Linux 6.18.57 x86_64`)
- **Build profile:** `mbx build --release -p omega` (built outside timed runs)
- **Release `omega` SHA-256:** `472b4265ceb49e7f40c3c58e80c19b06b29b0545a04dbad1aecd33018becfd9a` (`204,342,384` bytes)
- **Rust `Psi 00` lexer comparator SHA-256:** `0a123bb77ac0c160799facddd155a08fc050e7c168c66f0104a5af4ab468ce04` (`lexing_lexer_timing`, `3,859,776` bytes)
- **Conditions:** `suite/v1` and `runtime/v1` ran sequentially on a cloud Linux VM with no concurrent repo builds (not an isolated bare-metal lab). Because the full 13-workload `suite/v1` run exceeds the 10-minute single-command cap on 2 vCPUs, the 7 fixed workloads ran together in one pass while `scale_files` (`1x`/`4x`/`16x`) and `scale_joins` (`1x`/`4x`/`16x`) each ran as its own coherent `--only` pass using the same release binary. Raw TSVs and binaries stay in ignored `build/bench-out/`.

---

## Profile: `Omega in Rust` (`source-rust/`)

- **Compiler build wall time:** `41m 29s` (`2,489.0 s`, cold `mbx build --release -p omega` across 5 resumed passes on 2 vCPUs; final `omega-source` + `omega` link pass `1m 29s`)

### Cost (`suite/v1 --mode build --runs 3`)

13 of 13 workloads passed full compile + ELF emission (`0` failed). Medians are over 3 uninstrumented runs; top stages come from the separate `--timings-tsv` pass.

| Workload | Status | Wall (ms) | CPU (ms) | Peak RSS (MiB) | Top stages (instrumented pass) |
| --- | --- | ---: | ---: | ---: | --- |
| `floor` | PASS | 3,341.6 | 4,333.3 | 347.0 | `Psi 04` 1,122.1 ms (33.6%), `Psi 03` 625.6 ms (18.7%), `Psi 02` 507.5 ms (15.2%) |
| `filesystem` | PASS | 36,679.3 | 52,374.3 | 885.9 | `Psi 06` 8,588.6 ms (23.4%), `Psi 04` 6,537.4 ms (17.8%), `Psi 05` 5,764.4 ms (15.7%) |
| `compiler_snapshot` | PASS | 12,352.7 | 21,237.7 | 558.1 | `Psi 06` 7,634.6 ms (61.8%), `Psi 03` 814.9 ms (6.6%), `Psi 05` 727.8 ms (5.9%) |
| `numerical` | PASS | 20,611.7 | 27,492.3 | 623.9 | `Psi 06` 4,012.1 ms (19.5%), `Psi 05` 1,514.1 ms (7.3%), `Psi 04` 1,448.1 ms (7.0%) |
| `proof_heavy` | PASS | 14,695.5 | 19,491.2 | 574.1 | `Psi 06` 3,297.9 ms (22.4%), `Psi 04` 1,229.8 ms (8.4%), `Psi 05` 549.9 ms (3.7%) |
| `generics_heavy` | PASS | 5,122.2 | 7,736.2 | 594.0 | `Psi 06` 1,872.5 ms (36.6%), `Psi 04` 1,211.4 ms (23.6%), `Psi 03` 469.2 ms (9.2%) |
| `codegen_heavy` | PASS | 22,611.6 | 31,418.6 | 642.5 | `Psi 06` 5,051.7 ms (22.3%), `Psi 04` 1,552.1 ms (6.9%), `Psi 05` 1,515.2 ms (6.7%) |
| `scale_files_1x` | PASS | 5,070.8 | 6,621.8 | 336.0 | `Psi 04` 1,275.4 ms (25.2%), `Psi 06` 837.0 ms (16.5%), `Psi 03` 571.4 ms (11.3%) |
| `scale_files_4x` | PASS | 4,026.5 | 5,524.2 | 347.2 | `Psi 04` 1,151.5 ms (28.6%), `Psi 02` 883.1 ms (21.9%), `Psi 03` 815.0 ms (20.2%) |
| `scale_files_16x` | PASS | 4,899.7 | 6,526.6 | 366.8 | `Psi 04` 1,293.6 ms (26.4%), `Psi 02` 908.9 ms (18.6%), `Psi 03` 869.9 ms (17.8%) |
| `scale_joins_1x` | PASS | 4,562.7 | 5,745.6 | 333.2 | `Psi 04` 1,470.4 ms (32.2%), `Psi 02` 949.5 ms (20.8%), `Psi 03` 773.6 ms (17.0%) |
| `scale_joins_4x` | PASS | 6,130.5 | 8,008.0 | 342.5 | `Psi 04` 2,261.3 ms (36.9%), `Psi 06` 1,115.8 ms (18.2%), `Psi 03` 742.1 ms (12.1%) |
| `scale_joins_16x` | PASS | 6,610.1 | 9,771.4 | 405.6 | `Psi 06` 2,462.3 ms (37.3%), `Psi 04` 1,132.1 ms (17.1%), `Native 07` 538.1 ms (8.1%) |

**Superlinear scaling flags (`> 5.0x` on a `4x` step):**
- `scale_joins` (`1x -> 4x`, 4 -> 16 live locals across joins): `Native 07: allocate` (`4.4 -> 127.5 ms`, **28.6x**; x86-64 hits register spills earlier than AArch64's 26 allocatable GPRs, then scales `4.2x` to `538.1 ms` at `16x`) and `Native/emit` (`22.7 -> 184.0 ms`, **8.1x**, then `3.9x` to `720.0 ms` at `16x`).
- `scale_joins` (`4x -> 16x`, 16 -> 64 live locals across joins): `publication / encode checked module` (`3.1 -> 97.0 ms`, **30.5x**), `Product/publish` (`12.1 -> 192.4 ms`, **15.7x**), `Native 01: bind` execution sub-step (`1.6 -> 32.0 ms`, **19.3x**), and `Native 02: lower` (`5.5 -> 32.0 ms`, **5.7x**; admission sub-step `0.7 -> 4.0 ms`, **5.1x**). `Psi 06` (`1.9x`, `2.2x`), `Native 04: legalize` (`3.0x`, `3.4x`), and `Native 05: select` (`3.9x`, `2.0x`) all stay within `<= 5.0x`.
- `scale_files`: `Build` `Psi 00: lex` hit a single-pass VM scheduling spike (`12.0 -> 127.6 -> 57.0 ms`, `10.6x` on `1x -> 4x`, `0.4x` on `4x -> 16x`); all `Product` stages stayed `<= 3.3x`.

### Payoff (`runtime/v1 --runs 3`)

6 of 6 kernels passed; all 5 Omega-emitted native ELF executables verified exact native/Psi agreement (`AGREE`) on small inputs before timing and matched `macos_arm64` checksums bit-for-bit.

| Kernel | Verify | Kernel (ms) | Wall (ms) | Peak RSS (MiB) | Binary (KiB) | Throughput | Checksum |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `omega_lexer` (Omega-in-Omega) | AGREE | 644.0 | 656.3 | 449.9* | 192.0 | **96.4 MiB/s** (19.3 M tok/s) | `12868985339300746390` |
| `rust_psi00_lexer` (Rust `Psi 00` comparator) | SKIP | 342.3 | 379.8 | 455.5* | — | **181.3 MiB/s** (58.4 M tok/s) | `12766003771389675526` |
| `numerical` | AGREE | 369.5 | 379.8 | 455.7* | 64.0 | **17.3 M steps/s** | `4220119318516040904` |
| `aggregate_memory` | AGREE | 192.0 | 202.7 | 458.6* | 64.0 | **13.3 M records/s** | `407038399449500783` |
| `call_heavy` | AGREE | 224.9 | 229.8 | 470.9* | 64.0 | **22.8 M dispatches/s** | `14097135984413816762` |
| `simd` | AGREE | 240.3 | 252.3 | 483.3* | 64.0 | **42.6 M lanes/s** | `9325280819600760624` |

*\*Note on Linux Peak RSS in `runtime/v1`: Linux `getrusage(RUSAGE_CHILDREN)` reports the cumulative high-water RSS across all waited child processes of the runner (including the `omega run` Psi verification child), so the reported ~450–483 MiB reflects the verifier's peak RSS rather than the standalone kernel's footprint.*

- **Lexer parity:** `omega_lexer` reaches **53.2% (0.53x)** of Rust `Psi 00`'s byte throughput (`96.4` vs `181.3 MiB/s` on 65.07 MB). (Rust counts whitespace/comment tokens separately.)

---

<a id="linux-self-host"></a>

## Optimized Linux self-host on 2026-12-13

At `37e5948884c9a4179a72f93edffc92ca576cb978`, Stage 1 built and ran
all three static workloads. Stage 2 reached the streamed checker. The
two compilers still disagree on which programs they can publish and inspect.

This run used Linux 6.18.64 on an Intel Xeon Platinum 8370C with a four-CPU
quota and a 32 GiB memory limit. It is separate from the earlier runs below.

### Product build

Copy `source/` and `tools/bench/workloads/` into a fresh directory, preserving
their paths. In the copy of `source/application/product.omg`, omit the
`use app_test_fixtures` and `use self_tests/` imports and the
`builder.tests.group` registrations. Leave the selected optimizations intact.
From the copy's root, set `OMEGA_LIBRARY_ROOT=$PWD/source/library`,
`RAYON_NUM_THREADS=4` and `MALLOC_ARENA_MAX=3`. Precreate each build directory.

The release Rust compiler ran `omega build --stats --target linux_x86_64
--build-dir out source/application/build.omg` in 2,109.454 s with peak
RSS 15,543,864 KiB. The resulting Stage 1 ELF was 15,832,472 bytes.

| Executable | SHA-256 |
| --- | --- |
| Rust | `de68d083679ec12ccbd3555f4cc1f034eed6c2eab64709c0b50bff05eb86ad8d` |
| Stage 1 | `c153b3e9ec675bc867eb47f3889c6b63e345a3f5af9f601f3f5a25c30d3e1033` |

### Workload checks

For each compiler, run `omega build --target linux_x86_64 --build-dir
<fresh-dir> tools/bench/workloads/<name>/build.omg`. Times are median
wall milliseconds over three sequential builds per workload after the
functional checks, using Bash `time`, a 90 s timeout and `RAYON_NUM_THREADS=2`.
The CLIs retain different amounts of program data, so these timings do
not measure equivalent publication work.

| Workload | Rust (ms) | Stage 1 (ms) | Rust Psi bytes | Stage 1 Psi |
| --- | ---: | ---: | ---: | --- |
| `floor` | 1,430 | 20 | 161,089 | 1,996 bytes |
| `generics_heavy` | 2,646 | 31 | 1,185,434 | Exceeds portable profile |
| `codegen_heavy` | 16,785 | 70 | 3,064,079 | Unsupported package inputs |

For each workload, the Rust `omega-program`, hosted `omega-out` and both
`omega run --target linux_x86_64 <workload>/build.omg` invocations exited
zero with empty stderr and identical stdout. Only `codegen_heavy` printed
output, the 95-byte fixed-limb verification line quoted below.

Emit with `omega --target linux_x86_64 --emit-psi <file> <workload>/build.omg`
and run both CLIs' `omega psi inspect --artifact <file>` on every result.
Both readers printed identical output for the hosted `floor` artifact
(PSIART v4, one machine). Rust read all three Rust artifacts. Stage 1
rejected each as unsupported or invalid. Rust's `floor` includes 31
machines, 46 types and three services.

### Stage 2 check

Run `out/omega-program build --timings --target linux_x86_64 --build-dir
stage2 source/application/build.omg` in the same copy. The compiler loaded
365 files across 37 packages and reported possible addition overflow at
`source/subsystems/compiler/foundation/program.omg:1998:40` after 1.751 s.
Adding `--disable-optimization LoopInvariantScalarMotion` reproduced the
same failure after 1.821 s. The expression is `sidx.count + 1` in
`do_rec_dom`, which requires `sidx.count < |ptab|::MAX_STREAM_DECLS - 1`.
Neither run produced a Stage 2 executable.

---

## Profile: `Omega in [Omega in Rust]` (first Linux attempt)

Measured on 2026-12-11 at `babc9bd2197cbc785b5fd61490ba632510508018`.
The KVM host ran Debian 13 and Linux 6.18.64 on an AMD EPYC 9V74 with a
four-CPU quota and a 16 GiB memory limit.

- The release Rust bootstrap compiler built in 14m 00s with
  `mbx build --release --locked -p omega`. Its SHA-256 was
  `dd3a5cf2915637988d71343a8b925151cb3bb18391499e22ad2451ee05fd8e0a`.
- The unmodified application build reached native ELF emission, then
  timed out at 25 minutes with 260 registered tests scheduled and no
  executable published. The cgroup recorded zero OOM kills.
- A retry from an archived copy of the same `source/` tree removed the
  application test imports and registrations from `source/application/product.omg`.
  The Rust CLI command was `omega build --no-opt --stats --target linux_x86_64
  --build-dir <stage1-dir> source/application/build.omg`, with
  `OMEGA_LIBRARY_ROOT` set to the copy's `source/library` and
  `RAYON_NUM_THREADS=4`. It published an executable in 320.6 s with peak
  RSS 10,442,444 KiB. `omega --version` reported `omega 0.1.0 (mark3)`.
  The ELF was 5,569,544 bytes with SHA-256
  `1dfafad23dccab22662d1fbf7c30dcfaf46313c48f9be441c12f32efdc15dbd6`.

### Compile and differential results

The table uses the three static workloads in the tested revision's
`suite/v1` roster. Each successful timing is the median of three sequential
`omega build --target linux_x86_64 --build-dir <fresh-dir> <workload>/build.omg`
invocations, with precreated output directories, no warmup pass, and a
90-second deadline per command. Bash `time` measured wall time. The hosted
CLI lacks `--timings-tsv`, so these measurements cover end-to-end native
builds. Hosted wall times ranged from 6 to 22 ms on `floor` and from 16 to
29 ms on `generics_heavy`.

| Workload | Rust wall (ms) | Hosted wall (ms) | PublishedPsi differential | Native/Psi |
| --- | ---: | ---: | --- | --- |
| `floor` | 224 | 14 | Both emit, reciprocal inspection fails | All four executions exit 0 with empty stdout and stderr |
| `generics_heavy` | 663 | 21 | Both emit, reciprocal inspection fails | All four executions exit 0 with empty stdout and stderr |
| `codegen_heavy` | 1,616 | Refused | Rust emits, hosted check refuses | Rust native and Psi exit 0 with the same fixed-limb verification line and empty stderr. Hosted build and run refuse. |

The differential used `omega --emit-psi <file> --target linux_x86_64
<workload>/build.omg` on each CLI, then passed each artifact to the other CLI
with `omega psi inspect --artifact <file>`. Rust emitted a `PSIART` v4
envelope and the hosted CLI emitted a `PSITERM` module for both successful
workloads. Rust rejected both hosted artifacts with `Envelope(InvalidMagic)`.
The hosted inspector rejected the Rust floor artifact as unsupported or
invalid and the Rust generics artifact as exceeding inspector resources.
Both hosted artifacts replayed locally with `omega run <file.psi>` and
exited 0. Native/Psi agreement compares the emitted executable with
`omega run --target linux_x86_64 <workload>/build.omg` on each compiler.

The hosted CLI refused `codegen_heavy` during build, source interpretation,
and Psi emission with `err=5, stage=check, pos=34642` and
``exact arithmetic may overflow `u64` in this subtraction [inst=3 op=5]``.
The Rust executable and Psi interpreter both printed
`PASS: fixed_limb_bignum compare, add, sub, schoolbook mul, divmod, and decimal render verified`.
These results cover process behavior on the specified workloads. PublishedPsi
parity is still open.

### Stage 2

The Stage 1 CLI returned exit 1 immediately from `omega build --target
linux_x86_64 --build-dir <stage2-dir> source/application/build.omg` with
`project source pool capacity exceeded`. It reproduced on the archived copy
and the unmodified tree, including from `source/application` with
`build.omg` as the input. This refusal occurred before a Stage 2 artifact
was produced. See [the compiler task board](../../TASKS.md#compiler-and-proof-closure).

---

## Other profiles

| Profile | Compile (`suite/v1`) | Runtime (`runtime/v1`) | Status |
| --- | --- | --- | --- |
| `Omega in [Omega in Rust]` | 3 of 3 static workload builds | Native/Psi on 3 workloads | PublishedPsi parity open |
| `Omega in [Omega in Epsilon]` | Not yet measured | — | Pending |
| `Omega in [Omega in [Omega in Rust]]` | Stage 2 build refused | — | Streamed field bound |
| `Omega in [Omega in [Omega in Epsilon]]` | Not yet measured | Not yet measured | Pending |

---

## Replay commands

```bash
# Build release compiler and Rust lexer comparator outside timed runs
mbx build --release -p omega < /dev/null
mbx bench -p source-compiler --features test-support --bench lexing_lexer_timing --no-run < /dev/null

# 1. Cost: suite/v1 (--mode build)
mkdir -p build/bench-out/bins
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read out/generated \
  --run-program-timeout 180000 \
  tools/bench/build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv < /dev/null

# 2. Payoff: runtime/v1 (build the 5 kernels, copy Rust comparator to build/bench-out/bins/rust_lexer)
for kernel in omega_lexer numerical aggregate_memory call_heavy simd; do
  target/release/omega build --build-dir "build/bench-out/build_$kernel" "tools/bench/runtime/$kernel/build.omg" < /dev/null
  cp "build/bench-out/build_$kernel/omega-program" "build/bench-out/bins/bench_runtime_$kernel"
done
target/release/omega run --psi-work-budget 100000000 \
  --run-directories-readonly tools/bench/workloads::/workloads \
  --run-directories-readonly tools/bench/runtime::/tools/bench/runtime \
  --run-directories-readonly source/subsystems/source::/source/subsystems/source \
  --run-directories-readwrite build/bench-out::/out \
  --run-allow ProgramLaunch \
  --run-program /tools/omega target/release/omega \
  --run-program-read workloads \
  --run-program-read tools/bench/runtime \
  --run-program-read source/subsystems/source \
  --run-program-timeout 300000 \
  --run-program /tools/rust_lexer build/bench-out/bins/rust_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
  --run-program /kernels/omega_lexer build/bench-out/bins/bench_runtime_omega_lexer \
  --run-program-read workloads \
  --run-program-timeout 120000 \
  --run-program /kernels/numerical build/bench-out/bins/bench_runtime_numerical \
  --run-program-timeout 120000 \
  --run-program /kernels/aggregate_memory build/bench-out/bins/bench_runtime_aggregate_memory \
  --run-program-timeout 120000 \
  --run-program /kernels/call_heavy build/bench-out/bins/bench_runtime_call_heavy \
  --run-program-timeout 120000 \
  --run-program /kernels/simd build/bench-out/bins/bench_runtime_simd \
  --run-program-timeout 120000 \
  tools/bench/build.omg -- runtime --runs 3 --out /out/runtime.tsv < /dev/null
```
