# Public compiler report (2026-12-01, `macos_arm64`)

On base revision `5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c` (plus this PR's Stage 06 view-index diagnostic fix in `describe.rs`), the release-profile Omega compiler compiles, verifies, and runs the 10 positive runtime-window-length programs with native/Psi agreement on `macos_arm64`, rejects all 9 one-change negative twins with `: cannot prove index is within length`, and executes the 4 `omega-bench-workload` runtime-input workloads under `omega-bench`. All measurements below come from a single Apple M4 `macos_arm64` host; the other four hosted targets (`linux_x86_64`, `linux_arm64`, `windows_x86_64`, `windows_arm64`) were not executed here.

## What can a programmer do on this revision?

A programmer can slice a runtime byte view `@items[0..count]`, transport `window.length` through a local, field, parameter, call result, match join, constant, nested machine, forwarding machine, or target-selected body, and index `window[length - 1]` without an out-of-bounds runtime check.

- **Concrete program:** [`samples/cli/facts/core/length/local/main.omg`](https://github.com/CathedralOS/Omega/blob/5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c/samples/cli/facts/core/length/local/main.omg) slices `[4, 7, 8, 9]` to `count = 3`, copies `window.length` to `length`, and returns `window[length - 1]`. `main` transitions on `last_byte(@items[..], 3) == 8` to `done()` (exit 0) and crashes with `Trap` otherwise.
- **Expected answer:** exit 0 on both the native Mach-O executable and the Psi interpreter (`native/Psi agreement`).
- **Observed answer on `macos_arm64`:** `mbx xtask sample-gate --jobs 2 --filter samples/cli/facts/core/length` passed all 10 positive programs (`native wait status 0, Psi returned unit`) and rejected all 9 negative twins (19 of 19 completed). Separately, `omega-bench compare` compiled `samples/cli/facts/core/length/local/main.omg` with the release-profile `omega` binary into identical 33,056-byte Mach-O binaries across 6 pairs and verified exit 0 with empty stdout and stderr.

## What would have caught a mistake?

Changing one expression in `last_byte` from `window.length` to the backing view's `items.length` produces [`samples/cli/facts/core/length/invalid_local/main.omg`](https://github.com/CathedralOS/Omega/blob/5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c/samples/cli/facts/core/length/invalid_local/main.omg), where `length - 1` can equal `3` while `window.length` is `3`.

- **Expected answer:** compile-time refusal (exit 1) naming an index bounds failure (`"cannot prove index"` in [`samples/cli/facts/core/length/invalid_local/sample.json`](https://github.com/CathedralOS/Omega/blob/5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c/samples/cli/facts/core/length/invalid_local/sample.json), matching [`samples/cli/facts/core/length/README.md`](https://github.com/CathedralOS/Omega/blob/5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c/samples/cli/facts/core/length/README.md)).
- **Diagnostic fix:** Before this PR, Stage 06 `describe.rs` appended `: cannot prove index ...` only for fixed-array structural projections, so byte-view and element-view reads (`ByteSequenceRead`, `ByteSequenceWrite`, `ElementViewRead`, `ElementViewWrite`, and their structural-field variants) fell through to the generic `cannot prove operation safety` message. All 9 `samples/cli/facts/core/length/invalid_*` twins therefore failed `sample-gate`. Adding `IndexedExtent::View` in `describe.rs` makes those operations report `: cannot prove index is within length` without weakening any proof obligation.
- **Observed outcome:** `target/release/omega --check --target macos_arm64 samples/cli/facts/core/length/invalid_local/main.omg` exits 1 with:
  `error: cannot prove operation safety in machine 'last_byte' state 'entry' return value: cannot prove index is within length. (no proof found from the facts available here: the bounds do not decide the comparison)`.
- **Registered-test comparison control:** `target/release/omega build --compare-tests --target macos_arm64 --build-dir <dir> build.omg` in `source-rust/application/tests/fixtures/build/run/registered_process_exit` scheduled both Psi and native runners for `exits_with_23`, `exits_with_256`, and `exits_with_zero` and exited 1 as expected, reporting that explicit process exit inside a test cannot return normally to the runner.

## What is still open?

- **Untested targets:** Only `macos_arm64` ran here. Native execution on `linux_x86_64`, `linux_arm64`, `windows_x86_64`, and `windows_arm64` remains unmeasured in this report.
- **Frozen `omega-progress-set/5` failures:** Three of the six `omega-bench progress` workloads still exit 1 under `target/release/omega --check` on `macos_arm64`:
  - `one_line_check` (`tools/benchmark/workloads/one_line/main.omg`): `target macos_arm64 has no unique checked entry contract`.
  - `medium_sample_check` (`samples/cli/arithmetic/prime_counter/main.omg`): `the linux_arm64 Build row: the locked Product has no accepted runtime policy for linux_arm64`.
  - `heavy_proof_check` (`tools/benchmark/tests/fixtures/proofs/pass/runtime_inductive_gauss_sum_exit/main.omg`): domain-cast rejection (`this value's type carries no domain and the place it is assigned to declares Wrapping`).
- **Rust reference runtime workloads:** `omega-bench-workload` (`tools/benchmark/src/bin/omega-bench-workload.rs`) is a Rust reference executable implementing the `omega-timed-work/1` protocol, not Omega-generated machine code. Its timings calibrate the harness and host; they are not Omega codegen throughput claims.
- **Shared-host noise:** Other local agent builds ran on the same 16 GiB Mac during measurement, so wall-clock intervals reflect shared-host contention rather than an isolated benchmark lab.

## How fast was it?

**Host and build profile:** Apple M4 (10 CPUs, 16 GiB RAM), macOS 27.2.1 (Build 26B131, `arm64`). Release build (`mbx build --release -p omega -p omega-bench`) completed in 8m 54s outside all timed workloads. All compiler and runtime measurements below use the release-profile binaries.

### Release-profile compiler and Omega execution (`omega-bench`)

| Workload | Timed operation | Runs | Median | Exit | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `length/local` compile (`omega-bench compare`, A/A) | `omega` process wall time (compile + Mach-O publish) | 6 pairs (1 warmup) | 761.3 ms / 883.2 ms | 0 | 33,056 B identical Mach-O; peak RSS 275.7–282.2 MiB; user CPU 818.4–842.3 ms; native binary verified exit 0 outside compile timer; A/A 95% bootstrap interval `[-148.1, +210.8] ms` (inconclusive) |
| `addr_algebra_check` (`omega-bench progress`) | `omega --check` wall time (fresh `--build-dir`) | 5 measured + 3 AA | 1.03 s | 0 | `tools/benchmark/tests/fixtures/arithmetic/pass/addr_algebra/main.omg` |
| `compiled_square_sum` (`omega-bench progress`) | Native binary wall time (compiled once before timing) | 5 measured + 3 AA | 5.36 ms | 0 | `samples/cli/arithmetic/wrapping_square_sum/main.omg` (2,000,000 iterations) |
| `psi_run` (`omega-bench progress`) | `omega run --psi-work-budget 32000000` wall time | 5 measured + 3 AA | 17.44 s | 0 | Same `wrapping_square_sum` program interpreted on Psi (~3,250x slower than native on this host) |

### Runtime-input reference workloads (`omega-bench-workload`, release profile)

Measured via `omega-bench suite` (1 warmup, 12 AB/BA A/A pairs per workload, seed `17`, `reported_work_ns_per_unit` child-reported inner loop with verified `omega-timed-work/1` checksums; Rust reference producer, not Omega codegen):

| Workload | Work units | Verified checksum | Baseline / Candidate median | Peak RSS |
| --- | ---: | --- | ---: | ---: |
| `compute` | 1,000,000 | `8724022130139432207` | 1.919 / 1.955 ns/unit | 2.36 MiB (2,473,984 B) |
| `memory` | 1,000,000 | `2833458506033` | 2.374 / 2.238 ns/unit | 2.36 MiB (2,473,984 B) |
| `calls` | 1,000,000 | `251382716753` | 1.011 / 1.043 ns/unit | 2.36 MiB (2,473,984 B) |
| `allocations` | 100,000 | `14442337` | 27.066 / 26.672 ns/unit | 2.53 MiB (2,654,208 B) |

## Can another reader repeat it?

From a checkout at this PR's commit (based on `5f9f57bb8f7e6510ddd1ac9623a6bdf4945b3a7c`), run only repository commands with stdin closed:

```bash
# 1. Build release-profile compiler and benchmark harness (outside timed runs)
mbx build --release -p omega -p omega-bench < /dev/null

# 2. Verify all 19 core/length positive programs and negative twins (including invalid_local)
mbx xtask sample-gate --jobs 2 --filter samples/cli/facts/core/length < /dev/null

# 3. Verify release diagnostic directly on invalid_local
target/release/omega --check --target macos_arm64 samples/cli/facts/core/length/invalid_local/main.omg < /dev/null

# 4. Run registered-test native/Psi comparison
(cd source-rust/application/tests/fixtures/build/run/registered_process_exit && \
  omega build --compare-tests --target macos_arm64 --build-dir /tmp/compare-tests-exit build.omg < /dev/null)

# 5. Measure release-profile compiler and Omega native vs. Psi execution
target/release/omega-bench progress --omega target/release/omega \
  --results build/performance/public-report/progress --runs 5 --aa-runs 3 < /dev/null

# 6. Measure release compiler on length/local and runtime-input workloads via omega-bench
#    (using macOS release plans adapted from tools/benchmark/plans/{compiler-length,runtime-suite}.windows.json)
target/release/omega-bench compare build/performance/public-report/plans/compiler-length.macos.json \
  build/performance/public-report/compiler-length < /dev/null
target/release/omega-bench validate build/performance/public-report/compiler-length < /dev/null
target/release/omega-bench suite build/performance/public-report/plans/runtime-suite.macos.json \
  build/performance/public-report/runtime-suite < /dev/null
```

### Producer identities and raw evidence digests

Raw journals and JSON reports stay out of git under the worktree's ignored `build/performance/public-report/` directory:

- `target/release/omega` SHA-256: `b589677dd3962586aecb848490ef95000c278a851b4a83225351ed03cd9e46e9` (`omega 0.1.0-dev (unrecorded; aarch64-apple-darwin)`)
- `target/release/omega-bench` SHA-256: `cd94ea5a85bab2986f05c09dfdeca7692e1eb79bc549d26a653223c5f2f2d04a`
- `target/release/omega-bench-workload` SHA-256: `561bea575444937bdc3f3d27c97c3181f70bd6095db0be400cd45cc2db56c729`
- `progress/5f9f57bb8f7e__macos_arm64__2026-12-01T004837Z.json` SHA-256: `5ee8e4c2198966cd44b2ecb26d17229ff1b2edc6ea41053c020d4c0170ae2d01`
- `compiler-length/report.json` SHA-256: `5f52f089fb3eef41940f9bab0478d6754314c8e4694dabaa4d31f22da85656eb`
- `runtime-suite/suite.json` SHA-256: `32d3812a4420f9af9c3ca167736cd964b52f50499041eef5b135ffcecc1dee23`
- `runtime-suite/case-{00,01,02,03}/report.json` SHA-256: `1574d0ca...`, `010ddcca...`, `182b2c4f...`, `fd2d9bdf...`
