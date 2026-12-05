# Benchmarks

<p align="center">
  <img alt="Omega Compiler and Runtime Benchmarks Dashboard" src="../assets/readme/bench-dashboard-dark.svg#gh-dark-mode-only" width="900"><img alt="Omega Compiler and Runtime Benchmarks Dashboard" src="../assets/readme/bench-dashboard-light.svg#gh-light-mode-only" width="900">
</p>

Canonical compiler and runtime benchmarks for Omega, organized by host and
compiler rung. Refresh a host's scorecard **in place** when new measurements
land — Git history preserves the timeline so old dated reports do not accumulate.

## Cost vs. Payoff

Omega evaluates performance along two axes using the pure-Omega benchmark runner
in [tools/bench/](../../tools/bench/README.md):

1. **Cost (`suite/v1`)** — time-to-compile, peak RSS, per-stage throughput, and
   superlinear scaling checks across frozen workloads (`floor`, `filesystem`,
   `compiler_snapshot`, `numerical`, `proof_heavy`, `generics_heavy`,
   `codegen_heavy`, `scale_files_{1x,4x,16x}`, `scale_joins_{1x,4x,16x}`).
2. **Payoff (`runtime/v1`)** — generated-code runtime speed across frozen
   native kernels (`omega_lexer`, `numerical`, `aggregate_memory`, `call_heavy`,
   `simd`), with exact native/Psi agreement verified before timing plus
   head-to-head **Omega-in-Omega Lexer vs. Rust `Psi 00` Lexer** parity.

**Optimization rule:** Always evaluate an optimization on **cost vs. payoff**. A
slower compile in `suite/v1` is acceptable when it produces a larger win in
`runtime/v1` — and for the self-hosted Stage-2 compiler, a codegen speedup can
pay back its own compile-time cost because Stage 2 runs its own emitted code.

## Compiler-chain matrix

Let `R` be the Rust compiler (`source-rust/`), `E` be the Epsilon bootstrap
compiler (`bootstrap/omega/compiler/`), and `O` be the Omega-written compiler
(`source/subsystems/compiler/`):

| Rung | Compiler binary | Built by | Cost (`suite/v1`) priority | Payoff (`runtime/v1`) priority | What it measures |
| --- | --- | --- | --- | --- | --- |
| **`R`** | Omega in Rust | `rustc` | **Baseline** | **Baseline** | Reference compiler speed and reference codegen quality |
| **`O(R)`** | Omega in `[Omega in Rust]` | `R` | **High** | Same emitter as `O` | Stage-1 speed; isolates `O`'s architecture from `O`'s own backend |
| **`O(E)`** | Omega in `[Omega in Epsilon]` | `E` | **High** | Same emitter as `O` | Bootstrap-stage speed (how fast Stage 1 builds Stage 2) |
| **`O(O(R))`** | Stage 2 via Rust | `O(R)` | Secondary | Secondary | Preview of Stage-2 self-hosted speed before `E` catches up |
| **`O(O(E))`** | Stage 2 via Epsilon | `O(E)` | **Primary shipping** | **Primary shipping** | Full zero-Rust self-hosted compile cost and runtime payoff |

Once `O` compiles itself deterministically, `O(O(R))` and `O(O(E))` produce
byte-identical Stage-2 binaries and collapse into one Stage-2 curve (with
`O(O(E))` supplying the zero-Rust provenance). Likewise, every `O(...)` binary
runs the same code generator, so `O(R)` and `O(O(E))` emit identical `runtime/v1`
executables.

## Latest scorecards by host

Each host owns one file, updated in place with the measured commit SHA, host
hardware, release binary SHA-256, and exact replay commands.

| Host target | Scorecard | Latest revision | Rungs recorded | Status |
| --- | --- | --- | --- | --- |
| `macos_arm64` | [macos_arm64.md](macos_arm64.md) | `3568fb396f8` | `R` (`suite/v1`, `runtime/v1`) | Recorded (11/13 build, 6/6 runtime, 62.5% Rust lexer parity) |
| `linux_x86_64` | `linux_x86_64.md` | — | — | Not yet recorded |
| `linux_arm64` | `linux_arm64.md` | — | — | Not yet recorded |
| `macos_x86_64` | `macos_x86_64.md` | — | — | Not yet recorded |
| `windows_x86_64` | `windows_x86_64.md` | — | — | Not yet recorded |
| `windows_arm64` | `windows_arm64.md` | — | — | Not yet recorded |

## Refreshing a host scorecard

1. Build a release compiler outside timed runs (`mbx build --release -p omega < /dev/null`).
2. Run both suites in [tools/bench/README.md](../../tools/bench/README.md):
   - **Cost:** `tools/bench/build.omg -- run --mode build --runs 3 --out /out/results.tsv`
   - **Payoff:** build the five `tools/bench/runtime/<kernel>/build.omg` native
     binaries (and optionally Rust `Psi 00`'s `lexing_lexer_timing`), then run
     `tools/bench/build.omg -- runtime --runs 3 --out /out/runtime.tsv`.
3. Update `wiki/benchmarks/<host>.md`, `wiki/benchmarks/data/<host>.json`, and
   the table above in place with the measured revision, hardware, binary
   SHA-256, and headline tables. Keep raw build artifacts and large logs in
   ignored `build/bench-out/`.
4. Regenerate the README dashboard SVGs with `mbx xtask bench-render` (use
   `mbx xtask bench-render --check` to verify the SVGs match the JSON data).
5. Use `tools/bench/build.omg -- diff` and `runtime-diff` on saved TSVs for
   stage-by-stage and kernel-by-kernel A/B comparisons. For paired A/B process
   journals and HTML stage flamecharts, see
   [tools/benchmark/README.md](../../tools/benchmark/README.md).
