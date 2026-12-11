# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Fix hosted bounds checking for the long short-circuit guard in `classify_keyword` → `kw10` in `source/subsystems/source/lexer.omg`. With the nested-transition fix in [PR #12783](https://github.com/CathedralOS/Omega/pull/12783), Stage 1 accepts the reduced recursive scanner from PR #12758. The Stage 2 product-only replay on base `f0037673b32` loads 250 files across 20 packages, lowers 184 machines, and checks 183 before refusing the `src[start + 9]` read in the `terminates` keyword arm (`err=8, stage=check, pos=91375`). A standalone copy of `kw10` reproduces the refusal. In a disposable copy, moving the ten-byte extent proof to the helper call exposed a subsequent refusal on `BYTE_CLASS[b as u64]` in `scan_one` (`err=162, stage=lower` from constant array lowering).
  - Build the canonical semantic module in Stage 03 publication. Carry the checked callable declarations, package-qualified identities, machine bodies, and publication records through to the existing wire encoders and make hosted `--emit-psi` write `PSIART` v4. The current emit path still serializes the private interpreter module.
  - Extend hosted inspection to the Linux entry services and structural declarations and machine bodies retained by `floor`. Rust at `99417bfce613` emits 31 machines, 46 structural types, and three services for `floor` on `linux_x86_64`. Verify reciprocal `psi inspect --artifact` on `floor`, then cover the additional specialized calls in `generics_heavy` and verify that workload as well.
  - Build and launch Stage 2 from Stage 1. Check both hosted generations against the Rust PublishedPsi oracle on all three static workloads and verify native/Psi execution agreement. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
