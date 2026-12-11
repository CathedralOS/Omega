# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Lower indexed reads from constant arrays in the hosted compiler. The Linux x86_64 product-only Stage 2 replay for [PR #12861](https://github.com/CathedralOS/Omega/pull/12861) on base `3801f4e15c6` loads 251 files across 20 packages and lowers, checks, and emits 191 machines. The checker now proves the final byte read in both `classify_keyword` → `kw10` guards. Stage 2 next refuses `BYTE_CLASS[b as u64]` in `scan_one` in `source/subsystems/source/lexer.omg` (`err=162, stage=lower, pos=94961`).
  - Build the canonical semantic module in Stage 03 publication. Carry the checked callable declarations, package-qualified identities, machine bodies, and publication records through to the existing wire encoders and make hosted `--emit-psi` write `PSIART` v4. The current emit path still serializes the private interpreter module.
  - Extend hosted inspection to the Linux entry services and structural declarations and machine bodies retained by `floor`. Rust at `99417bfce613` emits 31 machines, 46 structural types, and three services for `floor` on `linux_x86_64`. Verify reciprocal `psi inspect --artifact` on `floor`, then cover the additional specialized calls in `generics_heavy` and verify that workload as well.
  - Build and launch Stage 2 from Stage 1. Check both hosted generations against the Rust PublishedPsi oracle on all three static workloads and verify native/Psi execution agreement. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
