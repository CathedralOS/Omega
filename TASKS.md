# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Prove the result bounds in `ws_loop` in the hosted checker. The Linux x86_64 product-only Stage 2 replay for [PR #13073](https://github.com/CathedralOS/Omega/pull/13073) on base `d7e1af1cffd` loads 251 files across 20 packages, clears the `skip_ws_after` postcondition reported by [PR #13019](https://github.com/CathedralOS/Omega/pull/13019), and reaches `pass2=221, pass3=217, pass4=217`. It next refuses `ensures result >= idx && result <= src.length` in `ws_loop` in `source/subsystems/source/lexer.omg` (`err=14, stage=check, pos=97678`). Reproduce with the rebuilt Stage 1 binary using `check --timings --target linux_x86_64 source/subsystems/source/lexer.omg` (assertion instruction 92), or use `build --timings --target linux_x86_64 --build-dir <existing-stage2-dir> source/application/build.omg` in the product-only copy with application test imports and registrations omitted.
  - Build the canonical semantic module in Stage 03 publication. Carry the checked callable declarations, package-qualified identities, machine bodies, and publication records through to the existing wire encoders and make hosted `--emit-psi` write `PSIART` v4. The current emit path still serializes the private interpreter module.
  - Extend hosted inspection to the Linux entry services and structural declarations and machine bodies retained by `floor`. Rust at `99417bfce613` emits 31 machines, 46 structural types, and three services for `floor` on `linux_x86_64`. Verify reciprocal `psi inspect --artifact` on `floor`, then cover the additional specialized calls in `generics_heavy` and verify that workload as well.
  - Build and launch Stage 2 from Stage 1. Check both hosted generations against the Rust PublishedPsi oracle on all three static workloads and verify native/Psi execution agreement. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
