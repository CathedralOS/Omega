# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **SELFHOST-LINUX.** Prove the result bounds in `skip_line_comment` in the hosted checker. The product-only Stage 2 replay targeting `linux_x86_64` on base `d7e1af1cffd` loads 251 files across 20 packages, clears `ws_loop`, `ident_simd_stops`, and `ident_end` reported by [PR #13073](https://github.com/CathedralOS/Omega/pull/13073), and reaches `pass2=221, pass3=220, pass4=220` (96096 code bytes). It next refuses `ensures result >= idx && result <= src.length` in `skip_line_comment` in `source/subsystems/source/lexer.omg` (`err=14, stage=check, pos=115935`). Reproduce with the rebuilt Stage 1 binary using `build --timings --target linux_x86_64 --build-dir <existing-stage2-dir> source/application/build.omg` in the product-only copy with application test imports and registrations omitted.
  - Extend the Stage 03 canonical semantic module (`08_checked-psi-to-published-psi/canonical_module.omg` and `psi_artifact_codec/canonical_publish.omg`, now emitting `PSIART` v4 marker 323 from hosted `--emit-psi` for checked scalar/unit/direct-call programs with reciprocal Rust/Stage 1 `psi inspect --artifact` agreement) to multi-block, structural, domain, and service-bearing modules so non-scalar programs no longer fall back to the private interpreter module.
  - Extend hosted inspection to the Linux entry services and structural declarations and machine bodies retained by `floor`. Rust at `99417bfce613` emits 31 machines, 46 structural types, and three services for `floor` on `linux_x86_64`. Verify reciprocal `psi inspect --artifact` on `floor`, then cover the additional specialized calls in `generics_heavy` and verify that workload as well.
  - Build and launch Stage 2 from Stage 1. Check both hosted generations against the Rust PublishedPsi oracle on all three static workloads and verify native/Psi execution agreement. Publish the resulting timings in the [Linux scorecard](wiki/benchmarks/linux_x86_64.md#linux-self-host).
