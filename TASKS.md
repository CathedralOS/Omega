# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

*(Legacy Mark3 monolith compiler retired to `__recycling/mark3/`; active Omega compiler work now wires canonical 1:1 `source-rust/` stages end-to-end under `source/subsystems/compiler/`.)*

## Priority (human-set only)

## Compiler and proof closure

- **Sized Booleans — source checking.** Implement [Boolean carriers](wiki/spec/language/numeric_values.md#width-indexed-booleans) in both compilers. Check `bool1`, `bool8`, `bool<Width>`, width identity, generic positivity and contextual truth results. Accept guards without a width. Reject zero or runtime widths, ambiguous materialization and implicit integer conversions. Verify positive and negative cases against both frontends.
- **Sized Booleans — representation and execution.** Preserve width through reflection, layouts, Psi publication and verification, the interpreter and native ABIs. Compare both engines on packed fields, arrays, padding, generic calls and foreign storage. A `bool8` read of `0x80` must be true without mutating the source; assignment must write `0x01` for true and `0x00` for false. Make `boolean_representation_loan` accept byte 2 and add a restricted-domain reject twin. Keep `crash_entry_boolean_view` rejecting when false remains possible. Test neighboring bits and optimized execution.
- **Sized Booleans — cutover.** Migrate the active Omega compiler, bundled libraries, samples, tools, bootstrap consumers and test inputs. Choose widths from the actual storage or ABI contract. Remove bare `bool` in both compilers and tooling, retaining explicit diagnostic fixtures. Verify the hosted compiler rebuilds, representative programs run on both engines, and the bare spelling reports the replacement diagnostic.

- **LAYOUT-RENAME.** Rename `FixedLayout<Value>` to `Layout<Value>` and align `OmegaLayout` default-policy references across `source/library/core/memory/layout.omg`, `source-rust/`, `source/`, tests, samples, and remaining `wiki/` references to match [wiki/spec/layouts/plans.md](wiki/spec/layouts/plans.md).
  Acceptance: `git grep FixedLayout` returns zero matches in `source/`, `source-rust/`, `tests/`, `samples/`, and `wiki/spec/`, and the layout/codec tests pass.
