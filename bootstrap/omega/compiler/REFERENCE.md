# Omega-in-Epsilon compiler reference

[Compiler map](README.md) · [Subset contract](../SUBSET.md) · [Bootstrap contract](../../CONTRACT.md) · [Tested routes](../../../wiki/development/bootstrap/README.md)

This document summarizes the current architecture, module layout, wire boundary, and capacity limits of **Omega-in-Epsilon** (`bootstrap/omega/compiler/`). Earlier milestone logs and historical measurements remain in Git history and [wiki/development/bootstrap/](../../../wiki/development/bootstrap/README.md).

## Role and trust boundary

Omega-in-Epsilon compiles the [documented Omega bootstrap subset](../SUBSET.md) directly to raw **Alpha** bytecode tapes (`AlphaBootstrapV6`).

- **Check-light sound lowering:** Omega-in-Epsilon parses unmodified Omega contracts and annotations (`requires`, `ensures`, `terminates`, domain qualifications, mathematical `let` definitions) without duplicating static proof, bounds, arithmetic-overflow, termination-ranking, or borrow/aliasing checkers. Full static verification is enforced by **Omega-in-Omega** (`source/`) and the Rust comparator (`source-rust/`).
- **Fail closed on unsupported runtime constructs:** Supported runtime forms preserve their exact semantics in [`wiki/spec/`](../../../wiki/spec/). Unsupported runtime forms (such as `asm machine`, floating point, SIMD, const-generic or trait-bounded generics, concurrency, or `Unsafe`) fail explicitly as `Incomplete`.
- **Demand-driven dependency loading:** Under [validation subjects](../../../wiki/spec/build/validation_subjects.md), unused files and declarations in dependency packages (`core`, `allocation`, `system`) are skipped via [demand.epsilon](packages/reachability/demand.epsilon) and [declaration_demand.epsilon](packages/reachability/declaration_demand.epsilon).

## Pipeline and module map

All `.epsilon` members listed in [omega_compiler.epsilon.sources](omega_compiler.epsilon.sources) concatenate in manifest order into one Epsilon translation unit driven by [construct_omega.epsilon](../construct_omega.epsilon).

| Phase | Responsibilities | Modules |
| --- | --- | --- |
| **Shared IR** | Syntax, token, declaration, type, and outcome tables shared across phases. | [representations.epsilon](representations.epsilon) |
| **Request & outcomes** | Decode sealed compiler requests, validate UTF-8, and encode `Reject` / `Incomplete` / tape output frames. | [request_and_utf8.epsilon](request/request_and_utf8.epsilon), [outcome.epsilon](request/outcome.epsilon) |
| **Lexing** | Byte classification and streaming significant-token scanning. | [byte_classes.epsilon](source-to-tokens/byte_classes.epsilon), [scan.epsilon](source-to-tokens/scan.epsilon) |
| **Parsing** | Unit-set/streaming orchestration, recursive-descent/state-machine grammar, AST writers, file imports, type operands, and integer literals. | [unit_set.epsilon](parser/unit_set.epsilon), [parser.epsilon](parser/parser.epsilon), [ast_helpers.epsilon](parser/ast_helpers.epsilon), [file_imports.epsilon](parser/file_imports.epsilon), [type_operands.epsilon](parser/type_operands.epsilon), [integer_literals.epsilon](parser/integer_literals.epsilon) |
| **Packages & Build** | Source-set framing, package lineage/units, ground `build.omg` execution, dependency/link syntax, and demand-driven reachability. | [packages/README.md](packages/README.md), [build.epsilon](packages/build/build.epsilon), [units.epsilon](packages/units.epsilon), [demand.epsilon](packages/reachability/demand.epsilon) |
| **Resolution** | Visibility-checked declaration lookup, file imports, type aliases, byte-observation declarations, attached constants, and Build-bound services/providers. | [declarations.epsilon](resolution/declarations.epsilon), [type_aliases.epsilon](resolution/type_aliases.epsilon), [byte_observations.epsilon](resolution/byte_observations.epsilon), [services/](resolution/services/) |
| **Checking & layouts** | Compiler state, unit compilation loop, scalar/word/policy typing, expression checking, record/sum/array/scoped layouts, check-light concrete monomorphization (`data<T, ...>` / `machine<T, ...>`), pattern matching, storage/places/slices/loans, and compile-time scalar constant evaluation. | [scalar_compilation.epsilon](scalar_compilation.epsilon), [compile_units.epsilon](compilation/compile_units.epsilon), [monomorphize.epsilon](checking/generics/monomorphize.epsilon), [checking/README.md](checking/README.md) |
| **Alpha emission** | Alpha bytecode tape writer, activation frames, conditions, control flow, case matches, scalar/wide/policy/slice/byte-observation lowering, Alpha linear-memory `|vm|::OsPageMemory` lowering, and constant image. | [tape.epsilon](alpha/tape.epsilon), [emit_value.epsilon](alpha/values/emit_value.epsilon), [virtual_memory.epsilon](alpha/values/virtual_memory.epsilon), [alpha/control/](alpha/control/), [alpha/values/](alpha/values/) |

## Request & target contract

- **Request framing:** The [compiler request contract](../../../wiki/spec/build/compiler_request.md) defines the sealed compiler request input boundary. The v2 construction entry interprets a ground application `build.omg`, resolves target-specific `ProgramEntry` and service providers (`Console::read_byte`, `Console::write_byte`, `ProcessExit::exit_process`), and compiles the selected Alpha target.
- **Alpha target limits (`AlphaBootstrapV6`):**
  - This emitter limits its own output to **134,217,724 bytes** (128 MiB minus 4-byte framing). Alpha accepts a separate 64-bit length and a raw tape up to the VM memory extent.
  - Constant image buffer: **134,217,724 bytes** ([constant_arrays.epsilon](checking/storage/constant_arrays.epsilon)).
  - Maximum label fixups: **14,913,080** ([tape.epsilon](alpha/tape.epsilon)).
  - Direct storage window: `0x20000000`..`0x60000000` above the downward-growing stack rooted at `0x10000000`.
  - These are outer Alpha/compiler resource bounds, not Omega language limits; exceeding any bound fails explicitly.

## Supported runtime highlights & deliberate exclusions

- **Supported:** Monomorphic and concrete-monomorphized `[copy]`, `[affine]`, and `[linear]` records and sums (`data<T, ...>`, `machine<T, ...>`, explicit `move`, record destructuring, sum payload extraction, `size_of::<T>()`, `align_of::<T>()`, `zero_value::<T>()`); integer carriers `bool8`, `u1`..`u128`, `i8`..`i128` with `Wrapping`/`Trapping` policies; fixed arrays and shared/exclusive slices and borrows; `transition`/`match`/nested state machines; top-level and carrier-attached scalar `const` evaluation; `Console` / `ProcessExit` / Alpha linear-memory `|vm|::OsPageMemory` lowering; `Scoped` lifetime-only record layouts where demanded; runtime `|bytes|::no_nul` byte observations.
- **Excluded (`Incomplete`):** `asm machine` (native SIMD stays outside the Alpha closure), floating-point (`f32`/`f64`) and SIMD vectors, const generics (outside legacy fixed-array templates), trait-bounded generics (`:`/`satisfies`), uninstantiated or wrong-arity generic uses, general traits/`conformance`/`satisfies`, `Unsafe`/native borrows, concurrency/atomics, reflection, recasts, and codecs. See [SUBSET.md](../SUBSET.md) for the normative table.

## Regression suites

- **Compiler cases & math kernel:** [`tests/fixtures/bootstrap/compiler_cases/`](../../../tests/fixtures/bootstrap/compiler_cases/) (including `math_kernel`, `generic_monomorphization`, `dynamic_buffer_alpha`, `affine_moves`, `affine_local_matches`, `linear_loans`, `byte_domains`, `qualified_templates`, `attached_constants`).
- **Closure-probe ladder & streaming parse:** [`tests/bootstrap/independent/`](../../../tests/bootstrap/independent/README.md) (`closure_probe`, `product/streaming_parse`, `whole_request`).
- **Executable & chain hygiene:** [`tests/bootstrap/interpreted/omega-executable/`](../../../tests/bootstrap/interpreted/omega-executable/) and [`tools/bootstrap/check-chain-hygiene.sh`](../../../tools/bootstrap/check-chain-hygiene.sh).
