# Self-host Omega subset contract

This document defines the Omega language subset allowed in the self-hosted
Omega compiler source closure listed below and required from the Epsilon-written
bootstrap compiler (`bootstrap/omega/compiler/`). It keeps the single language
specification in [`wiki/spec/`](../../wiki/spec/) free of bootstrap annotations
and keeps [`source/library/`](../../source/library/) designed for ordinary
Omega users rather than contorted around bootstrap limits.

Three nested sets govern bootstrap construction:

```text
used(Omega-in-Omega compiler closure)
  ⊆ implemented(Omega-in-Epsilon bootstrap compiler)
  ⊂ implemented(Omega-in-Omega product compiler) == Full Omega Spec (wiki/spec/)
```

Every runtime construct admitted in this subset preserves its exact specified
execution semantics in [`wiki/spec/`](../../wiki/spec/); an unsupported runtime
construct in the bootstrap compiler fails explicitly as `Incomplete`.

**Omega-in-Epsilon check-light trust boundary:** `source/` retains every `requires`,
`ensures`, `terminates`, bounds, and ownership annotation required by the full
Omega language. Omega-in-Epsilon (`bootstrap/omega/compiler/`) parses and accepts those
annotations without duplicating Omega's static proof, bounds, arithmetic-range,
termination-ranking, or borrow/aliasing checkers. Full static verification of
the Omega compiler closure is established when Omega-in-Omega (built by
Omega-in-Epsilon) compiles unmodified `source/application/build.omg`, passes the
negative rejection suites, and reproduces itself. Do **not** add new proof/checker
rules or language features to `bootstrap/omega/compiler/` without an explicit
owner ruling (surface directly to the owners or open a GitHub issue).

## Guarded self-host compiler roots

`./target/release/xtask check-rules` enforces the construct ceiling below across the
self-hosted compiler closure:

- [`source/foundation/`](../../source/foundation/)
- [`source/subsystems/source/`](../../source/subsystems/source/)
- [`source/subsystems/compiler/`](../../source/subsystems/compiler/)
- [`source/subsystems/interpreter/`](../../source/subsystems/interpreter/)
- [`source/subsystems/package-manager/`](../../source/subsystems/package-manager/)

**Owner-ratified Lean Pass-1 architecture (3-pass fixed-point):**
Pass-1 `source/application/alpha_main.omg` is a **disposable, minimal, check-light**
in-memory bootstrap driver compiled by `Omega-in-Epsilon`. Its transitive closure
must exclude:
- **`PSIART` wire & codec (`psi_artifact_wire`, `psi_artifact_codec`, `checked_program_to_psi`):** Pass-1 lowers in memory from `LoweredProgram` directly to native/Alpha input without encoding or decoding `PSIART` bytes.
- **Full Psi interpreter (`omega_interpreter`):** Pass-1 uses ground manifest evaluation rather than a general-purpose Psi VM.
- **Full static proof-search & PCC (`lowered_program_to_checked_program`, `stage06_proof_*`, `psi-to-code/verification`):** Full static proofs, Psi (`PSIART`), PCC, and negative rejection suites are enforced at native speed in Pass 2 and self-reproduced bit-for-bit in Pass 3 (`pass-2 == pass-3`).
- **`{hardware}/**` SIMD & `asm machine` (target: 0 `asm` files):** Hosted SIMD leaves (`simd_scan`, `tokens/structural`, `blake3` AVX2/NEON) stay isolated behind hosted provider selection; `alpha_main.omg` imports only portable pure-Omega leaves.
- **Expression/pattern floor:** Integer `match` / `transition` arms in `alpha_main.omg`'s closure use literal integer patterns rather than named `const` identifiers.

The [hosted application](../../source/application/) is the bootstrap goal.
Its Alpha bootstrap entry (`source/application/alpha_main.omg`) and its
real transitive closure across `source/` (excluding `*_test.omg` and hosted-only
providers isolated behind `Build::select_provider`) must stay strictly within
this Lean Pass-1 ceiling. Keep hosted-only full-Omega code (native SIMD `asm machine`,
parallel execution, OS `mmap` syscalls, `PSIART` wire codecs, full `omega_interpreter`,
and Stage 06 proof-search/PCC) in separate modules that `alpha_main.omg` does not import.

**Owner-approved bounded widening (check-light concrete generics & Alpha
linear-memory `|vm|::OsPageMemory`):** By explicit owner ruling, the
Omega-in-Epsilon bootstrap compiler supports:
1. **Check-light concrete monomorphization** of `data<T, ...>` (records and
   sums) and `machine<T, ...>` with explicit concrete type arguments (layout
   and stride substitution plus monomorphized lowering, with zero static
   proof/borrow/lifetime/trait-bound checking; unsupported generic forms such
   as `const` generics outside legacy array templates, trait-bounded type
   parameters, wrong arity, non-copy arguments for `[copy]` parameters,
   recursive generic data, or uninstantiated uses fail closed as `Incomplete`).
2. **Alpha linear-memory `|vm|::OsPageMemory` provider:** a bump/arena
   allocator over Alpha's flat linear address space (no OS syscalls) lowering
   page-backed buffers (`|pages|::PageBuffer<T>`, `DynamicBuffer<T>`) so the
   self-hosted compiler closure executes directly on Alpha without duplicating
   or rewriting `source/` around fixed-capacity arrays.
3. **Transitive `alpha_main.omg` closure enforcement** in
   `./target/release/xtask check-rules` so no unapproved construct can enter
   the Alpha bootstrap closure silently.

Bundled libraries under [`source/library/`](../../source/library/) (`core`,
`allocation`, `system`, and others) remain full Omega for ordinary users, but
Omega-in-Epsilon loads them strictly demand-driven: never widen `bootstrap/omega` to
handle unused full-Omega library declarations when the `alpha_main.omg` closure
does not execute them.

Test files named `*_test.omg` under the guarded roots are also exempt from
this subset check: they stay outside the self-hosted compiler closure and use
full-Omega requirement traits, `satisfies` edges, callable aliases, and generic
test adapters ([testing.md](../../wiki/spec/build/testing.md)).

## Dependency loading boundary

Under [validation subjects](../../wiki/spec/build/validation_subjects.md), a
dependency package (`core`, `allocation`, `system`, and any other imported
library) is not a validation subject unless explicitly requested with
`Build::validate`.

The bootstrap compiler must load and check dependencies **demand-driven**:

- Follow explicit file `use` edges from the subject's Build and Product roots.
  Never lex, parse, or check unused files in dependency packages such as `core`
  or `allocation`.
- Check only the declarations demanded by the subject closure; defer unused
  dependency bodies.
- Do not add a duplicate compiler-sanctioned fork of `source/library/` for
  bootstrap. Keep the real library contracts and narrow only what the bootstrap
  closure actually imports and demands.

## Construct table

Each row links to its normative rule in [`wiki/spec/`](../../wiki/spec/).
Columns distinguish what the self-host compiler closure may author from what
the Epsilon bootstrap compiler implements.

| Language area | Spec | Allowed in self-host closure | Bootstrap compiler status |
| --- | --- | --- | --- |
| File-explicit `use` imports & visibility | [modules.md](../../wiki/spec/language/modules.md) | **Yes** (`use file.omg;`, `use {pkg}/file.omg as alias;`, `public`) | Implemented (whole-set); demand-driven dependency deferral **Open** |
| Monomorphic `data` records, `[copy]`, `[affine]`, `[linear]`, sums (`case`) | [data_and_literals.md](../../wiki/spec/language/data_and_literals.md) | **Yes** (monomorphic copy, affine, and linear records and sums, `..` zero omission) | **Check-light in Omega-in-Epsilon:** lowers owned `[copy]`, `[affine]`, and `[linear]` records/sums, explicit `move`, record destructuring (`let S { ... } = move x;`), and affine/linear sum payload extraction; Omega-in-Omega enforces full single-consumption and linearity proofs |
| Monomorphic `machine` & nested state machines | [machines.md](../../wiki/spec/language/machines.md) | **Yes** (free and nested `machine`, ordinary calls, terminal transfers) | Implemented for admitted scalar/record/view forms |
| Integer & Boolean scalars, numeric policies, casts | [numeric_values.md](../../wiki/spec/language/numeric_values.md) | **Yes** (`bool8`, `u1`..`u128`, `i8`..`i128`, `Unit`, `Never`, `in Wrapping`/`Trapping`, explicit `as`) | Implemented for admitted unsigned/signed families including `u128`/`i128` |
| Floating-point (`f32`, `f64`) & SIMD | [numeric_values.md](../../wiki/spec/language/numeric_values.md), [simd.md](../../wiki/spec/language/simd.md) | **No** (compiler manipulates IEEE-754 bits as integer words) | Out -> `Incomplete` |
| Fixed arrays `[Element; COUNT]` & borrowed views `@[Element]`, `@mutable [Element]` | [ownership.md](../../wiki/spec/language/ownership.md), [byte_views.md](../../wiki/spec/terminal-psi/byte_views.md) | **Yes** (fixed arrays, shared/exclusive whole & field borrows `@Value`, `@mutable Value`, `$param`, slices) | Implemented for scalar/byte/record slices & arrays; broader borrowing **Open** |
| Expressions, `let`/`mutable`, `move`, destructuring, `transition`, `match`, `return` | [expressions.md](../../wiki/spec/language/expressions.md), [patterns.md](../../wiki/spec/language/patterns.md) | **Yes** (short-circuit `&&`/`||`, `move`, record destructuring, subjectless/Bool/int/case `transition` & `match`) | Implemented for admitted scalar, copy, affine, and linear record/sum forms and payload bindings |
| Entry/exit contracts (`requires`, `ensures`) & `terminates`/`terminates?` | [state_contracts.md](../../wiki/spec/language/state_contracts.md), [termination.md](../../wiki/spec/language/termination.md) | **Yes** (authored in `source/` and enforced in full by Omega-in-Omega and the Rust comparator) | **Check-light in Omega-in-Epsilon:** parsed and accepted without static proof/ranking discharge; enforced by Omega-in-Omega self-compilation and negative suites |
| Service reach & operational ceilings (`reaches`, `blocks?`) | [effects.md](../../wiki/spec/language/effects.md), [process_exit.md](../../wiki/spec/language/process_exit.md) | **Yes** (for `StandardInput`, `StandardOutput`, `ProcessExit`, and `|vm|::OsPageMemory` on Alpha bootstrap entries) | Alpha lowers `Console::read_byte` (with `blocks?`), `Console::write_byte`, `ProcessExit::exit_process`, and `|vm|::OsPageMemory` (flat linear-memory 4 KiB bump allocator backing `|pages|::PageBuffer<T>` and `DynamicBuffer<T>`, with no OS syscalls). |
| Ground `build.omg` & dependency registration | [declarations.md](../../wiki/spec/build/declarations.md), [provider_selection.md](../../wiki/spec/build/provider_selection.md) | **Yes** (`BuildProduct`, `Build::dependency`, `|dependency|::add`, `Build::service`, `Build::bind`) | Implemented for direct path/bundled deps; transitive edges & grants **Open** |
| `trait` & `boundary trait` declarations | [conformances.md](../../wiki/spec/language/conformances.md), [effects.md](../../wiki/spec/language/effects.md) | **No** (consumed only from demanded `core`/`system` declarations; never declared in self-host closure) | Parser retains boundary-trait headers for demanded core/system files; general traits **Out -> `Incomplete`** |
| `conformance` / `satisfies` declarations | [conformances.md](../../wiki/spec/language/conformances.md) | **No** (enforced by `xtask check-rules`) | Out -> `Incomplete` |
| `domain` declarations & qualification policies | [domains.md](../../wiki/spec/language/domains.md) | **No** (enforced by `xtask check-rules`) | Under Omega-in-Epsilon check-light, plain non-generic `[u8]` shared byte domains resolve and lower their slice descriptors and `as +Domain`/`as -Domain` casts without bespoke `no_nul` static proof checking (runtime `no_nul()` and byte-observation calls remain live; Omega-in-Omega enforces domain predicates). Core integer policies have separate checks. Other subject domains yield `Incomplete`. |
| `boundary data` opaque declarations | [opaque_representations.md](../../wiki/spec/build/opaque_representations.md) | **No** (enforced by `xtask check-rules`) | Out -> `Incomplete` |
| Generic `data<...>` / `machine<...>` & explicit lifetime binders `<'a>` | [generics.md](../../wiki/spec/language/generics.md), [lifetimes.md](../../wiki/spec/language/lifetimes.md) | **Bounded Yes** (owner-approved concrete type-parameterized `data<T, ...>` and `machine<T, ...>` with optional `[copy]`/`[affine]`/`[linear]` and leading `'view` lifetimes on `machine<'view, T>`, plus lifetime-only `Scoped` `data<'a>`/`machine<'a>`; `const` generics, trait-bounded type parameters, and mixed lifetime+type `data<'a, T>` remain **No**, enforced by `xtask check-rules`) | **Check-light concrete monomorphization in Omega-in-Epsilon:** lowers concrete instantiations of `data<T, ...>` (records and sums) and `machine<T, ...>` (including `DynamicBuffer<T>`, `PageBuffer<T>`, `CreateOutcome<T>`, `size_of::<T>()`, `align_of::<T>()`, `zero_value::<T>()`) with exact layout/stride substitution and zero static proof/borrow/lifetime/trait-bound checking. Lifetime-only non-linear `data<'a, ...>` retains `Scoped` layout/stride support. Unsupported generic forms (`const` generics outside legacy array templates, trait-bounded type parameters, wrong arity, non-copy arguments for `[copy]` parameters, cyclic instantiations, or uninstantiated uses) fail closed (`Incomplete`). |
| Type `alias` & structural callable aliases (`data Handler = machine(...)`) | [machine_values.md](../../wiki/spec/language/machine_values.md) | **No** (enforced by `xtask check-rules`) | Out -> `Incomplete` |
| Mathematical `proof` / `lemma` / `axiom` / `theorem` declarations | [foundation.md](../../wiki/spec/proofs/foundation.md), [mathematical_bindings.md](../../wiki/spec/proofs/mathematical_bindings.md) | **No** (enforced by `xtask check-rules`) | Out -> `Incomplete` |
| `asm machine` | [assembly.md](../../wiki/spec/language/assembly.md) | **No** (enforced by `xtask check-rules`; native SIMD providers stay isolated outside the Alpha bootstrap closure) | Out -> `Incomplete` |
| `Unsafe` reach / `Build::enable_unsafe` / native borrow upgrades | [native_borrows.md](../../wiki/spec/resources/native_borrows.md) | **No** (enforced by `xtask check-rules`) | Out -> `Incomplete` |
| Concurrency, atomics, reflection, recasts, codecs | [concurrency.md](../../wiki/spec/language/concurrency.md), [reflection.md](../../wiki/spec/language/reflection.md), [recasts.md](../../wiki/spec/layouts/recasts.md), [codecs.md](../../wiki/spec/layouts/codecs.md) | **No** | Out -> `Incomplete` |

## Changing this subset

**Hard ceiling — owner approval required.** Any change that widens what the
self-host closure may use, adds a new language construct to
`bootstrap/omega/compiler/`, or adds static proof/bounds/termination/borrow
checking in Epsilon is **design-blocked** and requires an explicit owner ruling
(surface directly to the owners or open a GitHub issue). Before
escalating, show that refactoring `source/` within the existing subset cannot
avoid the construct and that it passes the
[retention test](../MINIMIZATION.md#retention-test). Once approved, update this
table and `./target/release/xtask check-rules` in
[`tools/xtask/rules/bootstrap_subset.omg`](../../tools/xtask/rules/bootstrap_subset.omg)
in the same PR rather than drifting silently.

Shrinking `bootstrap/omega/compiler/` (removing redundant proof/checker code)
and simplifying `source/` to use fewer features do not require an owner ruling.
