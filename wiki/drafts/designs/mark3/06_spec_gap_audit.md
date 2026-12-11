# MARK III Specification Coverage Audit

**Date:** 2026-11-28
**Baseline:** Branch `mark3` rebased on `main` (`f407c28f4563f`)
**Audited against:** `wiki/spec/` (`language/`, `terminal-psi/`, `proofs/`, `resources/`, `layouts/`) and `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`.

---

## 1. Already Implemented & Spec-Aligned

| Area | Spec Reference | MARK III Implementation |
| --- | --- | --- |
| **ASCII Lexical Profile & Escapes** | `wiki/spec/language/data_and_literals.md#lexical-profile`, `#quoted-bytes` | `lex/lexer.omg`: fixed ASCII lexer, `[A-Za-z_][A-Za-z0-9_]*` idents, ASCII whitespace, nested `/* ... */` (depth <= 64, fail-closed), closed escape set (`\"`, `\\`, `\n`, `\r`, `\t`, `\0`, `\xHH`). |
| **Place vs. Immutable SSA Val** | `wiki/spec/terminal-psi/fact_validity.md` | `arena/flat_ir.omg` and `pass3_check/check.omg`: keeps `Place` (storage) and `Val` (immutable SSA value) separate. Pass 3 reads only `FlatIR` and `ProgramArena`; Pass 4 runs only when `ir.ok && cs.ok`. |
| **Unsigned Exact Arithmetic Proofs** | `wiki/spec/language/numeric_values.md#arithmetic-and-comparisons`, `wiki/spec/terminal-psi/integer_proof_evidence.md` | `pass3_check/check.omg`: fail-closed unsigned `[lower, upper]` interval proofs for `u8`/`u16`/`u32`/`u64`/`bool` on `+`/`-`/`*`/`/`/`%`/`<<`/`>>`/`as`/indexing/return; `emit.omg` emits bare instructions with no runtime trap branches. |
| **Local Type Annotations & Mutability** | `wiki/spec/language/ownership.md#local-type-annotations`, `#owned-local-mutability` | `pass2_lower/lower.omg` and `pass3_check/check.omg`: requires explicit types on `let [mutable] binding: ValueType = ...;`; rejects overwrites and `@mutable` borrows of immutable locals. |
| **Nested Machines & Flat Lowering** | `wiki/spec/language/machines.md#nested-machines-and-identity`, `wiki/spec/terminal-psi/control_flow.md#graph-and-frontier` | `pass1_index/index.omg` (`scan_nested_machines`) and `pass2_lower/lower.omg`: lowers lexically scoped nested machines flat; `emit.omg` emits $O(1)$-stack value and void tail calls (`jmp rel32`). |
| **Qualified Imports & `public` Gate** | `wiki/spec/language/modules.md#names-and-imports`, `#visibility` | `pass1_index/index.omg` (`scan_use`, `scan_file_append`) and `pass2_lower/lower.omg` (`lookup_qualified_decl`): multi-file `use <path> [as <alias>];` and `|alias|::name` checked against `FLAG_PUBLIC`. |
| **Basic `requires` & Branch Tightening** | `wiki/spec/language/state_contracts.md#requirement-clauses` | `pass1_index/index.omg` (`scan_requires`) and `pass3_check/check.omg`: `requires parameter (<= | < | >=) immediate`, compound `&&`/`||` guards, negated-guard tightening across multi-arm `transition`, and `left < right` facts for `@[u8]` slices. |

---

## 2. Partial Implementations & Spec Deviations to Fix

| # | Spec File + Anchor | What Spec Requires | What MARK III Currently Does |
| --- | --- | --- | --- |
| **D1** | `wiki/spec/terminal-psi/fact_validity.md#mutation-and-current-storage-facts` | Writes invalidate overlapping facts; two reads of a mutated place have distinct versions. | **FIXED** (`check.omg`: `invalidate_rel_place` on `OP_STORE` and `@mutable` borrow release, with a direct `FlatIR` negative test). |
| **D2** | `wiki/spec/terminal-psi/byte_views.md#values-and-observations` | Slice length is an arbitrary `u64` unless bounded by contract or origin. | **FIXED** (`check.omg`: `carrier_max(TY_U64)` in `check_slice_len_inst`). |
| **D3** | `wiki/spec/language/expressions.md#evaluation-schedule` | Standard operator precedence; short-circuit `&&`/`||` (RHS sees LHS facts); lazy `match` arms. | **FIXED** (`lower.omg`: iterative Pratt parser, short-circuit `&&`/`||` CFG, lazy `match` CFG). |
| **D4** | `wiki/spec/language/data_and_literals.md#integer-radix-spellings`, `numeric_values.md#literal-landing-and-destinations` | `0x`/`0b`/`0o`, `_` separators, explicit suffixes (`42u8`, `17u13`), exact-rational anonymous arithmetic. | **PARTIAL (M6 FIXED `u<N>`/`i<N>` & `uN`/`iN` `1..=64`):** `lexer.omg`/`index.omg`/`mono.omg`/`lower.omg` handle `0x`/`0b`/`0o`, `_`, `u8`..`u64`/`i8`..`i64`, and `u<N>`/`i<N>` (`1..=64`); exact-rational anonymous arithmetic stays for M11. |
| **D5** | `wiki/spec/language/data_and_literals.md#quoted-bytes` | `"..."` has type `@[u8]` backed by immutable image storage, with escapes decoded. | **FIXED (<=32B literals):** `lower.omg` decodes the closed escape set (`\"`, `\\`, `\n`, `\r`, `\t`, `\0`, `\xHH`) and lowers `"..."` directly to `@[u8]` slices. |
| **D6** | `wiki/spec/language/ownership.md#property-declarations`, `terminal-psi/ownership.md#claim-paths` | `data Foo [copy]` / `[linear]`; default owned data is affine (move at most once); linear consumed once; cleanup. | **FIXED (M5 + M9):** affine moves (`CHK_USE_AFTER_MOVE`), `[copy]` checks (`CHK_COPY_CONTAINS_NONCOPY`), `[linear]` consumption (`CHK_LINEAR_UNCONSUMED`, `CHK_LINEAR_JOIN_MISMATCH`), partial moves, field restoration, and automatic `dropped by` scope-exit cleanup (`EFF_IS_CLEANUP`, `CHK_DOMAIN_CLEANUP_FAIL`). |
| **D7** | `wiki/spec/terminal-psi/loans.md#reborrow-lineage-and-access`, `ownership.md#borrows-and-aliases` | Per-field loan tracking, scoped loan release, reborrow lineage, `@write` authority. | **FIXED (M5):** per-field bitmask NLL loan table (`compute_nll_uses`, `expire_nll_loans`), reborrow suspension/freezing, borrowed-storage restoration windows (`CHK_RESTORE_MISSING`/`CHK_RESTORE_JOIN_MISMATCH`), `@write Value` write-only borrows (`CHK_WRITE_ONLY_READ`), and `<'a>` lifetimes with return-borrow escape checks (`CHK_ESCAPE_LOCAL`/`CHK_LIFETIME_MISMATCH`). |
| **D8** | `wiki/spec/language/domains.md#exact-coercion-and-erasure` | General `ValueType in Domain`, `as +Domain`/`as -Domain`, `Wrapping` on all widths plus `*` and unary `-`. | **FIXED (M9):** semicolon-terminated `domain` decls (predicates, refinement `Parent::Child`, aliases `= FirstDomain & SecondDomain`, `dropped by`), `ValueType in FirstDomain & SecondDomain`, `as =Keep -Remove +Add` cast checks, `Wrapping`/`Saturating`/`Trapping`, and suffixed operators (`+%`/`+|`/`+!`) with x86-64 codegen and inline `jcc +2; ud2` traps (109/109 groups). |
| **D9** | `wiki/spec/layouts/plans.md#home-layout-realization` | Packed/aligned layouts (`size_of`/`align_of`); nested `data`, arrays, slices, borrows as fields; signed `i8`..`i64` and `f32`/`f64`. | **PARTIAL (M2 FIXED for all int/aggregate/slice/layout features):** interned `TypeEntry` table, signed `i8`..`i64` with sign-magnitude intervals, unary `-`/`~` and `^`, nested `data` fields, `@mutable [Element]`, subslices `@slice[start..end]`, real `size_of`/`align_of` layouts, and low-address frames pass 69/69 groups; `f32`/`f64` floats remain deferred. |
| **D10** | `wiki/spec/terminal-psi/control_flow.md#graph-and-frontier`, `patterns.md` | Multi-block CFG with block params/joins, SCC/loop invariants, general pattern arms. | **FIXED (M1 + M3):** forward topological DAG CFG (`OP_JUMP`, SoA `CfgStates` joins), `data`+`case` sums, `Never`, exhaustiveness and payload/range/record pattern matching, and nested-state loop invariants (79/79 groups). |
| **D11** | `wiki/spec/build/calling_plans.md`, `terminal-psi/boundary_calls.md` | Target ABI (Win64 `rcx/rdx/r8/r9` + shadow space; SysV 6-reg; AAPCS64); checked provider bindings. | **FIXED (M4 + M7 + M14):** `ABI_WIN64`, `ABI_SYSV64`, `ABI_AAPCS64`, and `ABI_WIN_ARM64` (`x18` reserved) across all 5 hosted targets (`linux_x86_64`, `windows_x86_64`, `linux_arm64`, `macos_arm64`, `windows_arm64`), checked `boundary`/`ProviderTable` bindings, `PSITERM\0` `.psi` codec and interpreter, and `build.omg`/CLI driver (141/141 groups). |
| **D12** | `wiki/spec/language/state_contracts.md` | Full `requires`, `ensures`, `reaches`, `crashes`, `terminates` with general predicates. | **FIXED (M3 + M8 + M10):** general `requires`/`ensures` and loop invariants (M3), `reaches`/`crashes`/`suspends`/`blocks`/`invokes`/`ProcessExit` (M8), and `terminates`/`terminates by` lexicographic and mutual SCC ranking with Tarjan + Kahn (M10, 114/114 groups). |
| **D13** | Scalable arenas & buffers | Compile arbitrary real programs. | **FIXED (M4):** scaled arenas (`4096` tokens, `512` decls, `1024` params, `512` members, `128` places, `512` vals/insts, `32` blocks, `64 KiB` `.text` PE64 & ELF64) with $O(1)$ FNV-1a open-addressed hash tables (`decl_buckets`, `place_buckets`) and $O(\text{active})$ dirty-water resets (83/83 groups). |

---

## 3. Prioritized Roadmap to Full Spec Completion

### Tier 1 — Soundness Fixes & Core Language (Highest Yield)
1. **Fix D1–D2** (relational invalidation on `OP_STORE`, `u64::MAX` slice length) and **D3–D5** (operator precedence, short-circuit `&&`/`||`, radix/suffixed literals, escape decoding, `.rdata` `"..."` as `@[u8]`).
2. **Full scalar & aggregate types:** signed `i8`/`i16`/`i32`/`i64` and `u<BITS>`/`i<BITS>`, `f32`/`f64`, unary `-`/`~`, `^`, nested `data` fields, `[Element; COUNT]` for non-scalar `Element`, `@mutable [Element]`, subslice `@slice[start..end]`, packed/aligned layout calculation (`size_of`/`align_of`).
3. **General CFG, block joins & relational solver:** `OP_JUMP` with block params, frontier joins, SCC/loop invariants, linear-inequality proof evidence solver, full `requires`/`ensures`.
4. **Sum types (`case`), `Never`, & general pattern matching:** tagged unions, exhaustiveness, payload binding, integer/range/record patterns.
5. **General calling convention:** >4 args (stack args), by-value records/slices, Win64 vs SysV ABI, qualified record literals.

### Tier 2 — Ownership, Generics, Traits, Effects & Domains
6. **Ownership, `[copy]`/`[linear]`, & per-field NLL loans** (`ownership.md`, `lifetimes.md`, `loans.md`).
7. **Generics & monomorphization** (`<Element>`, const params, bounds, type aliases).
8. **Traits, conformances & `boundary` providers** (`trait`, `satisfies`, `Requirement::operation(...)`).
9. **Effects & operational envelopes** (`reaches`, `crashes`, `suspends`, `blocks`, `invokes`, `ProcessExit`).
10. **User-defined `domain`s** (`as +Domain`/`as -Domain`, `Saturating`/`Trapping`/`Wrapping`, domain cleanup).

### Tier 3 — Proofs, Resources, Layouts & Portable Psi
11. **Termination & ranking** (`terminates` / `terminates by`, mutual SCC ranking).
12. **Mathematical proof kernel** (`Prop`, `Int`/`Nat`/`Rat`, `theorem`, quantifiers, induction, `[erased]` erasure).
13. **Resources & authority** (storage authority, `access`/atomics, `native_borrows`, `logical_work`).
14. **Layouts, wire `codecs`, `recasts`, & `byte_views`**.
15. **Portable `.psi` (`PSITERM\0`) wire codec** (`encoding.md`), **remaining 3 hosted targets** (`linux_arm64`, `macos_arm64`, `windows_arm64`), and **`build.omg` / CLI driver**.

### Tier 4 — Complete 99-File Spec Closure & 100M LOC Self-Hosting (M15–M20)
16. **M15 — IEEE Floating-Point (`f32`/`f64`) & SIMD:** `language/numeric_values.md` (IEEE 754 `f32`/`f64`, NaN/Inf/rounding domains, SSE2/NEON codegen) and `language/simd.md` (vector lanes and target vector ops).
17. **M16 — Machine Values, `some` Packages, Dynamic Dispatch, Reflection & Eval:** `language/machine_values.md`, `language/some_packages.md`, `terminal-psi/dynamic_dispatch.md`, `language/evaluation.md`, `language/reflection.md`, `language/dependent_values.md`, `language/constants.md`, `language/counts_and_addresses.md`.
18. **M17 — Async Suspension Runtime & Advanced Resources:** `resources/suspension.md`, `resources/activation_storage.md`, `resources/typed_runs.md`, `resources/device_access.md`, `resources/content_custody.md`, `resources/bounded_growth.md`, `resources/bounded_input.md`, `resources/entry_stacks.md`, `build/task_runtime.md`.
19. **M18 — Inline Assembly, Bare-Metal & FFI / Foreign Ecosystem:** `language/assembly.md`, `build/hardware_materialization.md`, `build/interrupt_obligations.md`, `build/uefi_entry.md`, `build/foreign_bindings.md`, `build/foreign_storage.md`, `build/opaque_representations.md`, `build/private_callbacks.md`, `build/assumed_binding_contracts.md`, `build/external_roots.md`, `build/machine_state_evidence.md`.
20. **M19 — Package Manager, Build Ecosystem & Advanced Proofs:** all 8 `packages/*.md` (`locks.md`, `sources.md`, `review.md`, `acceptance.md`, `resolver_security.md`, `staged_inputs.md`, `toolchain.md`, `boundaries.md`), remaining `build/*.md` (`testing.md` runner, `component_publication.md`, `executable_installation.md`, `program_launch.md`, `macos_application.md`, `permissions.md`, `platform_services.md`, `scoped_execution.md`, `configuration.md`, `compiler_request.md`, `compiler_storage.md`, `observations.md`, `optimizations.md`, `validation_subjects.md`, `behavior_exclusions.md`, `boundary_shapes.md`, `declarations.md`, `execution.md`), and `proofs/quotients.md`, `proofs/classicality.md`, `proofs/kernel_metatheory.md`, `terminal-psi/product.md`, `terminal-psi/structural_predicates.md`.
21. **M20 — 100M LOC Scaling & Stage-2 == Stage-3 Self-Hosting:** extent/heap-backed growable SoA arenas (`@mutable [Element]` replacing fixed stack caps), modular `.psi` interface summaries (no re-lexing or re-checking of upstream packages), parallel per-package compilation, and byte-for-byte `mark3_stage2 == mark3_stage3` bootstrap compiling `source/mark3/` itself.
