# M16 Engineering Blueprint — Machine Values, `some` Packages, Dynamic Dispatch, Evaluation, Reflection, Dependent Values, Constants & Counts/Addresses

**Governing Specs (8 files):** `language/machine_values.md`, `language/some_packages.md`, `terminal-psi/dynamic_dispatch.md`, `language/evaluation.md`, `language/reflection.md`, `language/dependent_values.md`, `language/constants.md`, `language/counts_and_addresses.md`.

## 1. Key Spec Requirements
1. **`machine_values.md`:** Structural callable aliases (`data Op = machine(...) reaches ... crashes ...;`), open vs closed contracts (open contracts allowed in `const` static params, rejected in runtime positions), closed selection refinement (precondition weakening, postcondition/effect/termination refinement), explicit args only, no `dyn` (retired).
2. **`some_packages.md`:** Existential per-value type packages (`data Reader<'a, some S>`), uniform layout enforcement (references, callables over uniform types, or uniform owning carriers; reject inline `S`/`[S; N]`/explicit `Reader<File>`), stable-subject opening (`WitnessId` tied to `(place, version, idx_val)`), version invalidation on mutation/reassignment, no witness escape, owning `[linear]` packages.
3. **`dynamic_dispatch.md`:** Explicit `FlatIR` plan (`OP_SELECT_MACHINE`, `OP_CALL_INDIRECT`, `OP_PACK_SOME`, `OP_OPEN_SOME`), finite value-family rosters, indirect descriptor baseline with exact native/Psi agreement.
4. **`evaluation.md`:** Position-driven hermetic compile-time evaluation (`terminates`, `reaches none`, no `suspends`/`blocks`/unhandled `crashes`/axioms/`address_of`/`code_layout`, deterministic work budget), canonical static atoms for const-generic indices.
5. **`reflection.md`:** `|reflect|::schema`, `fields`, `field`, `callable`, `parameter`, `type_key`, `metadata` under lexical visibility authority; compile-time elaboration of `visit_runtime_fields` and sum visitors into ordinary typed calls.
6. **`dependent_values.md`:** Witness read-loans (reject mutating pinned witness while dependent borrow is live), ZII default-domain gating, lender-domain restoration obligations on `@mutable` lends, and published per-param field write frames.
7. **`constants.md`:** Package-scoped and type-scoped `const Type::NAME: T = expr;`, recursively `[copy]` (no `[linear]` or `dropped by`), `ConstMaterializable` bit layout check.
8. **`counts_and_addresses.md`:** `Count` (`u64`) vs `Index` vs `address`, inclusive geometry `embed(base) + embed(length) <= address::Bound`, `address_of(@place)`, `address_of::<M<Args>>()`, `align_of(val)` (nonempty slice proof), `code_layout::<M<Args>>()` (late native metadata, faults in pure Psi / rejected in `const`), disjoint high-bit interpreter namespaces (`0x4000...` code vs `0x8000...` storage).

## 2. Compiler Architecture (`source/` Mirror Layout)
- **Lexer (`source/subsystems/source/lexer.omg`):** Add `TOK_SOME = 104` (`"some"`). No new keywords for `reflect`, `address_of`, `code_layout`.
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** `TYK_CALLABLE`, `TYK_WITNESS`, `TYK_REFLECT_DESC`, `GPARAM_SOME`, `GPARAM_RUNTIME_VAL`, 20 `CHK_*` codes, and 4 compact `dirty`-gated SoA tables (`CallableTable`, `SomeTable`, `ConstEvalTable`, `WriteFrameTable`, ~17 KiB total).
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** `TY_FIELD_INFO..TY_CODE_LAYOUT`, `TY_CALLABLE_BASE`, `TY_WITNESS_BASE`, 11 opcodes (`OP_SELECT_MACHINE..OP_FIXED_ARR_LEN`) with 0 array bloat (`has_m16_ops: u8`).
- **Pass 1 / 1.5 / 2 / 3 (`source/subsystems/compiler/source-to-psi/`):** Uniform-layout validator, open-contract runtime gate, leaf-frame hermetic constant evaluator, Pass 2 reflection visitor elaboration, Pass 3 contract refinement + witness version/escape + dependent witness loans + lender-domain restoration + published write frames + inclusive address geometry (0 bytes added to `CfgStates`!).
- **Pass 4 (`source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`):** 8-byte code-address callable descriptors (`lea rax, [rip+disp32]` + `call r10` on x86-64; `adr x9, #imm21` + `blr x9` on ARM64), `OP_STORAGE_ADDR`, `OP_CODE_LAYOUT`, demanded entry emission.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Canonical `encoding.md` tags `122, 123, 138, 139, 141, 147` with disjoint `0x4000...` / `0x8000...` address namespaces and fail-closed verification.

## 3. Test Plan (`source/application/omega/m16_test.omg`, Layer 9 — 10 Groups)
1. **G1:** Runtime callables, ops records, open-contract runtime refusal, refinement refusal.
2. **G2:** Static `const F: Open` vs runtime effect ceiling refusal & unclosed generic refusal.
3. **G3:** Borrowed `some` packages, heterogeneous `[Reader; 2]`, uniform-layout / witness-mismatch / explicit-arg refusals.
4. **G4:** Opening stability, repacking, owning `[linear]` `some` packages, witness escape / cross-package / stale-opening refusals.
5. **G5:** Indirect dispatch across CFG joins, native/Psi agreement, forged `P_OP_CALL_MACHINE` fault.
6. **G6:** Hermetic compile-time `const` evaluation (`fib`, `div_exact`), div-by-zero / reach / budget refusals.
7. **G7:** `|reflect|` selectors, `type_key`, `visit_runtime_fields`, bad-selector & visibility refusals.
8. **G8:** Dependent witness read-loans, lender-domain restoration, published write frames & refusals.
9. **G9:** Type-scoped constants, `[linear]` const refusal, `address_of` in const refusal.
10. **G10:** `address_of`, `align_of(slice)`, `code_layout`, inclusive `address::Bound` geometry & all 4 refusals.
