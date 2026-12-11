# M16 Engineering Blueprint — Machine Values, `some` Packages, Dynamic Dispatch, Evaluation, Reflection, Dependent Values, Constants & Counts/Addresses

**Governing Specs (8 files):** `language/machine_values.md`, `language/some_packages.md`, `terminal-psi/dynamic_dispatch.md`, `language/evaluation.md`, `language/reflection.md`, `language/dependent_values.md`, `language/constants.md`, `language/counts_and_addresses.md`.

## 1. Key Spec Requirements
1. **`machine_values.md`:** Support callable aliases (`data Operation = machine(...) reaches ... crashes ...;`). Allow open contracts in `const` params; reject them at runtime. Check closed-selection refinement (weaker preconditions, narrower postconditions/effects/termination), require explicit args, and reject retired `dyn`.
2. **`some_packages.md`:** Support existential per-value packages (`data Reader<'a, some State>`) with uniform layout (references, uniform callables, or uniform owning handles; reject inline `State`, `[State; COUNT]`, and `Reader<File>`). Tie opened `WitnessId`s to `(place, version, idx_val)`, invalidate on mutation/reassignment, block witness escape, and support owning `[linear]` packages.
3. **`dynamic_dispatch.md`:** Lower dispatch in `FlatIR` (`OP_SELECT_MACHINE`, `OP_CALL_INDIRECT`, `OP_PACK_SOME`, `OP_OPEN_SOME`) using finite value-family rosters and indirect descriptors with native/Psi agreement.
4. **`evaluation.md`:** Run hermetic compile-time evaluation by position (`terminates`, `reaches none`, no `suspends`/`blocks`/unhandled `crashes`/axioms/`address_of`/`code_layout`, bounded work budget), producing canonical static atoms for const-generic indices.
5. **`reflection.md`:** Expose `|reflect|::schema`, `fields`, `field`, `callable`, `parameter`, `type_key`, `metadata` under lexical visibility; elaborate `visit_runtime_fields` and sum visitors at compile time into typed calls.
6. **`dependent_values.md`:** Enforce witness read-loans (reject mutating pinned witnesses under live dependent borrows), ZII default-domain checks, lender-domain restoration on `@mutable` lends, and published per-param write frames.
7. **`constants.md`:** Support package- and type-scoped `const Type::NAME: ValueType = expression;`, recursively `[copy]` (no `[linear]` or `dropped by`), checked for `ConstMaterializable` layout.
8. **`counts_and_addresses.md`:** Separate `Count` (`u64`), `Index`, and `address`; enforce `embed(base) + embed(length) <= address::Bound`; implement `address_of(@place)`, `address_of::<Machine<Args>>()`, `align_of(value)` (nonempty slice proof), and `code_layout::<Machine<Args>>()` (late native metadata; faults in Psi, rejected in `const`); split interpreter namespaces (`0x4000...` code, `0x8000...` storage).

## 2. Compiler Architecture (`source/` Mirror Layout)
- **Lexer (`source/subsystems/source/lexer.omg`):** Add `TOK_SOME = 104` (`"some"`); keep `reflect`, `address_of`, `code_layout` non-keywords.
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** Add `TYK_CALLABLE`, `TYK_WITNESS`, `TYK_REFLECT_DESC`, `GPARAM_SOME`, `GPARAM_RUNTIME_VAL`, 20 `CHK_*` codes, and 4 `dirty`-gated SoA tables (`CallableTable`, `SomeTable`, `ConstEvalTable`, `WriteFrameTable`, ~17 KiB).
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** Add `TY_FIELD_INFO..TY_CODE_LAYOUT`, `TY_CALLABLE_BASE`, `TY_WITNESS_BASE`, and 11 opcodes (`OP_SELECT_MACHINE..OP_FIXED_ARR_LEN`) with 0 array bloat (`has_m16_ops: u8`).
- **Pass 1 / 1.5 / 2 / 3 (`source/subsystems/compiler/source-to-psi/`):** Check uniform layout and open-contract bans, evaluate hermetic constants in leaf frames, elaborate reflection visitors in Pass 2, and verify refinement, witness versions/escape, dependent loans, lender-domain restoration, write frames, and address bounds in Pass 3 (0 bytes in `CfgStates`).
- **Pass 4 (`source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`):** Emit 8-byte callable descriptors (`lea rax, [rip+disp32]` + `call r10` x86-64; `adr x9, #imm21` + `blr x9` ARM64), `OP_STORAGE_ADDR`, `OP_CODE_LAYOUT`, and demanded entries.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Support `encoding.md` tags `122, 123, 138, 139, 141, 147` with disjoint `0x4000...` / `0x8000...` address spaces and fail-closed checks.

## 3. Test Plan (`source/application/omega/m16_test.omg`, Layer 9 — 10 Groups)
1. **G1:** Runtime callables, ops records, open-contract runtime refusal, refinement refusal.
2. **G2:** Static `const F: Open` vs runtime effect-ceiling and unclosed-generic refusals.
3. **G3:** Borrowed `some` packages, `[Reader; 2]`, uniform-layout / witness-mismatch / explicit-arg refusals.
4. **G4:** Opening stability, repacking, owning `[linear]` `some` packages, witness-escape / cross-package / stale-opening refusals.
5. **G5:** Indirect dispatch across CFG joins, native/Psi agreement, forged `P_OP_CALL_MACHINE` fault.
6. **G6:** Hermetic `const` evaluation (`fib`, `div_exact`), div-by-zero / reach / budget refusals.
7. **G7:** `|reflect|` selectors, `type_key`, `visit_runtime_fields`, bad-selector / visibility refusals.
8. **G8:** Dependent witness read-loans, lender-domain restoration, published write frames, refusals.
9. **G9:** Type-scoped constants, `[linear]` const refusal, `address_of` in `const` refusal.
10. **G10:** `address_of`, `align_of(slice)`, `code_layout`, inclusive `address::Bound`, and all 4 refusals.
