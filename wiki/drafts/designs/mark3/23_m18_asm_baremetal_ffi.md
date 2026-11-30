# M18 Engineering Blueprint — Inline Assembly, Bare-Metal & FFI / Foreign Ecosystem

**Governing Specs (11 files):** `language/assembly.md`, `build/hardware_materialization.md`, `build/interrupt_obligations.md`, `build/uefi_entry.md`, `build/foreign_bindings.md`, `build/foreign_storage.md`, `build/opaque_representations.md`, `build/private_callbacks.md`, `build/assumed_binding_contracts.md`, `build/external_roots.md`, `build/machine_state_evidence.md`.

## 1. Key Spec Requirements
1. **`assembly.md`:** Checked `asm machine` & inline `asm [requires] [clobbers] [ensures] { ... }`; closed instruction catalog (reject unknown mnemonics, raw bytes, colon labels, implicit fall-through, deriver-only `iretq`/`sysret`); exact `clobbers` union match; simultaneous `registers` init; 0-byte adjacent `transition -> next`; MXCSR/FPCR restoration before Omega resumes; modeled `hlt` (`PSI_OUTCOME_HALTED`).
2. **`hardware_materialization.md`:** Separate checked writer (unpublished) vs installer (consumer-validated value + independent publication authority); `StaticInterruptTableValidation::validate` publishes `reaches none`, `crashes none`; provider-only `lidt`.
3. **`interrupt_obligations.md`:** Fatal (`-> Never`) vs returning interrupt handlers; `InterruptMaskControl::save_and_mask` requires explicit controller authority (reject forged `CompilerIntrinsic`); linear `InterruptMaskGuard` & `InterruptAcknowledgement` (`Pending -> complete`); bounded abstract reach `reaches <= MachineControl + PortIo`.
4. **`uefi_entry.md`:** PE32+ `Subsystem = 10` (EFI Application), Microsoft x64 ABI, returning `UefiApplicationEntry` vs non-returning `ProgramStorageEntry` (`GetMemoryMap`/`ExitBootServices` bounded retry loop), disjoint `image`/`initial_storage`, 128 KiB stack profile.
5. **`foreign_bindings.md`:** Build-owned `Build::bind_native` (`ForeignBinding` = `DllImport` | `Syscall`, `FunctionFieldBinding` via `|reflect|::parameter`/`|reflect|::field`); reject retired `via` / `ExternalBinding`; canonical requirement lifetime partitions; MXCSR/FPCR save/restore envelope on returning DLL/table calls (omitted on direct syscalls).
6. **`foreign_storage.md`:** Inert `address` and `Ptr<T>` (no deref/index); call-scoped vs retained linear/lifetime custody; write-only `@write T` preserves untouched complement facts.
7. **`opaque_representations.md`:** `Build::select_representation::<Opaque, Conf>(builder)`; reference-only opaques may stay `Unbound`, by-value use requires closed selection + transitive `Inert` lifecycle proof.
8. **`private_callbacks.md`:** `native callback name from Selected` & cited `PrivateCallbackSlot<Record, Layout, Req>`; 1-to-1 thunk realization; acyclic direct synchronous `invokes`.
9. **`assumed_binding_contracts.md`:** Permanently reject `Build::assume_binding_contract` and legacy v4 assumed-binding lock rows.
10. **`external_roots.md`:** Unified root ledger keyed by `(owning_machine, local_install_op)`; `Atomic::interruption_fence` requires installed root; AP startup state machine (`Admitted -> Invoked -> Started|Settled`).
11. **`machine_state_evidence.md`:** Final-artifact invariants `actual_transitive_footprint <= permitted_transitive_use`, `actual_clobbers & unsaved_interrupted_state == 0`, and exit-control/restored-state match.

## 2. Compiler Architecture (`source/` Mirror Layout)
- **Lexer (`source/subsystems/source/lexer.omg`):** Add `TOK_ASM`, `TOK_CLOBBERS`.
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** 22 `CHK_*` codes, `TYK_OPAQUE`, `TYK_PTR`, `FLAG_ASM_BODY`, `FLAG_OPAQUE_INERT`, 4 `dirty`-gated SoA tables (`ForeignBindTable`, `OpaqueTable`, `CallbackTable`, `ExternalRootTable`, ~9.8 KiB total).
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** 18 opcodes (`OP_ASM_BEGIN..OP_PTR_MARSHAL`) with 0 array bloat (`has_m18_ops: u8`).
- **Pass 1–3 (`source/subsystems/compiler/source-to-psi/`):** Zero bytes added to `CfgStates`! 80 bytes of scalar/bitmask state on `CheckState` verifying all asm, hardware materialization, interrupt, UEFI, FFI, opaque, callback, AP, and machine-state invariants.
- **Pass 4 (`source/subsystems/compiler/psi-to-native/`):** Checked asm x86-64/ARM64 emission (0-byte `transition`), FP-control envelopes on DLL/table calls, private callback thunks, UEFI PE32+ (`Subsystem = 10`, zero `.idata`, `.reloc`), final-artifact state-plan check.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Canonical `encoding.md` tags (`35, 36, 119, 121, 126, 133..137, 145, 146`), `PSI_OUTCOME_HALTED = 5`, leaf-allocated `PsiTargetEnv`, fail-closed on unsupported native DLL/table/syscall.

## 3. Test Plan (`source/application/m18_test.omg`, 12 Positive/Negative Twin Groups)
- **G1–G2:** Checked `asm machine` CFG, 0-byte `transition`, clobbers exactness, parallel `registers`, barriers, memory provenance, MXCSR restoration.
- **G3–G4:** Hardware materialization writer/installer split, pure interrupt validator, mask controller authority, linear ack custody & `reaches <= Bound`.
- **G5:** UEFI PE32+ returning app vs OS handoff, disjointness, 128 KiB stack check.
- **G6–G7:** Build-owned `ForeignBinding` & `FunctionFieldBinding`, retired `via` refusal, inert `Ptr<T>` & `@write` custody.
- **G8–G10:** `Opaque` `Build::select_representation` & `Inert` proof, `PrivateCallbackSlot` & acyclic `invokes`, removed `Build::assume_binding_contract`.
- **G11–G12:** External roots, `interruption_fence`, AP lifecycle, machine-state evidence ceilings & Psi `PSI_OUTCOME_HALTED`.
