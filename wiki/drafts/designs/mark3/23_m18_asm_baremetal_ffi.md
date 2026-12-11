# M18 Engineering Blueprint — Inline Assembly, Bare-Metal & FFI / Foreign Ecosystem

**Governing Specs (11 files):** `language/assembly.md`, `build/hardware_materialization.md`, `build/interrupt_obligations.md`, `build/uefi_entry.md`, `build/foreign_bindings.md`, `build/foreign_storage.md`, `build/opaque_representations.md`, `build/private_callbacks.md`, `build/assumed_binding_contracts.md`, `build/external_roots.md`, `build/machine_state_evidence.md`.

## 1. Key Spec Requirements
1. **`assembly.md`:** Check `asm machine` and inline `asm [requires] [clobbers] [ensures] { ... }` against a closed catalog (reject unknown mnemonics, raw bytes, colon labels, implicit fall-through, deriver-only `iretq`/`sysret`). Require exact `clobbers` unions, parallel `registers` init, 0-byte `transition -> next`, MXCSR/FPCR restoration, and modeled `hlt` (`PSI_OUTCOME_HALTED`).
2. **`hardware_materialization.md`:** Split writers (unpublished) from installers (checked value + publication authority). `StaticInterruptTableValidation::validate` publishes `reaches none`, `crashes none`; keep `lidt` provider-only.
3. **`interrupt_obligations.md`:** Separate fatal (`-> Never`) and returning handlers. Require controller authority for `InterruptMaskControl::save_and_mask` (reject forged `CompilerIntrinsic`), linear `InterruptMaskGuard` / `InterruptAcknowledgement` (`Pending -> complete`), and `reaches <= MachineControl + PortIo`.
4. **`uefi_entry.md`:** Emit PE32+ `Subsystem = 10` (EFI Application), Microsoft x64 ABI, returning `UefiApplicationEntry` vs non-returning `ProgramStorageEntry` (bounded `GetMemoryMap`/`ExitBootServices` retry loop), disjoint `image`/`initial_storage`, 128 KiB stack.
5. **`foreign_bindings.md`:** Resolve `Build::bind_native` (`ForeignBinding` = `DllImport` | `Syscall`, `FunctionFieldBinding` via `|reflect|::parameter`/`|reflect|::field`). Reject retired `via` / `ExternalBinding`, check lifetime partitions, and wrap returning DLL/table calls (not syscalls) with MXCSR/FPCR save/restore.
6. **`foreign_storage.md`:** Keep `address` and `Ptr<Target>` inert (no deref/index), separate call-scoped from retained custody, and preserve untouched complement facts across `@write Target`.
7. **`opaque_representations.md`:** Select representations via `Build::select_representation::<Opaque, Conf>(builder)`. Reference-only opaques may stay `Unbound`; by-value use needs closed selection plus transitive `Inert` proof.
8. **`private_callbacks.md`:** Realize `native callback name from Selected` and `PrivateCallbackSlot<Record, Layout, Req>` with 1-to-1 thunks and acyclic synchronous `invokes`.
9. **`assumed_binding_contracts.md`:** Reject `Build::assume_binding_contract` and legacy v4 assumed-binding lock rows.
10. **`external_roots.md`:** Key roots by `(owning_machine, local_install_op)`, require an installed root for `Atomic::interruption_fence`, and check AP startup (`Admitted -> Invoked -> Started|Settled`).
11. **`machine_state_evidence.md`:** Enforce `actual_transitive_footprint <= permitted_transitive_use`, `actual_clobbers & unsaved_interrupted_state == 0`, and matching exit control/restored state.

## 2. Compiler Architecture (`source/` Mirror Layout)
- **Lexer (`source/subsystems/source/lexer.omg`):** Add `TOK_ASM`, `TOK_CLOBBERS`.
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** Add 22 `CHK_*` codes, `TYK_OPAQUE`, `TYK_PTR`, `FLAG_ASM_BODY`, `FLAG_OPAQUE_INERT`, and 4 `dirty`-gated SoA tables (`ForeignBindTable`, `OpaqueTable`, `CallbackTable`, `ExternalRootTable`, ~9.8 KiB).
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** Add 18 opcodes (`OP_ASM_BEGIN..OP_PTR_MARSHAL`) with 0 array bloat (`has_m18_ops: u8`).
- **Pass 1–3 (`source/subsystems/compiler/source-to-psi/`):** Add 0 bytes to `CfgStates` and 80 bytes to `CheckState` verifying asm, hardware materialization, interrupts, UEFI, FFI, opaques, callbacks, APs, and machine state.
- **Pass 4 (`source/subsystems/compiler/psi-to-native/`):** Emit x86-64/ARM64 asm (0-byte `transition`), FP-control wrappers on DLL/table calls, callback thunks, UEFI PE32+ (`Subsystem = 10`, zero `.idata`, `.reloc`), and state-plan checks.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Support `encoding.md` tags (`35, 36, 119, 121, 126, 133..137, 145, 146`), `PSI_OUTCOME_HALTED = 5`, leaf-allocated `PsiTargetEnv`, failing closed on unsupported native DLL/table/syscall ops.

## 3. Test Plan (`source/application/m18_test.omg`, 12 Positive/Negative Twin Groups)
- **G1–G2:** Checked `asm machine` CFG, 0-byte `transition`, exact clobbers, parallel `registers`, barriers, provenance, MXCSR restoration.
- **G3–G4:** Writer/installer split, interrupt validator, mask authority, linear ack custody, `reaches <= Bound`.
- **G5:** UEFI PE32+ returning app vs OS handoff, disjointness, 128 KiB stack.
- **G6–G7:** `ForeignBinding` / `FunctionFieldBinding`, retired `via` refusal, inert `Ptr<Target>`, `@write` custody.
- **G8–G10:** `Opaque` `Build::select_representation` / `Inert` proof, `PrivateCallbackSlot` / acyclic `invokes`, removed `Build::assume_binding_contract`.
- **G11–G12:** External roots, `interruption_fence`, AP lifecycle, state ceilings, `PSI_OUTCOME_HALTED`.
