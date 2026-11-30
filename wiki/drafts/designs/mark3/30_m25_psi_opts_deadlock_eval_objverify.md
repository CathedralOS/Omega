# M25 Engineering Blueprint — 6 Core Psi Optimization Passes, Static Deadlock Soundness, Full Interpreted `build.omg` Execution & Published-Object Verification

Diagnostic codes: `CHK_OPT_UNSUPPORTED..CHK_OBJ_ENTRY_OR_RELOC` (`182..=195`, continuing after M20's `181`).

## 1. The 6 Core Psi Optimization Passes (`source/subsystems/compiler/source-to-psi/psi_opt.omg`)
- Exact canonical order matching `b2f71900bb32a`: (0) `ControlFlowCleanup`, (1) `SparseConditionalConstantPropagation`, (2) `CopyPropagation`, (3) `GlobalValueNumbering`, (4) `DeadPureScalarElimination`, (5) `ProofCheckElision`.
- Refuse unimplemented rules (`StateSpecialization`, `RepresentationSpecialization`, `LoopInvariantScalarMotion`) with `CHK_OPT_UNSUPPORTED`.
- Preserve `Check(unopt) -> PreOptHistory -> PsiPasses -> Check(opt)` (`CHK_OPT_DEFECT` on recheck fail), literal identity on empty selection, `--disable-optimization` rollback, and protected proof/call values.

## 2. Static Deadlock Soundness Analysis (`check.omg` + `program.omg`)
- 0 bytes added to `CfgStates`; compact ~1.2 KiB `DeadlockGraph` (`edge_adj: [u16; 16]`) gated by `FlatIR.has_sync_ops: u8`.
- Lock-order self-loops (`CHK_DEADLOCK_SELF_LOOP`) & multi-worker cycles (`CHK_DEADLOCK_LOCK_CYCLE`), resettable completion signals (`CHK_DEADLOCK_SIGNAL_RESET`), CFG-exact held-lock waits & scheduler-adversarial fixed point (`CHK_DEADLOCK_HELD_WAIT`), runtime callbacks under empty held-lock sets (`CHK_DEADLOCK_CALLBACK_UNPROVED`), and interrupt preemption (`CHK_DEADLOCK_IRQ_PREEMPT`).

## 3. Full Interpreted `build.omg` Execution (`cli.omg` + `psi_wire.omg`)
- Compile `build.omg` (Pass 1–3) into `PsiModule` and execute on `psi_wire.omg` with activation-ticket-checked `BuildPlan` host callbacks (`HOST_BUILD_* = 1001..=1009`: `product`, `dependency`, `dep_add`, `bind`, `bind_native`, `select_provider`, `service`, `test_group`, `opt_enable`), enabling arbitrary helper machines and conditionals in `build.omg`.

## 4. Lightweight Published-Object Verification (`source/subsystems/compiler/psi-to-native/obj_verify.omg`)
- Zero-allocation byte-slice verifiers `verify_pe64_image` (`0x8664`/`0xAA64`), `verify_elf64_image` (`62`/`183`), and `verify_macho64_image` (`arm64` + `LC_CODE_SIGNATURE` magic): checks headers, section/segment non-overlap, W^X, entry RVA/vaddr/offset, and stub/reloc targets before release.

## 5. Test Suite (`source/application/m25_test.omg`, 12 Positive/Negative Twin Groups)
- G1–G3: all 6 Psi opt passes, unsupported pass refusal, recheck defect, rollback & pre-opt history; G4–G7: lock cycles, resettable signals, CFG-exact held-lock waits, empty-held-set callbacks, IRQ preemption; G8–G9: interpreted `build.omg` with helpers/conditionals/forged-ticket/budget-fault; G10–G12: PE64, ELF64, and Mach-O published-object verification + tamper negative twins.
