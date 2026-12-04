# M25 Engineering Blueprint — 6 Core Psi Optimization Passes, Static Deadlock Soundness, Full Interpreted `build.omg` Execution & Published-Object Verification

Diagnostic codes: `CHK_OPT_UNSUPPORTED..CHK_OBJ_ENTRY_OR_RELOC` (`182..=195`, continuing after M20's `181`).

## 1. The 6 Core Psi Optimization Passes (`source/subsystems/compiler/source-to-psi/psi_opt.omg`)
- Run passes in `b2f71900bb32a` order: (0) `ControlFlowCleanup`, (1) `SparseConditionalConstantPropagation`, (2) `CopyPropagation`, (3) `GlobalValueNumbering`, (4) `DeadPureScalarElimination`, (5) `ProofCheckElision`.
- Reject unimplemented passes (`StateSpecialization`, `RepresentationSpecialization`, `LoopInvariantScalarMotion`) with `CHK_OPT_UNSUPPORTED`.
- Enforce `Check(unopt) -> PreOptHistory -> PsiPasses -> Check(opt)` (`CHK_OPT_DEFECT` on recheck fail), identity on empty selection, `--disable-optimization` rollback, and protected proof/call values.

## 2. Static Deadlock Soundness Analysis (`check.omg` + `program.omg`)
- Add 0 bytes to `CfgStates`; gate ~1.2 KiB `DeadlockGraph` (`edge_adj: [u16; 16]`) behind `FlatIR.has_sync_ops: u8`.
- Reject lock-order self-loops (`CHK_DEADLOCK_SELF_LOOP`), multi-worker cycles (`CHK_DEADLOCK_LOCK_CYCLE`), resettable signals (`CHK_DEADLOCK_SIGNAL_RESET`), CFG-exact held-lock waits and adversarial fixed points (`CHK_DEADLOCK_HELD_WAIT`), callbacks with nonempty held-lock sets (`CHK_DEADLOCK_CALLBACK_UNPROVED`), and IRQ preemption (`CHK_DEADLOCK_IRQ_PREEMPT`).

## 3. Full Interpreted `build.omg` Execution (`cli.omg` + `psi_wire.omg`)
- Compile `build.omg` (Pass 1–3) into `PsiModule` and run it on `psi_wire.omg` with ticket-checked `BuildPlan` callbacks (`HOST_BUILD_* = 1001..=1009`: `product`, `dependency`, `dep_add`, `bind`, `bind_native`, `select_provider`, `service`, `test_group`, `opt_enable`) for helper machines and conditionals.

## 4. Lightweight Published-Object Verification (`source/subsystems/compiler/psi-to-native/obj_verify.omg`)
- Verify emitted images without allocation via `verify_pe64_image` (`0x8664`/`0xAA64`), `verify_elf64_image` (`62`/`183`), and `verify_macho64_image` (`arm64` + `LC_CODE_SIGNATURE` magic): check headers, non-overlapping sections/segments, W^X, entry offsets, and stub/reloc targets.

## 5. Test Suite (`source/application/m25_test.omg`, 12 Positive/Negative Twin Groups)
- G1–G3: 6 Psi passes, unsupported refusal, recheck defect, rollback, pre-opt history; G4–G7: lock cycles, resettable signals, held-lock waits, callback held sets, IRQ preemption; G8–G9: interpreted `build.omg` helpers, conditionals, forged tickets, budget faults; G10–G12: PE64, ELF64, Mach-O verifiers + tamper twins.
