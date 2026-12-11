# M17 Engineering Blueprint — Async Suspension Runtime & Advanced Resources

**Governing Specs (9 files):** `resources/suspension.md`, `build/task_runtime.md`, `resources/activation_storage.md`, `resources/typed_runs.md`, `resources/device_access.md`, `resources/content_custody.md`, `resources/bounded_growth.md`, `resources/bounded_input.md`, `resources/entry_stacks.md`.

## 1. Key Spec Requirements
1. **`suspension.md`:** Track loans, restoration windows, and device loans across `suspends` points. Require stable backing before taking addresses, enforce affinity and non-suspending critical sections, and reject `carry(...)` / `Carry::`.
2. **`task_runtime.md`:** Start tasks via `TaskRuntime::start` / `try_start` with runtime authority and `ActivationStorage::Fixed` or `Split`. Enforce linear `Task<Output>` lifecycles (`request_cancel`, `finish`), owned activations (`Prepare`, `StepFixed`/`StepSplit`, `Park`, `Resume`; reject unassigned tag `1`), and cooperative cancellation points.
3. **`activation_storage.md`:** Support bounded runtime-sized claims (`Established(claim)` / `Rejected`), WCSU composition, strict LIFO release, and activation-scoped linear custody.
4. **`typed_runs.md`:** Provide dense linear runs `Run<Provider, Element>` (`Run::Live<Provider, Element>`) with exact cell geometry (keeping ZST counts) and 5 sealed ops (`init_cell`, `extract_cell`, `split`, `merge`, `relocate`).
5. **`device_access.md`:** Track read/write/bidir DMA loans with confinement receipts and 5 ordering roles (`Publication`, `CacheMaintenance`, `Notification`, `Completion`, `Acquisition`); invalidate publication on overlapping CPU writes; keep ordering barriers intact.
6. **`content_custody.md`:** Check owner-unique pure `Content<Owner, Algebra>::project`, `IntervalSet<CoordinateSpace>` / `CountedQuantity<Unit>` algebras, `old(place)`, non-nested `separate(...)`, and n-to-m conservation.
7. **`bounded_growth.md`:** Prove `live_len <= capacity` statically for fixed containers (`FixedVec<Element, CAPACITY>`), rejecting unconstrained symbolic products and capping borrowed slices at `0..live_len`.
8. **`bounded_input.md`:** `Console::read_line(@mutable [u8])` returns ZII-valid `LineReadResult` (`Invalid=0` never returned normally, `count <= dest.length`), stops at `0x0A`, and invalidates UTF-8 until rechecked.
9. **`entry_stacks.md`:** Compose multi-epoch entry stacks (`Enter`/`Body`/`Exit`), requiring `Nestable(max_depth >= 1)` (reject `Nestable(0)`), `Masked`, and overflow/WCSU checks.

## 2. Compiler Architecture (`source/` Mirror Layout)
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** Add 3 `dirty`-gated SoA tables (`ActivationPlanTable`, `ContentSchemaTable`, `EntryStackTable`, ~6.5 KiB), `ProviderTable` task-runtime fields, and 16 `CHK_*` codes.
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** Add 16 opcodes (`OP_PARK..OP_CARRIER_GROW`), 6 gate flags (`has_suspend..has_bounded_growth`), and a 16-entry crossing table (~320 B).
- **Pass 1–3 (`source/subsystems/compiler/source-to-psi/`):** Add 0 bytes to `CfgStates` and < 2.5 KiB (O(active) reset) to `CheckState` to verify suspension loans/affinity, task plans, LIFO claims, `Run<Provider, Element>` custody, DMA roles, content conservation, bounded growth/input, and entry stacks.
- **Pass 4 (`source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`):** Lower `Fixed`/`Split` frames, LIFO claim reserve/release, O(1) `Run` split/merge math, and `sfence`/`mfence`/`lfence` / `dmb` barriers.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Support `encoding.md` tags `125..=130`, reject tag `1`, separate `PSI_OUTCOME_PARKED = 4` from `PAUSED = 2`, and leaf-allocate `PsiActivationPool`.

## 3. Test Plan (`source/application/omega/m17_test.omg`, Layer 10 — 10 Groups)
1. **G1:** Suspension loans, critical-section affinity, `carry(...)` refusal.
2. **G2:** `TaskRuntime::start`/`try_start` (`Fixed`/`Split`), authority and linear `Task<Output>` refusals.
3. **G3:** Owned activations (`Prepare`/`Step`/`Park`/`Resume`), crossing/reply mismatch and tag `1` refusals.
4. **G4:** LIFO activation claims, WCSU addition, out-of-order and escape refusals.
5. **G5:** `Run<Provider, Element>` init/split/merge/extract/ZST custody and OOB/non-adjacent/leak refusals.
6. **G6:** DMA loans, ordering roles, publication invalidation, barriers.
7. **G7:** `Content<Owner, Algebra>` `IntervalSet`/`CountedQuantity` conservation and non-owner/space/nested-`separate` refusals.
8. **G8:** `FixedVec<Element, CAPACITY>` bounded growth proofs and unbounded-product/spare-slice refusals.
9. **G9:** `Console::read_line` greedy stop, `Invalid` refusal, UTF-8 invalidation.
10. **G10:** Multi-epoch `EntryStack` composition; `Nestable(0)` / missing `Body` / WCSU refusals.
