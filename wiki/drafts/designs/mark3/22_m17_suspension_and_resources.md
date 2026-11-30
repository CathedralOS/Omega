# M17 Engineering Blueprint — Async Suspension Runtime & Advanced Resources

**Governing Specs (9 files):** `resources/suspension.md`, `build/task_runtime.md`, `resources/activation_storage.md`, `resources/typed_runs.md`, `resources/device_access.md`, `resources/content_custody.md`, `resources/bounded_growth.md`, `resources/bounded_input.md`, `resources/entry_stacks.md`.

## 1. Key Spec Requirements
1. **`suspension.md`:** Loans/restoration windows/device loans across `suspends` crossings; stable backing before address exposure; execution-context affinity & non-suspending critical sections; reject `carry(...)` / `Carry::`.
2. **`task_runtime.md`:** Static `TaskRuntime::start` / `try_start` with explicit runtime authority and `ActivationStorage::Fixed` vs `Split`; linear `Task<T>` lifecycle (`request_cancel`, `finish`); owned activations (`Prepare`, `StepFixed`/`StepSplit`, `Park`, `Resume`, tag `1` unassigned); cooperative cancellation safe points.
3. **`activation_storage.md`:** Bounded runtime-sized activation claims (`Established(claim)` / `Rejected`), WCSU bound composition, strict LIFO release order, activation-scoped linear custody.
4. **`typed_runs.md`:** Linear dense owned runs `Run<P, T>` (`Run::Live<P, T>`), exact cell geometry (including ZST count preservation), 5 sealed compiler ops (`init_cell`, `extract_cell`, `split`, `merge`, `relocate`).
5. **`device_access.md`:** External DMA loans (read/write/bidir) with confinement receipts; 5 distinct ordering roles (`Publication`, `CacheMaintenance`, `Notification`, `Completion`, `Acquisition`); publication invalidation on overlapping CPU write; non-erased ordering barriers.
6. **`content_custody.md`:** Owner-unique pure `Content<Owner, A>::project`, `IntervalSet<CoordinateSpace>` & `CountedQuantity<Unit>` algebras, `old(place)` & non-nested `separate(...)`, general n-to-m conservation frontier.
7. **`bounded_growth.md`:** Static `live_len <= capacity` proof for fixed-capacity carriers (`FixedVec<T, N>`), rejecting unconstrained symbolic products; borrowed slices capped at `0..live_len`.
8. **`bounded_input.md`:** `Console::read_line(@mutable [u8])` ZII-valid `LineReadResult` (`Invalid=0` never returned normally, `count <= dest.length`), greedy `0x0A` stopping, UTF-8 invalidation until re-validated.
9. **`entry_stacks.md`:** Multi-epoch external-entry stack composition (`Enter`/`Body`/`Exit`), `Nestable(max_depth >= 1)` (`Nestable(0)` rejects), `Masked`, overflow & WCSU limit checks.

## 2. Compiler Architecture (`source/` Mirror Layout)
- **`ProgramArena` (`source/subsystems/compiler/foundation/program.omg`):** 3 `dirty`-gated SoA tables (`ActivationPlanTable`, `ContentSchemaTable`, `EntryStackTable`, ~6.5 KiB total), `ProviderTable` task-runtime fields, 16 `CHK_*` codes.
- **`FlatIR` (`source/subsystems/compiler/foundation/flat_ir.omg`):** 16 opcodes (`OP_PARK..OP_CARRIER_GROW`), 6 single-byte fast-path gate flags (`has_suspend..has_bounded_growth`), compact 16-entry crossing table (~320 B).
- **Pass 1–3 (`source/subsystems/compiler/source-to-psi/`):** Zero bytes added to `CfgStates`! Compact M17 fields on `CheckState` (< 2.5 KiB, O(active) reset) verifying suspension loans/affinity, task plans, LIFO activation claims, `Run<P, T>` custody, DMA confinement & ordering roles, interval/quantity content conservation, bounded growth/input, and multi-epoch entry stacks.
- **Pass 4 (`source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`):** `Fixed`/`Split` activation frame lowering, LIFO stack claim reserve/release, O(1) `Run` split/merge descriptor math, real `sfence`/`mfence`/`lfence` & `dmb` barriers.
- **Interpreter (`source/subsystems/interpreter/psi_wire.omg`):** Canonical `encoding.md` tags `125..=130`, reject unassigned owned-activation tag `1`, `PSI_OUTCOME_PARKED = 4` (distinct from budget `PAUSED = 2`), leaf-allocated `PsiActivationPool`.

## 3. Test Plan (`source/application/omega/m17_test.omg`, Layer 10 — 10 Groups)
1. **G1:** Suspension loans, critical-section affinity, `carry(...)` refusal.
2. **G2:** `TaskRuntime::start`/`try_start` (`Fixed`/`Split`), authority & linear `Task<T>` refusals.
3. **G3:** Owned activations (`Prepare`/`Step`/`Park`/`Resume`), crossing/reply mismatch & tag `1` refusals.
4. **G4:** Bounded LIFO activation claims, WCSU addition, out-of-order & escape refusals.
5. **G5:** `Run<P, T>` init/split/merge/extract/ZST custody & OOB/non-adjacent/leak refusals.
6. **G6:** DMA external loans, ordering roles, publication invalidation & barriers.
7. **G7:** `Content<Owner, A>` `IntervalSet` & `CountedQuantity` conservation & non-owner/space/nested-`separate` refusals.
8. **G8:** `FixedVec<T, N>` bounded growth proofs & unbounded-product/spare-slice refusals.
9. **G9:** `Console::read_line` greedy stopping, `Invalid` refusal & UTF-8 invalidation.
10. **G10:** Multi-epoch `EntryStack` composition, `Nestable(0)` / missing `Body` / WCSU limit refusals.
