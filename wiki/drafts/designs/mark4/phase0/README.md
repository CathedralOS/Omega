# Mark IV Phase 0 — Production Reachability, Implementation Completeness and Architectural Ground Truth

> **Research checkpoint on `work/docs-mark4-rfc`. Do not merge.** `source-rust/` remained unchanged as the differential reference (pinned release binary from clean `origin/main` `8c6bed13ff4`). All claims below distinguish **static source inspection** from **demonstrated execution**.

## Executive Ground Truth

Phase 0 audited the Omega-written compiler (`source/application/` + `source/subsystems/compiler/`) starting from its actual production entry point (`source/application/product.omg` and `source/application/main.omg`), verified interface compatibility across all disconnected implementations, executed live positive/negative reproductions on both the Psi interpreter and native Windows x86-64, and ran three hands-on integration experiments on this research branch.

| Ground-Truth Metric | Measured Value | Evidence Basis |
| --- | ---: | --- |
| Total `source/subsystems/compiler/**` `build.omg` packages | **1,162** | Static traversal from `source/application/product.omg` |
| Transitively imported by `product.omg` | **22 (1.9%)** | Static `build.omg` dependency graph |
| Additional packages reached via relative `use` | **12 (1.0%)** | Static `use` closure from `main.omg` (317 `.omg` files, 232 in `compiler/`) |
| Completely unreachable compiler packages | **1,128 (97.1%)** | Neither imported nor reached by any `use` |
| Cataloged production stubs, false-success sites & silent truncations | **31** | Static source audit (`file:line` verified) |
| Live baseline defects reproduced on Psi + native x86-64 (Checkpoint 1) | **6 / 6** | Executed (`952b63fd7c6`, 170 files, 123.68 s) |
| Hands-on integration experiments passed on Psi + native x86-64 (Checkpoint 2) | **3 / 3** | Executed (`1bc60458de2`, 195 files, 64.43 s) |
| Baseline defects repaired on `origin/main` (`f9eac5c732d..94a300d04ce`) | **0 / 6** | `git diff` verified (`StreamParameter.elem_type` improved, all 6 defects remain) |

## Deliverables Index

| Deliverable | Path | Scope |
| --- | --- | --- |
| Production reachability matrix (9 categories) | [reachability_matrix.md](reachability_matrix.md) | 1,162 compiler packages, all CLI commands/flags, stages, passes, validators |
| Rust vs. Omega implementation coverage | [rust_vs_omega_coverage.md](rust_vs_omega_coverage.md) | All 18 Mark IV concerns across `source-rust/`, `source/subsystems/`, and live CLI |
| Interface compatibility matrix (5 categories) | [interface_compatibility.md](interface_compatibility.md) | 10 disconnected families, competing representations, and wiring friction |
| Stub and false-success inventory | [stub_and_false_success_inventory.md](stub_and_false_success_inventory.md) | All 31 verified stubs, fake-pass validators, no-op opts, error resets, truncations |
| Live reproductions & integration experiments | [live_reproductions_and_experiments.md](live_reproductions_and_experiments.md) | Checkpoint 1 (`952b63fd7c6`), Checkpoint 2 (`1bc60458de2`), and Rust ICE record |
| Architectural dependency graph | [dependency_graph.md](dependency_graph.md) | Live 33-package graph vs. unreachable Rust-mirror parallel pipeline |
| Ranked remediation plan (P0–P3) | [remediation_plan.md](remediation_plan.md) | Ordered repair sequence separating honesty fixes, wiring, and structural work |
| Interactive Phase 0 dashboard | [dashboard.html](dashboard.html) | Self-contained offline browser dashboard (filters, search, experiment data) |
| Executable regression & integration fixtures | [mark4_phase0_repro/](../../../../../source/subsystems/compiler/mark4_phase0_repro/build.omg) | `phase0_repro_test.omg` (6 tests) and `phase0_integration_test.omg` (3 tests) |

---

## Updated Independent Architectural Verdict

### 1. What Phase 0 Refuted (Including Our Own Prior Assumptions)

Our initial review concluded that Omega already had ~80% of the intended architecture implemented in `source/` and largely just needed to "wire in" disconnected 1:1 library modules. **Phase 0 refuted that optimistic wiring assumption on more than half of the disconnected surface:**

1. **The codebase is not "one compiler with a few loose wires" — it is two parallel compiler codebases in one tree.**
   - **Live production compiler (`34` reached packages, `232` `.omg` files):** A 2-pass flat-arena Mark III direct-lowering pipeline (`TokenStream -> ProgramArena -> re-lex -> TerminalMachine -> CheckState -> OutputBuffer`).
   - **Unreachable Rust-mirror subpackages (`1,128` packages):** Unit-tested 1:1 ports of `source-rust/`'s multi-tree, generational-handle (`(arena_index, generation)`), CSR-table, whole-program architecture — including **two mutually incompatible checker mirrors** (`06_lowered-program-to-checked-program/` where `REASON_UNSUPPORTED = 1u8` vs. `06_lowered-psi-to-checked-psi/verdict/` where `REASON_UNSUPPORTED = 0u8`).
2. **Only 3 disconnected seams admit minor interface adaptation — and even those carry real friction.**
   - **Experiment A (`build/settings/optimization_requests.omg`):** Integrated cleanly (+28/-5 lines) *only* because both sides already shared the exact same `catalog.omg` 1..=60 `u64` bitmask.
   - **Experiment B (`optimize_target_ir` + `admit_value_ranges` into `psi-to-native/driver/driver.omg`):** Integrated cleanly (+62/-33 lines, +~30.6 KiB reusable scratch) and changed emitted x86-64 machine code (`x * 8 -> x << 3`), *but* required `@mutable TerminalMachine` handoff, reordering stage `01_select/02` **before** `01_select/01` so `plan.selected` does not go stale, and eliminating fake `opt_applied = true` on summary-only helpers.
   - **Hidden downstream trap:** `psi_opt.omg::opt_pass_simd_fusion` matches `TerminalMachine` directly, yet its 5 fused sub-ops (`53, 54, 55, 131, 132`) fault in `{omega_interpreter}/psi_wire_exec.omg::do_simd_packed` even though Stage 06 and native emitters support them.
3. **Five major disconnected families require Representation Conversion or Structural Redesign, not wiring.**
   - `build/providers/acceptance.omg` + `build/evaluation/` (needs coroutine Build runtime, 32-byte schema digests, full consent payloads — CLI drops grant payloads to 7 scalars).
   - `psi-to-native/verification/published-objects/verify_published_objects.omg` (expects 15+ retained per-stage ABI/origin/encoding hashes that `psi-to-native` never constructs).
   - `omega run <file.psi>` unification onto `PSIART` v4 (`envelope.omg`/`module_catalog.omg` are live in `psi inspect`, while `omega run` decodes private `PsiModule`).
   - `bounded_proof.omg` (expects `[i64; 8]` affine chains & concrete binary64 bit chains vs. `CheckState`'s `SmInt` intervals and symbolic SSA floats).
   - `06_lowered-program-to-checked-program/`, `06_lowered-psi-to-checked-psi/` mirrors, `symbol-resolved-trees/`, `typed-trees/`, and `00_ingest/02` (generational-handle whole-program trees incompatible with direct-lowering `TerminalMachine`).
   - `arena_slab.omg`'s `ProgramView`/`TokenStreamView` are superseded prototypes (missing 95% of `ProgramArena` fields and using hash-only lookup) while `OutputView`/`ImageView` are already live — meaning `compiler_pipeline_architecture.md §8` Gap #1 needs updating.

### 2. Revised Verdict on Mark IV

- **Reject Mark IV as a new cross-stage evidence framework.** Adding a shared identity + edit-map architecture on top of two competing compiler implementations inside `source/` would create a **third** parallel layer without resolving the live/mirror split or the 31 production stubs.
- **Keep and expand Mark IV's three methodological contributions:**
  1. **Trustworthy measurement discipline (P0):** Never trust `opt_applied = true` or validator exit `0` without proving the transform/check actually executed on mutated inputs.
  2. **Three-way correctness separation:** *Obligation completeness* (independent derivation in Stage 06), *proof validity* (kernel/checker soundness), and *translation validation* (behavioral equivalence across optimizations — since Stage-06 re-checking alone cannot catch value-corrupting rewrites like `a +% 1 -> a +% 2`).
  3. **Adversarial independent-expectation testing (`IV-E`):** Run externally derived positive/negative and IR-mutation suites against **both** `source/` and `source-rust/` (Phase 0 also surfaced a live Rust reference panic in `guided.rs:1989`, confirming Rust must be treated as a control, not an infallible oracle).
- **Decide the `source/` two-codebase fork explicitly before any further porting:** Stop adding unreachable Rust-mirror micro-packages (`1,128` already exist with zero production reachability). Either converge new work directly onto the live Mark-III pipeline's representations (`ProgramArena`/`TerminalMachine`/`CheckState`, fixing its concrete defects and wiring compatible modules) or explicitly migrate one stage at a time with an immediate cutover that deletes the old stage on the same PR.

### 3. What Would Change This Verdict?

After completing P0 (eliminating all false-success stubs) and P1 (deciding the live-vs-mirror convergence path, fixing `psi_opt.omg` operand/borrow relocation, and closing Stage-06 independent obligation checks):
- Show a concrete recurring defect spanning **at least two distinct compiler boundaries** that cannot be enforced inside the owning stage without duplicating ≥50% of a shared correspondence/invalidation mechanism, **and**
- Measure its wall-time and peak-RSS overhead on `generics_heavy` and Stage-2 self-host against the repaired local baseline without weakening independent Stage-06 re-verification.

---

## Checkpoints on `work/docs-mark4-rfc`

| Checkpoint | Commit | Contents | Verification |
| --- | --- | --- | --- |
| Baseline RFC | `f9eac5c732d` | Original 9 Mark IV RFC docs (docs-only) | Remote verified |
| Checkpoint 1 | `952b63fd7c6` | Executable baseline reproduction package (`mark4_phase0_repro/`) | 6/6 passed on Psi + native Windows x86-64 (170 files, 123.68 s) |
| Checkpoint 2 | `1bc60458de2` | Hands-on integration experiments A, B, and C + integration tests | 3/3 passed on Psi + native Windows x86-64 (195 files, 64.43 s) |
| Checkpoint 3 | *(this commit)* | Complete Phase 0 deliverables + interactive dashboard | Docs + offline HTML verified |
