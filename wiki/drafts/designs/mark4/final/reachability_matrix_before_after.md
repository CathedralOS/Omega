# Mark IV Reachability Matrix: Before vs. After Convergence

**Worktree:** `C:\Development\Omega\.agents\worktree\worker-92` (`work/docs-mark4-rfc`)  
**Audited Transitions:**
1. **Phase 0 Baseline:** `f9eac5c732d` (`wiki/drafts/designs/mark4/phase0/reachability_matrix.md`)
2. **Phase 1 Independent Audit:** `9d46a15a536` + untracked `mark4_adversarial_tests/` (`PHASE1_REACHABILITY_AUDIT.md`, verified via `reachability_audit.omg`)
3. **Post-Wave-1–2 Convergence:** `cfa113d07ad` (`PHASE2_REACHABILITY_AFTER.txt`)
4. **Live Wave 4 `worker-92` Check:** verified via read-only `git ls-files source` and single-level directory inspection (`2026-12-13`)

---

## 1. End-to-End Reconciliation (Phase 0 -> Phase 1 -> Post-Wave 4)

A read-only check in `worker-92` confirms exact 1:1 agreement between `PHASE2_REACHABILITY_AFTER.txt` (`cfa113d07ad`) and the live tracked repository state (`git ls-files source`):
- `git ls-files source/subsystems/compiler` $\rightarrow$ **`983` `.omg` files**, **`148` `build.omg` manifests** (exact match to `PHASE2_REACHABILITY_AFTER.txt:236-237`).
- `git ls-files source` (entire `source/` tree) $\rightarrow$ **`2,269` `.omg` files**, **`322` `build.omg` manifests**.
- **Untracked on-disk addition (`mark4_bench/`):** `2` additional `build.omg` manifests exist untracked on disk in `worker-92` (`source/subsystems/compiler/mark4_bench/build.omg` and `source/subsystems/compiler/mark4_bench/probe/build.omg`), bringing on-disk compiler `build.omg` count to `150` while tracked manifests remain **`148`**.

| Metric | Phase 0 (`f9eac5c732d`) | Phase 1 Live (`9d46a15a536` + Adv) | Post-Convergence (`cfa113d07ad` / `worker-92`) | Exact Delta (`Phase 1 -> Post`) |
| --- | ---: | ---: | ---: | --- |
| Tracked `source/subsystems/compiler/` `build.omg` packages | `1,162` | `1,174` | **`148`** | **`-1,026`** (`-87.4%`) |
| Tracked `source/subsystems/compiler/` `.omg` files | — | `5,176` | **`983`** | **`-4,193`** net (`4,204` deleted, `+11` net added) |
| Compiler packages imported by `product.omg` | `22` *(23 w/ Exp A)* | `23` | **`24`** | **`+1`** (`psi/artifact/authorization` wired) |
| Total transitive `build.omg` roots (`product.omg`) | `33` + `system` | `34` + `system` | **`35`** (`24` compiler + `11` external) | **`+1`** (`psi/artifact/authorization`) |
| Compiler packages reached via relative `use` (`main.omg`) | `12` | `12` | **`12`** | `0` (unchanged) |
| Unreachable from `main.omg` (`phase0_unreachable_from_main`) | `1,128` | `1,139` | **`112`** | **`-1,027`** |
| Reached **ONLY** via `product.omg` `self_tests/*.omg` | `0` pkgs | `0` pkgs (`3` files) | **`0` pkgs (`2` files)** | `x64_test_fixture.omg`, `arm64_test_fixture.omg` *(note: `bounded_proof.omg` also imported by `cli/build_checks.omg`)* |
| Reached **ONLY** via imported `build.omg --tests` | — | `2` pkgs (`221` files) | **`2` pkgs (`225` files)** | `psi/artifact/wire/{structural_place_wire, storage_operations}` |
| Completely unreachable (`completely_unreachable_safe_to_retire`) | — | `1,137` (`1,125` + `1` repro + `11` adv) | **`110`** (`98` non-Mark IV + `12` Mark IV) | **`-1,027`** (`1,026` deleted + `1` wired) |
| `prod_main_use_closure_files` | `317` | `317` | **`323`** | **`+6`** (`psi/artifact/authorization/*` + Wave 1–2 files) |
| `prod_unresolved_use_count` | `0` | `0` | **`0`** | **`0`** (zero broken imports) |
| `product_self_tests_use_closure_files` | — | `343` | **`346`** | `+3` |
| `subsystem_tests_use_closure_files` | — | `460` | **`469`** | `+9` |
| `overflow_error` | — | `0` | **`0`** | `0` |

---

## 2. Subsystem-by-Subsystem Before vs. After Table (All 25 Families)

Reconciled from `PHASE1_REACHABILITY_AUDIT.md §5` (Before) and `PHASE2_REACHABILITY_AFTER.txt:302-326` (After):

| Subsystem Family | Before (`Total = Imp + Rel + Tst + Unreach`) | After (`Total = Imp + Rel + Tst + Unreach`) | Deleted Pkgs | Post-Wave-4 Classification of Remaining Packages |
| --- | --- | --- | ---: | --- |
| `foundation` | `1 = 1 + 0 + 0 + 0` | `1 = 1 + 0 + 0 + 0` | `0` | **Retain** (`1` imported; `ProgramView`/`TokenStreamView` retired inside `arena_slab.omg`) |
| `math-kernel` | `1 = 1 + 0 + 0 + 0` | `1 = 1 + 0 + 0 + 0` | `0` | **Retain** (`1` imported) |
| `source-to-psi` (root) | `1 = 1 + 0 + 0 + 0` | `1 = 1 + 0 + 0 + 0` | `0` | **Retain** (`1` imported; houses flat `driver`, `00/01`, `02/05`, `03/06..08` stages) |
| `source-to-psi/compile_time_invocations` | `23 = 0 + 0 + 0 + 23` | `0 = 0 + 0 + 0 + 0` | `23` | **Retired** (`0` callers; `plan_eval.omg` + `integer_constants.omg` retained in root) |
| `source-to-psi/driver` | `28 = 0 + 0 + 0 + 28` | `0 = 0 + 0 + 0 + 0` | `28` | **Retired** (`0` callers; `driver/driver.omg` retained in root) |
| `source-to-psi/pipeline/00_ingest` | `58 = 0 + 1 + 0 + 57` | `28 = 0 + 1 + 0 + 27` | `30` | **Retain** `00/literals` (`1` `rel_main`); **`27` remaining unreachable** (`3` `00/*` + `24` `01/*`) classified **Retire** |
| `source-to-psi/pipeline/01_analyze` | `38 = 0 + 0 + 0 + 38` | `0 = 0 + 0 + 0 + 0` | `38` | **Retired** (resolution/typing fused into `index*.omg` + `lower*.omg`) |
| `source-to-psi/pipeline/02_lower` | `82 = 0 + 0 + 0 + 82` | `0 = 0 + 0 + 0 + 0` | `82` | **Retired** (all `34` flat `02_lower/05/*.omg` files kept in `source-to-psi` root) |
| `source-to-psi/pipeline/03_check` | `55 = 0 + 0 + 0 + 55` | `7 = 0 + 0 + 0 + 7` | `48` | `06_lowered-program` (`6`), `07_checked-program` (`11`), `06/*` (`31`) retired; of `7` remaining under `08/`, **`3` `Research-only`** (`build_companions`, `provider_supply`, `selection_questions`) & **`4` `Retire`** |
| `source-to-psi/representations` | `130 = 1 + 1 + 0 + 128` | `19 = 1 + 1 + 0 + 17` | `111` | **Retain** `custody` (`1` imp) + `prepared-source` (`1` `rel_main`); **`17` remaining `HandleKey` mirrors** classified **Retire** |
| `psi` | `356 = 10 + 9 + 2 + 335` | `23 = 11 + 9 + 2 + 1` | `333` | **Retain** `11` imported (+`authorization`), `9` `rel_main`, `2` `--tests` (`structural_place_wire`, `storage_operations`); **`1` remaining** (`psi/semantics/proofs/bounded`) classified **Integrate** |
| `build` | `54 = 5 + 0 + 0 + 49` | `49 = 5 + 0 + 0 + 44` | `5` | **Retain** `5` imported (`trees`, `anonymous-owner`, `build-declarations-and-library`, `planning`, `settings`); **`44` remaining** = **`22` `Integrate`** (`build/evaluation/*` `11`, `build/providers/*` `4`, `build/inputs` custody `7`) + **`22` `Retire`** (`build/inputs` dup `17`, `build/planning` dup `5`) |
| `facade` | `1 = 0 + 0 + 0 + 1` | `0 = 0 + 0 + 0 + 0` | `1` | **Retired** (CLI orchestrates `source-to-psi` + `psi-to-native` directly) |
| `psi-to-native` (root) | `1 = 1 + 0 + 0 + 0` | `1 = 1 + 0 + 0 + 0` | `0` | **Retain** (`1` imported) |
| `psi-to-native/driver` | `10 = 0 + 0 + 0 + 10` | `0 = 0 + 0 + 0 + 0` | `10` | **Retired** (`driver.omg` + `x64/arm64_test_fixture.omg` kept in root) |
| `psi-to-native/targets` | `12 = 1 + 0 + 0 + 11` | `1 = 1 + 0 + 0 + 0` | `11` | **Retain** `targets/target` (`1` imp); `11` mirror subpkgs retired |
| `psi-to-native/pipeline/00_admit` | `16 = 0 + 0 + 0 + 16` | `0 = 0 + 0 + 0 + 0` | `16` | **Retired** (stage `.omg` files kept in `psi-to-native` root) |
| `psi-to-native/pipeline/01_select` | `100 = 0 + 0 + 0 + 100` | `0 = 0 + 0 + 0 + 0` | `100` | **Retired** (`select.omg`, `opt.omg`, `aegraph_dp.omg` kept in `psi-to-native` root) |
| `psi-to-native/pipeline/02_allocate` | `30 = 0 + 0 + 0 + 30` | `0 = 0 + 0 + 0 + 0` | `30` | **Retired** (`frame.omg`, `ipra.omg`, `04/opt.omg` kept in `psi-to-native` root) |
| `psi-to-native/pipeline/03_emit` | `60 = 0 + 0 + 0 + 60` | `0 = 0 + 0 + 0 + 0` | `60` | **Retired** (`emit*.omg`, `obj_verify.omg`, `05/wasm/*.omg` kept in `psi-to-native` root) |
| `psi-to-native/representations` | `61 = 2 + 1 + 0 + 58` | `4 = 2 + 1 + 0 + 1` | `57` | **Retain** `jump_threading`, `selected-instructions/operations` (`2` imp), `operation-evidence` (`1` `rel_main`); **`1` remaining** (`operation-evidence/boundary-applications`) classified **Integrate** |
| `psi-to-native/verification` | `39 = 0 + 0 + 0 + 39` | `1 = 0 + 0 + 0 + 1` | `38` | `38` mirrors retired; **`1` remaining** (`verification/published-objects`) classified **Research-only** |
| `psi-to-native/wasm` | `5 = 0 + 0 + 0 + 5` | `0 = 0 + 0 + 0 + 0` | `5` | **Retired** (consolidated onto `03_emit/05/.../wasm/` + `cli/wasm_emit.omg`) |
| `mark4_phase0_repro` | `1 = 0 + 0 + 0 + 1` | `1 = 0 + 0 + 0 + 1` | `0` | **Research-only** (permanent Phase 0->Wave 4 regression suite) |
| `mark4_adversarial_tests` | `11 = 0 + 0 + 0 + 11` | `11 = 0 + 0 + 0 + 11` | `0` | **Research-only** (independent adversarial test suite + `cli_01..09`) |
| **TOTAL (Tracked)** | **`1,174 = 23 + 12 + 2 + 1,137`** | **`148 = 24 + 12 + 2 + 110`** | **`1,026`** | **`24` Imp + `12` Rel + `2` Tests + `12` M4 + `98` Rem (`70 Retire`, `24 Integrate`, `4 Research-only`)** |

---

## 3. Exact Active, Test-Only & Remaining Unreachable Inventories (`PHASE2_REACHABILITY_AFTER.txt`)

### 3.1 Production Closure (`24` Imported Compiler + `11` External = `35` `build.omg` Roots; `12` Rel-`use`)
- **24 Imported Compiler Packages (`product.omg`):**
  1. `build/inputs/anonymous-owner`
  2. `build/inputs/build-declarations-and-library`
  3. `build/inputs/trees`
  4. `build/planning`
  5. `build/settings`
  6. `foundation`
  7. `math-kernel`
  8. `psi`
  9. `psi/artifact/authorization` *(newly wired in `cfa113d07ad`)*
  10. `psi/artifact/callable-encoding`
  11. `psi/artifact/codec`
  12. `psi/artifact/declaration-encoding`
  13. `psi/artifact/optimization-selections`
  14. `psi/artifact/publication`
  15. `psi/artifact/wire`
  16. `psi/identities/applications`
  17. `psi/machines/effect-contracts`
  18. `psi/semantics/proofs/bounded/integer_bounds_and_open_terms`
  19. `psi-to-native`
  20. `psi-to-native/representations/machine-code/encoding-admission/jump_threading`
  21. `psi-to-native/representations/selected-instructions/operations`
  22. `psi-to-native/targets/target`
  23. `source-to-psi`
  24. `source-to-psi/representations/source-files/custody`
  *(Plus 11 external roots outside `compiler/`: `source/application`, `source/application/execution_policy`, `source/subsystems/source`, `source/subsystems/interpreter`, `source/subsystems/package-manager`, `source/foundation/{bignum,wire,source-text,record-storage}`, `source/library/system/targets/linux_x86_64/posix_loader`, and bundled `system`.)*
- **12 Relative-`use` Packages Reached from `main.omg`:**
  `source-to-psi/representations/prepared-source`, `source-to-psi/pipeline/00_ingest/00_source-bytes-to-token-stream/literals`, `psi-to-native/representations/operation-evidence`, `psi/semantics`, and `8` `psi/artifact/wire/*` subpackages (`block_wire`, `call_operations`, `external_provider_wire`, `service_schema_wire`, `structural_field_wire`, `structural_type_foundations`, `structural_type_wire`, `terminator_wire`).

### 3.2 Test-Only Packages & Files (`2` Packages, `2` `self_tests/` Files, `225` `--tests` Files)
- **2 `--tests`-Only Packages:** `psi/artifact/wire/structural_place_wire` and `psi/artifact/wire/storage_operations` (used by `psi/artifact/wire/build.omg` -> `structural_stores_test.omg` -> `structural_stores.omg`).
- **2 `product.omg` `self_tests/*.omg`-Only Files:** `psi-to-native/driver/x64_test_fixture.omg` and `psi-to-native/driver/arm64_test_fixture.omg` (`bounded_proof.omg` is now also imported in production by `cli/build_checks.omg:14`).
- **`225` `--tests`-Only `.omg` Files (`PHASE2_REACHABILITY_AFTER.txt:8-234`):** the `24` `build.omg` manifests + `201` unit-test and tested leaf modules inside already-imported packages (`foundation/*`, `psi/layouts/geometry/*`, `psi/sync-executable/*`, `source-to-psi/.../parallel_lex.omg`, `psi-to-native/.../ipra.omg`, `psi-to-native/.../wasm/*`, etc.).

### 3.3 Breakdown of the `98` Non-Mark IV Remaining Unreachable Packages
Per `capability_conservation_matrix.md §2`, the `98` non-Mark IV packages in `PHASE2_REACHABILITY_AFTER.txt` partition cleanly into:
- **`70` `Retire`:** `17` duplicate `build/inputs/*`, `5` duplicate `build/planning/*`, `27` nested `source-to-psi/pipeline/00_ingest/{00,01}/*` parser/lexer mirror subpackages, `4` duplicate `03_check/08/*` scaffolds (`build-requests`, `package_review`, `production_and_build`, `source_selections`), and `17` `HandleKey` `source-to-psi/representations/*` mirrors.
- **`24` `Integrate`:** `11` `build/evaluation/*` coroutine/authority/host packages, `4` `build/providers/*` packages (`acceptance.omg` 32-byte schema digests), `7` `build/inputs/*` runtime custody/launch schemas, `1` `psi/semantics/proofs/bounded` (parent of imported `integer_bounds_and_open_terms`), and `1` `psi-to-native/representations/operation-evidence/boundary-applications`.
- **`4` `Research-only`:** `3` `03_check/08/{build_companions, provider_supply, selection_questions}` and `1` `psi-to-native/verification/published-objects`.

---

## 4. Capability Conservation Summary

Cross-referencing `capability_conservation_matrix.md`:
1. **Zero Lost Production or Test Capabilities:** Every single one of the `1,026` deleted `build.omg` packages had `0` callers across `product.omg`, `main.omg`, `self_tests/*.omg`, all `24` imported `build.omg --tests` suites, and all `20` `source/application/tests/*.py` scripts. All active frontend, foundation, math-kernel, portable Psi, and native/Wasm backend modules (`03_emit/05/.../wasm/`) were preserved intact.
2. **Unwired Live-Tree Capabilities (Still Present in `worker-92`, Missing Production Callers):**
   - `00_admit/00/admit.omg:333` (`admit_fuse_counted_loops`, tested in `loop_fusion_test.omg`)
   - `01_select/01/auto_vectorize.omg:1550` (`auto_vectorize_counted_loops`, tested in `auto_vectorize_test.omg`)
   - `02_allocate/03/frame.omg:95` (`allocate_machine_body_with_ipra`, tested in `allocate_ipra_test.omg`)
   - `03_emit/05/post_alloc_sched.omg:665,1350` (`optimize_x64_region_spans`) and `pgo_layout.omg` (tested in `post_alloc_opt_test.omg` / `pgo_layout_test.omg`; `emit_arm64.omg` wires `post_alloc_sched`, `emit.omg` does not)
   - `03_check/06/bounded_proof.omg:1268` (`bp_verify_floor_only_overflow`, unwired)
   - `build/providers/acceptance.omg` + `build/evaluation/*` (`22` `Integrate` packages)
3. **Retired `0`-Caller Rust-Mirror Scaffolds Whose Target Capabilities Are Not Yet Implemented in Live `source/`:** Compile-time pure user calls (`compile_time_invocations/calls_execution/execution.omg`), `evaluation-receipts/accounting.omg`, `build/model/contracts.omg`, `build/build-time/receipts.omg`, Stage-06 quotient-law / collection / CPU obligations (`proofs/laws/judgment.omg`, `formation/clause_applications.omg`), full installation/provider admission (`verification/installation-admission/...`, `provider-correspondence/...`), and independent component package-review (`facade/compiler.omg`). All remain recoverable via exact `git show 9d46a15a536:<path>` coordinates recorded in `capability_conservation_matrix.md §3`.
