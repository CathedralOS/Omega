# Mark IV Phase 0 — Complete Production Reachability Matrix

**Verification boundary:** Static reachability was established by tracing `source/application/build.omg` -> `source/application/product.omg` -> every transitive `build.omg` dependency and every transitive `use`-imported `.omg` file from `source/application/main.omg` on `f9eac5c732d`. Items marked **Executed** were additionally exercised live on the Psi interpreter and native Windows x86-64 in Checkpoint 1 (`952b63fd7c6`) or Checkpoint 2 (`1bc60458de2`).

---

## 1. Transitive Package Reachability Summary (`source/application/product.omg`)

- **Transitive `build.omg` graph:** **33 local packages** (22 under `source/subsystems/compiler/`, 11 outside `compiler/`) + bundled `system`.
- **Transitive `use` closure from `main.omg`:** **317 `.omg` files** (0 unresolved `use` paths), of which **232** live under `source/subsystems/compiler/`.
- **Compiler package totals (`source/subsystems/compiler/**`):**
  - **22 / 1,162 (1.9%)** transitively imported via `build.omg`
  - **12 / 1,162 (1.0%)** reached via relative `use` from an enclosing imported package
  - **1,128 / 1,162 (97.1%)** completely unreachable from `source/application/main.omg`

### 1.1 The 22 Imported Compiler Packages
1. `build/inputs/anonymous-owner`
2. `build/inputs/build-declarations-and-library`
3. `build/inputs/trees`
4. `build/planning`
5. `foundation`
6. `math-kernel`
7. `psi`
8. `psi/artifact/callable-encoding`
9. `psi/artifact/codec`
10. `psi/artifact/declaration-encoding`
11. `psi/artifact/optimization-selections`
12. `psi/artifact/publication`
13. `psi/artifact/wire`
14. `psi/identities/applications`
15. `psi/machines/effect-contracts`
16. `psi/semantics/proofs/bounded/integer_bounds_and_open_terms`
17. `psi-to-native`
18. `psi-to-native/representations/machine-code/encoding-admission/jump_threading`
19. `psi-to-native/representations/selected-instructions/operations`
20. `psi-to-native/targets/target`
21. `source-to-psi`
22. `source-to-psi/representations/source-files/custody`

*(Checkpoint 2 Experiment A added a 23rd package on this research branch: `build/settings`.)*

### 1.2 The 1,140 Unimported Compiler Packages by Subsystem

| Subsystem / Phase | Unimported `build.omg` | Reached via relative `use` | Completely Unreachable | Primary Reason |
| --- | ---: | ---: | ---: | --- |
| `build/` | 50 | 0 | 50 | Rust-mirror Build runtime/authority/settings not wired to `product.omg` |
| `facade/` | 1 | 0 | 1 | Unused top-level compiler facade |
| `psi/` | 342 | 9 | 333 | 8 `wire/*` subdirs + `psi/semantics` root reached via relative `use`; 333 Rust-mirror packages unused |
| `source-to-psi/compile_time_invocations` & `driver` | 51 | 0 | 51 | Active `driver/driver.omg` reached via `source-to-psi` root; 51 mirror subpackages unused |
| `source-to-psi/pipeline/00_ingest` (`00`..`02`) | 58 | 1 | 57 | `00/literals` reached via relative `use`; `02_parsed-program-to-resolved-program` (30 pkgs) 0 files reached |
| `source-to-psi/pipeline/01_analyze` (`03`..`04`) | 38 | 0 | 38 | **0 files reached** (active frontend fuses resolve/type into `index*.omg`/`lower*.omg`) |
| `source-to-psi/pipeline/02_lower` (`05`) | 82 | 0 | 82 | Active `lower*.omg` reached via `source-to-psi` root; 82 mirror subpackages unused |
| `source-to-psi/pipeline/03_check` (`06`..`08`) | 55 | 0 | 55 | Active `check*.omg`/`psi_opt.omg`/`publish.omg` reached via root; `06_lowered-program-to-checked-program` (6) & `07_checked-program-to-psi` (11) 0 files reached |
| `source-to-psi/representations` | 129 | 1 | 128 | `prepared-source/` reached via relative `use`; `symbol-resolved-trees/` & `typed-trees/` unused |
| `psi-to-native/driver` & `targets` | 21 | 0 | 21 | Active `driver/driver.omg` & `targets/target` reached; 21 subpackages unused |
| `psi-to-native/pipeline/00_admit`..`03_emit` | 206 | 0 | 206 | Active Mark-III stages reached via `psi-to-native` root; Rust-parity `00_admitted..04_bound-framed` (201 pkgs) 0 files reached; 2 test pkgs |
| `psi-to-native/representations` | 59 | 1 | 58 | `operation-evidence/` reached via relative `use`; 58 mirror pkgs unused |
| `psi-to-native/verification` & `wasm` | 44 | 0 | 44 | **0 files reached** (active Wasm emitter is `cli/wasm_emit.omg`; `verify_published_objects.omg` test-only) |
| **TOTAL** | **1,140** | **12** | **1,128** | |

---

## 2. CLI Commands & Execution Routes (9-Category Classification)

| Command / Execution Route | Production Trace (`file:line`) | Classification | Verification | Key Caveat |
| --- | --- | --- | --- | --- |
| `omega --version` / `-V` | `command_spec.omg:1435` -> `live_runner.omg:1458` | **Reachable and fully implemented** | Static | Prints `omega 0.1.0` |
| `omega --help` / `-h` | `command_spec.omg:1430` -> `live_runner.omg:1376` | **Reachable and partially implemented** | Static | Advertises stubbed/misdescribed flags (`--floor-only`, `--compare-tests`, `--validator`) |
| `omega check <path>` (in-memory & streaming) | `live_runner.omg:442` -> `live_runner_policy.omg:1600` / `live_runner_stream.omg:1376` | **Reachable and partially implemented** | Static + Executed (partial) | Layout error resets (`project_loader.omg:1166`, `project_loader_stream.omg:2060`); `discover_uses` 8 KiB cap; streaming forces `floor_only = false` |
| `omega build <path>` (6 hosted targets, in-memory) | `live_runner.omg:442` -> `live_runner_policy.omg:2284` -> `standalone.omg:4181` -> `dispatch_img:2574` | **Reachable and partially implemented** | Static + Executed (driver) | Stage 02/04 no-op opts; validator bits 1–5 false-pass; default target hardcoded `TGT_WINDOWS_X86_64` |
| `omega build <path>` (streaming large projects) | `live_runner_stream.omg:1376` -> `emit_stream_*_leaf` -> `link_build:1029` | **Reachable and partially implemented** | Static | Ignores `--validator`, `--verify`, `--floor-only`; `emit_body_with_plan` hardcodes `disable_opt = false`; disables Psi opt when `block_count >= 256` |
| `omega build --emit-psi <path>` | `live_runner_policy.omg:2892` / `live_runner_stream.omg:800` | **Reachable and partially implemented** | Static | Canonical `PSIART` v4 scalar-only; non-scalar falls back to private interpreter format |
| `omega build --target wasm32_*/wasm64_*/uefi_x86_64` | `target_names.omg:55` -> `standalone.omg:3586` -> `live_runner_policy.omg:2370, 2586` | **Reachable and stubbed** | Static | Runs ARM64 fixup patcher on non-x86, then `dispatch_img` fails `"unsupported target"` |
| `omega build --tests` / `omega run --tests` | `live_registered_tests.omg:1375` -> `run_psi_tests:1456` | **Reachable and partially implemented** | Static | Psi tests only; refuses fixture adapters (exit 2); 4 KiB stdout/stderr cap |
| `omega build --compare-tests` | `live_registered_tests.omg:1390, 1422-1429` | **Reachable and stubbed** | Static | Unconditionally exits 2 (`native test execution unavailable`) |
| `omega run <path.omg>` | `live_runner_policy.omg:2038` -> `psi_wire::run_psi_module_hosted:2255` | **Reachable and partially implemented** | Static | Ignores `--floor-only`, `--verify`, network & program-path flags |
| `omega run <artifact.psi>` | `live_runner.omg:1270` -> `live_runner_stream.omg:765` -> `psi_wire::decode_psi_module:855` | **Reachable and partially implemented** | Static | Bypasses `PSIART` v4 and `authorization.omg`; raw-file BLAKE3 + legacy private format |
| `omega psi inspect --artifact <file>` | `live_runner_policy.omg:2833` -> `saved_psi_inspection.omg:68` -> `scalar_inspection.omg:48` | **Reachable and partially implemented** | Static | Uses real `envelope`/`module_catalog`/`operation_evidence`, but refuses non-scalar, debug, and `seal_count != 0` |
| `omega source format [--check]` | `source_format_cmd.omg:1093` | **Reachable and partially implemented** | Static | Round-trip verified formatter; 64 KiB input / 80 KiB output / `FMT_MAX_FILES` clamp |
| `omega source rewrite` | `command_spec.omg:1516` | **Reachable and stubbed** | Static | Always exits 64 (`EXIT_USAGE`); `cli_source_rewrite` unreachable |
| `omega packages audit [--details]` | `live_runner_helpers.omg:2508-2625` | **Reachable and incorrectly reporting success** | Static | Never walks directory; fabricates 1-entry `"build.omg"` `SnapTree` and passes zeros to `pm_live_audit_details` |
| `omega packages acquire/review/update/inspect` | `live_runner_helpers.omg:2660-3752` | **Reachable and partially implemented** | Static | Local manifest/lockfile policy only; no network transport |
| `omega test` / `omega fmt` / `omega doc` | `command_spec.omg:1456` -> `live_runner.omg:1462` | **Reachable and stubbed** | Static | Accepted by parser, then rejected with exit 64 |
| Stdin REPL (`argc < 2`) | `main.omg:72` -> `live_runner.omg:204` | **Reachable and partially implemented** | Static | `handle_build` hardcodes Windows x86-64 PE64; `cli_run_source_psi` forces Psi opts off |
| `cli_run_psi_batch` & `compare_native_psi_test` | `command_spec.omg:2130`, `standalone.omg:4617` | **Implemented but unreachable** | Static | Zero live CLI callers |

---

## 3. Compiler Stages (Frontend & Backend)

| Pipeline Stage | Entry Point / Package | Classification | Verification |
| --- | --- | --- | --- |
| Frontend `00_ingest/00` (Lexer) | `lexer.omg::lex_slice` | **Reachable and fully implemented** | Static |
| Frontend `00_ingest/01` (Indexer/Headers) | `index*.omg::scan_file` / `index_batch` | **Reachable and partially implemented** | Static + Executed (`repro6`) |
| Frontend `00_ingest/02` (Resolved trees) | 30 `build.omg` packages | **Implemented but unreachable** | Static |
| Frontend `01_analyze/03` (Typed trees) | 19 `build.omg` packages | **Implemented but unreachable** | Static |
| Frontend `01_analyze/04` (Prepared trees) | 19 `build.omg` packages | **Implemented but unreachable** | Static |
| Frontend `02_lower/05` (Direct lowerer) | `lower*.omg::lower_machine` (82 mirror subpkgs unused) | **Reachable and fully implemented** | Static |
| Frontend `03_check/06` (Live checker) | `check*.omg::check_machine_prov` | **Reachable and partially implemented** | Static + Executed (`repro5`) |
| Frontend `03_check/06_lowered-program-to-checked-program` | 6 `build.omg` packages | **Superseded or redundant** | Static (conflicts with `06_lowered-psi-to-checked-psi/verdict/`) |
| Frontend `03_check/07_checked-psi-to-checked-psi` | `psi_opt.omg::optimize_checked_ir` | **Reachable and partially implemented** | Static + Executed (`repro3`, `repro4`) |
| Frontend `03_check/07_checked-program-to-psi` | 11 `build.omg` packages | **Implemented but unreachable** | Static |
| Frontend `03_check/08_checked-psi-to-published-psi` | `publish.omg` + `canonical_module.omg` | **Reachable and partially implemented** | Static (scalar-only canonical `PSIART` v4) |
| Backend `00_admit/00_published-psi-to-target-program` | `admit.omg::admit_target_program` | **Reachable and partially implemented** | Static + Executed (`repro2`, `int2`) |
| Backend `00_admit/00_admitted-native-inputs..` | 15 `build.omg` packages | **Implemented but unreachable** | Static |
| Backend `01_select/01_target-program-to-target-operations` | `select.omg::select_target_operations` | **Reachable and partially implemented** | Static + Executed (`int2`) |
| Backend `01_select/01_abstract-operations..` | 59 `build.omg` packages | **Implemented but unreachable** | Static |
| Backend `01_select/02_target-operations-to-target-operations` | `opt.omg::optimize_target_operations` (live) vs. `optimize_target_ir` (unreachable on baseline) | **Reachable and incorrectly reporting success** (baseline) -> **Executed in Experiment B** | Executed (`repro2`, `int2`) |
| Backend `01_select/02_selected-instructions..` | 38 `build.omg` packages | **Implemented but unreachable** | Static |
| Backend `02_allocate/03_target-operations-to-machine-program` | `frame.omg::allocate_machine_body` (IPRA siblings unreachable) | **Reachable and partially implemented** | Static + Executed (`int2`) |
| Backend `02_allocate/03_selected-instructions..` | 30 `build.omg` packages | **Implemented but unreachable** | Static |
| Backend `02_allocate/04_machine-program-to-machine-program` | `opt.omg::optimize_machine_body` | **Reachable and incorrectly reporting success** (baseline) -> **Replaced/honest in Experiment B** | Executed (`repro2`, `int2`) |
| Backend `03_emit/05_machine-program-to-verified-image` | `emit.omg`, `emit_arm64.omg`, `elf64.omg`, `pe64.omg`, `macho64_arm64.omg` | **Reachable and partially implemented** | Static + Executed (`repro1`, `int2`) |
| Backend `03_emit/04_bound-framed-machine-to-image` | 59 `build.omg` packages | **Implemented but unreachable** | Static |
| Backend `verification/` (39 pkgs) & `wasm/` (5 pkgs) | 44 `build.omg` packages | **Implemented but unreachable** | Static |

---

## 4. Optimization Passes & Validators

| Optimization / Validator | Location | Classification (Baseline `f9eac5c732d`) | Verification |
| --- | --- | --- | --- |
| Psi Core 6 + LICM (`OPT_CFG_CLEANUP`..`OPT_LICM`) | `psi_opt.omg` | **Reachable and partially implemented** (GVN `OP_FFMA` & LICM `field_borrows` bugs; skipped `>= 256` blocks) | Executed (`repro3`, `repro4`) |
| `OPT_STATE_SPECIALIZATION` & `OPT_REPR_SPECIALIZATION` | `psi_opt.omg:47-48` | **Missing** (explicitly refused `CHK_OPT_UNSUPPORTED`) | Static |
| `opt_pass_simd_fusion` & `opt_pass_inline_leaf_call` | `psi_opt.omg:2690, 2907` | **Implemented but unreachable** (also interpreter-trapped for SIMD) | Static |
| `OPT_UNSIGNED_POWER_OF_TWO_REMAINDER_MASK`, `OPT_X86_ELIDE_FALLTHROUGH_JUMPS`, `OPT_X86_THREAD_DIRECT_BRANCHES` | `emit.omg`, `emit_arm64.omg` | **Reachable and fully implemented** | Static |
| `OPT_SELECTED_ACYCLIC_CALL_INLINING` (57) & `OPT_SELECTED_PACKED_VECTOR_PROMOTION` (58) | `optimization_selection.omg:78` | **Reachable and incorrectly reporting success** (accepted, 0 backend code) | Static |
| `OPT_X86_SCALED_INDEXED_LOAD` (56) | `optimization_selection.omg:66` | **Missing** (rejected on ARM64, 0 x86-64 code) | Static |
| `optimize_target_operations` & `optimize_machine_body` | `01_select/02/opt.omg`, `02_allocate/04/opt.omg` | **Reachable and incorrectly reporting success** (`opt_applied = true` no-ops) | Executed (`repro2`) |
| `optimize_target_ir`, `admit_fuse_counted_loops`, `auto_vectorize_counted_loops`, `allocate_machine_body_with_ipra`, `schedule_x86_64_spans` | `psi-to-native/pipeline/` | **Implemented but unreachable** | Executed (`repro2`, `int2`) |
| `optimize_a64_block_in_buffer` | `emit_arm64.omg:5636` | **Reachable and partially implemented** (runs unconditionally, ignores `--no-opt`) | Static |
| `VAL_PUBLISHED_OBJECT` (bit 0) | `obj_verify.omg:1352` | **Reachable and partially implemented** (ignored in streaming `build`) | Executed (`repro1`, `int3`) |
| `VAL_INSTALLATION_ADMISSION` (1), `VAL_PROVIDER_ADMISSION` (2), `VAL_PROVIDER_CORRESPONDENCE` (3) | `obj_verify.omg:1357` (live) vs. `run_backend_validators_full:1361` (unreachable) | **Reachable and incorrectly reporting success** (falls through to `_ -> CHK_OK` on 0 bytes!) | Executed (`repro1`, `int3`) |
| `VAL_TARGET_OP_CORRESPONDENCE` (4), `VAL_FIXED_FRAME_CORRESPONDENCE` (5) | `obj_verify.omg:1352, 1402` | **Reachable and incorrectly reporting success** (aliases to container header check; real correspondence validators **Missing**) | Executed (`repro1`, `int3`) |
| Self-test suites (`source/application/self_tests/`, `psi-to-native/pipeline/*/tests/`) | Test harnesses | **Test-only by design** | Executed (`select_parity_test`, `build_settings_test`, `mark4_phase0_repro`) |
| `omega build` / `omega run` unresolved native parity (`--compare-tests` hosted runner) | `live_registered_tests.omg:1447` | **Unresolved** (requires native child-process test runner design) | Static |
