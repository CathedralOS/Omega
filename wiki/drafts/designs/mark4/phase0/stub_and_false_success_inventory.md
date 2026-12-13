# Mark IV Phase 0 — Stub and False-Success Inventory

All 31 entries below were statically verified in `source/` at pinned baseline `f9eac5c732d` (and confirmed unfixed on `origin/main` `94a300d04ce`). Entries marked **Reproduced** were live-executed in Checkpoint 1 (`952b63fd7c6`); entries marked **Fixed on branch** were repaired in Checkpoint 2 (`1bc60458de2`).

---

## A. Validators Reporting PASS Without Running Their Check (4)

| ID | File:Line & Function | Claimed Behavior | Observed Reality | Status |
| --- | --- | --- | --- | --- |
| **S-01** | `psi-to-native/.../obj_verify.omg:1346-1359` (`run_backend_validators`) | Validates `VAL_INSTALLATION_ADMISSION` (1), `VAL_PROVIDER_ADMISSION` (2), `VAL_PROVIDER_CORRESPONDENCE` (3) | Falls through to `_ -> CHK_OK` without running any check — passes on empty 0-byte input | **Reproduced (`repro1`) · Fixed on branch (`int3`)** |
| **S-02** | `psi-to-native/.../obj_verify.omg:1352, 1402-1408` (`run_backend_validators` & `_full`) | Validates `VAL_TARGET_OP_CORRESPONDENCE` (4) & `VAL_FIXED_FRAME_CORRESPONDENCE` (5) | Aliases both bits into `obj_bits`/`obj_req`, runs container header check only, marks correspondence PASSED | **Reproduced (`repro1`) · Fixed on branch (`int3`)** |
| **S-03** | `cli/live_runner_stream.omg:1029-1133` (`link_build`) & `live_runner_policy.omg:3932-4179` | Honors `--validator` / `--every-validator` in streaming builds | Never reads `plan.validator_mask`; exits 0 with zero validators executed | Static verified · Open |
| **S-04** | `cli/live_runner.omg:488-496, 893-914` (`run_post_verify`) | Post-build `--verify` | Silently skipped in streaming `build`, `check`, `run`; non-streaming `build` only re-runs source check, not native artifact verification | Static verified · Open |

## B. Optimizers Reporting `opt_applied = true` or Accepting Unimplemented Rules (5)

| ID | File:Line & Function | Claimed Behavior | Observed Reality | Status |
| --- | --- | --- | --- | --- |
| **S-05** | `psi-to-native/.../01_select/02/opt.omg:22-44` (`optimize_target_operations`) | Runs stage-02 target-op optimization | Pure summary copy setting `opt_applied: !disable_opt` (`true`) without touching `TerminalMachine` | **Reproduced (`repro2`) · Fixed on branch (`int2`)** |
| **S-06** | `psi-to-native/.../02_allocate/04/opt.omg:9-30` (`optimize_machine_body`) | Runs stage-04 post-alloc machine optimization | Pure summary copy setting `opt_applied: !disable_opt` (`true`) without receiving IR or plan | **Reproduced (`repro2`) · Fixed on branch (`int2`)** |
| **S-07** | `cli/optimization_selection.omg:78` (`supported`) | Advertises `OPT_PHASE_MASK_PRE_ALLOCATION`, `OPT_PHASE_MASK_TARGET_OPERATIONS`, `OPT_SELECTED_ACYCLIC_CALL_INLINING`, `OPT_SELECTED_PACKED_VECTOR_PROMOTION` | Accepted as valid Build selections while zero reachable backend passes implement them (`product.omg:43-44` itself enables tags 57–58) | Static verified · Open |
| **S-08** | `psi-to-native/driver/driver.omg:58-68` (`emit_body_with_plan`, called from `stream_project.omg:409`) | Emits streaming body respecting `--no-opt` | Hardcodes `disable_opt = false` | Static verified · Open |
| **S-09** | `psi-to-native/.../03_emit/05/emit_arm64.omg:5636` | Respects `disable_opt` / `--no-opt` | Unconditionally invokes `optimize_a64_block_in_buffer` ignoring `disable_opt` | Static verified · Open |

## C. Unconditional Error Resets & Swallowed Failures (5)

| ID | File:Line & Function | Claimed Behavior | Observed Reality | Status |
| --- | --- | --- | --- | --- |
| **S-10** | `cli/project_loader_stream.omg:2058-2062` (`prepare_stream_batch_stubs`) | Propagates stub/layout failures | Discards `_lay_ok` and unconditionally executes `prog.ok = true; prog.err_kind = 0; prog.err_pos = 0;` | Static verified (confirmed by 2 reviewers) · Open |
| **S-11** | `cli/project_loader.omg:1165-1168` (`index_batch`) | Propagates layout failures | Discards `_lay_ok` and unconditionally resets `prog.ok = true; prog.err_kind = 0; prog.err_pos = 0;` | Static verified · Open |
| **S-12** | `cli/project_loader.omg:985-989, 1469-1472` (`scan_one_stream`, `run_one_item`) | Reports scan/index errors | Suppresses errors on bundled files (`is_bund_idx`) by resetting `pool.ok = true; prog.ok = true;` | Static verified · Open |
| **S-13** | `cli/live_runner_policy.omg:809, 827` (`apply_dep_cfg`) | Enforces dependency `build.omg` policy | Ignores dependency `build.omg` parse failure and discards `_rc` from `resolve_build_policies_with_prog_ex` | Static verified · Open |
| **S-14** | `cli/live_runner_policy.omg:3784` (`finish_all`) | Reports call-patching failures | Discards `let _p: bool = cli_stream_patch_calls(target, out);` | Static verified · Open |

## D. Silent Capacity Truncations, Hash Collisions & Fallbacks (10)

| ID | File:Line & Function | Observed Silent Truncation / Fallback | Status |
| --- | --- | --- | --- |
| **S-15** | `cli/project_loader.omg:587-590` (`discover_uses`) | Silently caps `use`-import scanning to the first **8,192 bytes** of each file | Static verified · Open |
| **S-16** | `cli/standalone.omg:4294-4297` (`cli_stream_opt_and_check_prov`) | Silently disables all Psi optimizations (`OPT_ALL_MASK`) whenever `ir.block_count >= 256` | Static verified · Open |
| **S-17** | `cli/live_runner_policy.omg:1466-1470` (`merge_excl_targets`) | Silently drops service-exclusion targets past index 16 | Static verified · Open |
| **S-18** | `cli/live_runner_stream.omg:1874-1880` (`os_handle_batch_check_manifest`) | Silently truncates manifest lines > 512 bytes | Static verified · Open |
| **S-19** | `cli/live_runner_helpers.omg:747, 779` (`report_err_psi_dump`) | Silently truncates `--dump-psi` output to 120 insts and 32 loans | Static verified · Open |
| **S-20** | `cli/live_registered_tests.omg:1146-1153` | Silently truncates captured Psi test stdout/stderr to 4,096 bytes | Static verified · Open |
| **S-21** | `cli/source_format_cmd.omg:1035-1038` (`format_collected_files`) | Silently clamps file list to `FMT_MAX_FILES` | Static verified · Open |
| **S-22** | `cli/command_spec.omg:2086, 2120` (`tsv_append`, unreachable `cli_run_psi_batch`) | Silently drops output past 4,096 bytes | Static verified · Open |
| **S-23** | `cli/live_runner.omg:530, 585, 1062` & `live_runner_policy.omg:127-208, 2310` | Hardcodes default target fallback (and REPL `handle_build` PE64 emit) to `TGT_WINDOWS_X86_64` | Static verified · Open |
| **S-24** | `cli/target_names.omg:105-117` (`target_mask_bit`) | Multi-target mask only encodes IDs 1..=6; target IDs > 6 silently map to bit 0 | Static verified · Open |

*(Additional compiler-core silent drops verified in `foundation/program.omg`: `record_contracts:2753` skips `d.kind != DECL_MACHINE` — **reproduced in `repro6`**; `record_trait_ops:2522, 2638, 2721-2741` omits `note_overflow`, wraps `pstart_op > 32768` to `0`, and drops the 3rd boundary slot at `field_count == 16382`; `project_loader_deps.omg:2268` `find_sidx_data_by_hash` and `project_loader_pool.omg:2680` `find_sidx_boundary` ignore `pkg_id`, `file_path_hash`, and `FLAG_PUBLIC`.)*

## E. Stubbed / False-Success CLI Commands & Silently Ignored Flags (7)

| ID | File:Line & Surface | Claimed Behavior | Observed Reality | Status |
| --- | --- | --- | --- | --- |
| **S-25** | `cli/live_runner_helpers.omg:2578-2624` (`omega packages audit`) | Audits package directory tree, snapshot, and details | Never walks directory; fabricates a 1-entry `"build.omg"` `SnapTree` (`perms = 33188, mtime_ns = 0`) and passes zeros `(false, "", 0, 0, 0)` to `pm_live_audit_details` | Static verified · Open |
| **S-26** | `cli/live_runner.omg:780-891` (`--dump-ast`..`--dump-published`) | Dumps intermediate compiler representations | Prints 1-line counter summaries (`files=N decls=M verdict=ok`) | Static verified · Open |
| **S-27** | `cli/live_registered_tests.omg:1390-1429` (`--compare-tests`) | Compares Psi and native test execution | Unconditionally returns exit code 2 (`native test execution unavailable`) | Static verified · Open |
| **S-28** | `cli/command_spec.omg:609, 1192-1323` (`--keep`, `--allow Network`, `--network-*`, `--program*`) | Parsed execution/consent controls | Silently discarded after parsing (except `GRANT_PROGRAM_LAUNCH` boolean gate at `live_runner_policy.omg:1238`) | Static verified · Open |
| **S-29** | `cli/live_runner_stream.omg:1421` & `live_runner.omg:1430` (`--floor-only`) | `--help`: `"Disable optimizations beyond proof floor"` | Only wired in non-streaming `check`; hardcoded `false` in streaming; ignored in `build`/`run`/`--emit-psi` | Static verified · Open |
| **S-30** | `cli/live_runner_policy.omg:2370, 2586-2596` (Wasm & UEFI targets) | Target names accepted & Wasm lowering invoked | Runs ARM64 fixup patcher on non-x86, then `dispatch_img` fails `"unsupported target"` | Static verified · Open |
| **S-31** | `cli/command_spec.omg:1456, 1516` (`test`, `fmt`, `doc`, `source rewrite`) | Accepted by CLI parser | Rejected at parse/dispatch with exit code 64 | Static verified · Open |
