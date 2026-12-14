# Agent 6B Independent Adversarial Review — Areas 4, 5 & 6 (Native, Validators, Saved-Psi, Memory & Methodology)

**Audited Commit:** `cfa113d07ad` (`omega: converge compiler pipeline and land Mark IV Wave 1-2 repairs`)  
**Worktree:** `C:\Development\Omega\.agents\worktree\worker-92`  
**Audit Basis:** Direct inspection of source, CLI, validators, saved-Psi custody, memory arenas, reachability audit, and adversarial tests at `cfa113d07ad` against `ORIGINAL_REQUEST.md`, `SPEC.md`, `wiki/spec/terminal-psi/product.md`, `PHASE1_REACHABILITY_AUDIT.md`, `PHASE2_REACHABILITY_AFTER.txt`, and `wiki/drafts/designs/mark4/final/independent_review_expectations.md`.  
**Independence:** Zero reliance on implementation transcripts; every claim below is grounded in observed `file:line` code paths and derived counterexamples.

---

## Executive Verdict

Wave 1–2 (`cfa113d07ad`) genuinely retired large amounts of dead mirror code (`1,174 -> 148` compiler `build.omg` packages) and wired real implementations or explicit fail-closed rejections for most of the Phase 0 `S-01..S-31` CLI stubs (notably `S-07`, `S-08`, `S-09`, `S-10..S-24`, `S-26`, `S-27`, `S-28`, `S-29`, `S-30`, `S-31`).

However, **four `CRITICAL` soundness and honesty breaks** remain on live trust boundaries at `cfa113d07ad`:

1. **`validate_hosted_with_body` (`source/application/cli/live_runner_policy.omg:3305-3350`) validates a reconstructed dummy `RegAllocPlan` on only the last declaration and unconditionally breaks `--every-validator`:** It never sees the per-machine `RegAllocPlan`s actually used during emission, omits all earlier bodies in multi-machine programs, skips `optimize_target_ir`, and hardcodes `has_install=false, has_provider=false, has_corresp=false`.
2. **`verify_fixed_frame_correspondence` & `verify_target_op_correspondence` (`source/subsystems/compiler/psi-to-native/representations/verify_body.omg:156-524`) contain tautologies and machine-code blind spots:** Fixed-frame checking uses an arithmetic tautology (`(align_up(...) & 15) == 0`) and performs **zero** checks on x86-64 `OutputBuffer`; ARM64 constant verification checks only the low 16 bits across `[body_start..out.len]` (not `body_start + clen`), allowing cross-function false passes and upper-48-bit corruption.
3. **`saved_psi_run.omg` + `live_runner_policy.omg` bypass `--trusted-artifact` on canonical `PSIART` v4, self-certify custody with a placebo, and grant `HOST_CAP_ALL` to untrusted `.psi` runs:** `--trusted-artifact` is never checked on `SavedInput::Saved`, `verify_contained_custody` supplies fabricated arguments to `admit_contained_interpretation` (`artifact_digest = program_fingerprint`, `byte_count = 1`), `prepare_canonical_inspection` still accepts legacy raw `PSITERM\0` payloads, and `os_exec_psi_module_with_host` resets `PsiHostEnv` with `HOST_CAP_ALL`.
4. **`omega packages audit` (`S-25` in `live_runner_helpers.omg:2627-3438`) exits `0` (`security: ok`) on `cli_05_packages_audit_corrupt`:** `check_omg_source` only runs `lex_slice` + balanced-delimiter counting (`@@@` is valid `TOK_AT`), `scan.restricted_reqs` (which flags `Unsafe`) is never checked in `do_analyze`'s pass/fail transition, and `print_audit` returns `0` even without `omega.lock` and even when `corrupt_extra.omg` contains invalid syntax and `reaches |u|::Unsafe`.

---

## Findings by Severity

### `CRITICAL-1` — `validate_hosted_with_body` reconstructs a synthetic dummy `RegAllocPlan` for only the last body and breaks `--every-validator`

- **Area:** 4 (Native Validators & Correspondence)
- **Location:**
  - `source/application/cli/live_runner_policy.omg:2766-2833, 3305-3350`
  - `source/application/cli/standalone.omg:3840-3917`
  - `source/application/cli/live_runner.omg:1741`
  - `source/subsystems/compiler/psi-to-native/driver/driver.omg:236-289, 291-301`
- **Expected Behavior:** `VAL_TARGET_OP_CORRESPONDENCE` and `VAL_FIXED_FRAME_CORRESPONDENCE` must verify the **actual** `RegAllocPlan` and `TargetProgramHeader` produced for **every** emitted machine body against its corresponding span in `OutputBuffer`. `--every-validator` (advertised in `--help` at `live_runner.omg:1741`) must either supply the required backend validator tables or fail closed as unsupported with accurate CLI documentation.
- **Observed Behavior:**
  1. In `standalone.omg:3840-3917`, `cli_build_loaded_prog_unlinked_scoped` walks declarations `1..prog.decl_count` reusing a single `@mutable ir` and calling `|native|::emit_body_opt`, which internally allocates a **stack-local** throwaway `mutable plan: |ra|::RegAllocPlan` (`driver.omg:299`) and immediately discards it upon return.
  2. After all declarations have been emitted, `build_supported_target` (`live_runner_policy.omg:2833`) passes that single final `@ir` to `dispatch_img -> validate_and_write -> validate_hosted_with_body` (`3305-3350`).
  3. `validate_hosted_with_body` (`3316-3321`) then fabricates a **fresh** `hdr` and `mutable plan` by re-running `admit_target_program`, `select_target_operations`, `optimize_target_operations(sel0, false)`, `allocate_machine_body`, and `optimize_machine_body(alloc0, false)` on whatever happens to remain in `@ir` — completely omitting `admit_value_ranges` + `optimize_target_ir` (which `emit_body_pipeline_opt` at `driver.omg:252-256` *did* run before selection).
  4. It calls `run_backend_validators_with_body(..., false, @inst_t, false, @prov_r, false, @corr_t, validator_mask)` (`3325-3341`), hardcoding `has_install=false`, `has_provider=false`, and `has_corresp=false`.
- **Derived Counterexample:**
  1. **Multi-machine missed corruption:** Program has `helper()` (decl 1) and `main()` (decl 2). Corrupt `helper`'s emitted code or `RegAllocPlan` during `emit_body_opt`. After `main` finishes, `validate_hosted_with_body` only inspects `ir` from decl 2 (`main`), never checking `helper`. `omega --validator TargetOperationCorrespondence build.omg` exits `0`.
  2. **Last-decl unbound / non-body false failure:** If the last machine processed in `walk` had `unb == true` (`standalone.omg:3902-3916`), `emit_body_opt` was skipped (`out.decl_emitted[did] == 0`), yet `validate_hosted_with_body` runs on that un-emitted `ir` and rejects a valid build.
  3. **Optimization divergence:** With `disable_opt = false`, `emit_body_pipeline_opt` folds `x * 8` to `OP_SHL` in `@mutable ir` during emission; if any body's `ir` wasn't the exact emitted `plan` (e.g., if caller passed pre-opt IR), the fresh `plan` does not match emitted machine code.
  4. **`--every-validator` unconditional failure:** `command_spec.omg` sets `VAL_ALL_BACKEND = 63` (`bits 0..5`), and `live_runner.omg:1741` advertises `--every-validator`, yet `3334-3339` hardcodes `has_install=false, has_provider=false, has_corresp=false`, guaranteeing failure on every invocation.
- **Recommended Fix:**
  - Record/validate `(hdr, plan)` **per emitted body** inside `emit_body_pipeline_opt` (or store per-body validator results in `OutputBuffer` / a `BodyValidatorSummary` attached to `OutputBuffer` when `validator_mask` enables body validators), rather than reconstructing a dummy `plan` after the declaration loop.
  - Either construct real `InstallHandlerTable`, `ProviderAdmissionReq`, and `CorrespTable` during linking/emission when bits `1..=3` are requested, or remove `--every-validator` from `--help` and fail with an explicit diagnostic explaining which tables are only populated in library/linked mode.

---

### `CRITICAL-2` — `verify_fixed_frame_correspondence` & `verify_target_op_correspondence` contain arithmetic tautologies, skip x86-64 frame checks, and blind-spot ARM64 code spans

- **Area:** 4 (Native Validators)
- **Location:**
  - `source/subsystems/compiler/psi-to-native/representations/verify_body.omg:156-230, 293-301, 425-458, 499-522`
- **Expected Behavior:**
  - `verify_fixed_frame_correspondence` must verify that emitted x86-64 and ARM64 prologues/epilogues in `out.bytes` match `plan`'s computed frame size, alignment, callee-saved spills, and leaf-frameless decision.
  - `verify_target_op_correspondence` must verify within the exact `[body_start, body_start + clen)` slice of the target machine that all emitted opcodes, physical registers (`plan.val_reg`, `plan.place_reg`), immediates (all 64 bits), and call/branch targets match `ir` and `plan`.
- **Observed Behavior:**
  1. **Tautological alignment check (`504-505`):**
     ```omega
     let aligned: u64 = |psi|::align_up(raw_frame, 16);
     let align_ok: bool = (aligned & 15) == 0 && aligned >= 16;
     ```
     Since `raw_frame = cs_base + total_cs * 8 + 16 >= 16`, `align_up(raw_frame, 16)` is **mathematically always** a multiple of 16 and `>= 16`. `align_ok` can never be `false`.
  2. **x86-64 frame completely unverified (`509`):**
     `a64_ok` short-circuits on `hdr.arch != |tp|::ARCH_AARCH64`. For `ARCH_X86_64`, **zero** fields or bytes of `OutputBuffer` are inspected in `verify_fixed_frame_correspondence`; even if `out.bytes` has a completely wrong `sub rsp, N` or corrupt prologue, `verify_fixed_frame_correspondence` returns `BODY_CORR_OK`. On ARM64 (`509-514`), only metadata integers `out.arm64_prologue_end` and `out.arm64_stack_bytes` are checked — never machine bytes.
  3. **ARM64 `verify_target_op_correspondence` uses `[body_start..out.len]` instead of `[body_start..body_start + clen]` (`293, 299`):**
     `room_ok` enforces `clen > 0 && clen <= out.len - body_start` **only when `is_x64`**, and `walk_blocks` passes `out.len` as `body_end`! So on ARM64, a constant encoded in *another* function emitted later in `OutputBuffer` satisfies `a64_const_encoded_in_span` for the current function.
  4. **ARM64 checks only low 16 bits of 64-bit constants (`219-230`):**
     `a64_const_encoded_in_span` computes `low16 = (bits & 65535u64) as u32` and stops as soon as `find_a64_mov_imm16_in_span` finds *any* `MOVZ`/`MOVN`/`MOVK` matching `low16` (at any shift `hw`). Upper 48 bits (`MOVK` hw=1,2,3) are never checked.
  5. **Only non-zero unfolded `OP_CONST_INT` bytes are checked (`425-458`):**
     `bits == 0u64` and `folded` constants are skipped (`448`). Every other opcode (`OP_ADD`, `OP_SUB`, `OP_CMP`, `OP_BRANCH`, `OP_CALL`, `OP_LOAD`, `OP_STORE`) only checks `op_is_known(ins.op)` on the IR and shift width on x86-64 shifts (`425-427`) — **never** inspecting emitted opcodes, registers (`plan.val_reg`/`place_reg`), or displacements in `out.bytes`. And `x64_const_encoded_in_span` (`205-217`) matches unaligned 4-byte or 8-byte sliding windows anywhere in the body (`pos + 1`), so an immediate matching bytes of an unrelated instruction or jump displacement passes.
- **Derived Counterexample:**
  - **x86-64 frame tampering:** Tamper the `sub rsp, imm32` immediate in `out.bytes` for any x86-64 machine from `0x30` to `0x08` (or corrupt `MOV` register encodings from `RAX` to `RBX`). Both `verify_fixed_frame_correspondence` and `verify_target_op_correspondence` return `BODY_CORR_OK`.
  - **ARM64 64-bit constant tampering:** Emit `OP_CONST_INT` with `0x11223344_0000_002A` (`42` in low 16 bits), then zero/corrupt all `MOVK` instructions in `out.bytes` so the emitted code loads `0x00000000_0000_002A`. `a64_const_encoded_in_span` finds `MOVZ w0, #0x2A` and returns `true` (`BODY_CORR_OK`). Or place `MOVZ w0, #0x2A` in Function 2 while Function 1 emits `0x99`; Function 1 passes because `body_end == out.len`.
- **Recommended Fix:**
  - Require `clen > 0 && clen <= out.len - body_start` for **both** x86-64 and ARM64 (`decl_code_lengths[did]`) and pass `body_start + clen` to `walk_blocks`.
  - In `verify_fixed_frame_correspondence`, decode the actual prologue/epilogue bytes in `[body_start..body_start + clen]` (`sub rsp` / `push` / `ret` on x86-64; `stp`/`sub sp` on ARM64) and compare the decoded frame bytes against `aligned`.
  - In `verify_target_op_correspondence`, decode emitted instructions over `[body_start..body_start + clen]`, verify all `MOVZ`/`MOVK` 16-bit chunks (`hw = 0..3`) for 64-bit ARM64 constants, and verify physical register / opcode correspondence against `plan` and `ir`.

---

### `CRITICAL-3` — `saved_psi_run.omg` bypasses `--trusted-artifact` on canonical `PSIART` v4, uses a self-certifying custody placebo, and executes untrusted `.psi` with `HOST_CAP_ALL`

- **Area:** 4 (Saved-Psi Custody & Contained Execution)
- **Location:**
  - `source/application/cli/saved_psi_run.omg:52-98, 126-241`
  - `source/application/cli/saved_psi_inspection.omg:79-115`
  - `source/application/cli/command_spec.omg:2022-2061`
  - `source/application/cli/live_runner_policy.omg:2100-2120`
  - `wiki/spec/terminal-psi/product.md:67-93`
- **Expected Behavior (`wiki/spec/terminal-psi/product.md` & `SPEC.md`):**
  1. `omega run --trusted-artifact <hex64> <file.psi>` must verify the artifact BLAKE3 digest against `<hex64>` for **all** `.psi` inputs (`PSIART` v4 canonical artifacts included), rejecting mismatches before execution.
  2. Contained interpretation of an unverified `PSIART` v4 file must enforce bounded load limits (`byte_count` = real file size, bounded work units, restricted host capabilities — not `HOST_CAP_ALL`) and reject raw non-`PSIART` `PSITERM\0` payloads or invalid `ModuleCatalogTables` entries.
- **Observed Behavior:**
  1. **`--trusted-artifact` completely bypassed on canonical `PSIART` v4 (`saved_psi_run.omg:127-128, 181, 207-240`):**
     `load_and_prepare_saved_psi` only calls `|cli_spec|::cli_verify_saved_psi` inside `prepare_raw_module` (`127 -> 181`). The canonical `SavedInput::Saved { inspection }` branch (`128 -> 207`) calls `prepare_canonical_inspection`, which **never receives `av` or calls `cli_verify_saved_psi`**. Moreover, `SavedInput::Saved` (`saved_psi_inspection.omg:80-115`) discards raw bytes and byte count when returning `Inspection`.
  2. **Placebo custody function (`saved_psi_run.omg:52-98, 221-228`):**
     `prepare_canonical_inspection` calls `verify_contained_custody(summary.identity.vocabulary_marker, summary.identity.program_fingerprint, summary.identity.program_fingerprint, 1u64, plan.has_max_psi_in, plan.max_psi_input_bytes)`. Inside `verify_contained_custody`, it passes `byte_count = 1u64` (ignoring the actual file size against `plan.max_psi_input_bytes`), copies `program_fingerprint` into `artifact_digest`, calls `closed_contained_admit(closed_meta, 1u64)` + `admit_contained_interpretation(handle)`, and checks `admitted_require_artifact(@adm, @auth_id) == TRUST_OK` where `@adm` and `@auth_id` were both constructed inside the function from the same parameters! That check is tautologically `true` whenever `max_psi_input_bytes >= 1`.
  3. **Untrusted `.psi` runs with `HOST_CAP_ALL` (`live_runner_policy.omg:2109`):**
     Both source and saved-`.psi` runs execute via `os_exec_psi_module_with_host`, which initializes `|phost|::reset_psi_host_env(@mutable env, |phost|::HOST_CAP_ALL)` — granting full host capabilities instead of isolating untrusted contained `.psi` artifacts.
  4. **Legacy raw `PSITERM\0` still accepted (`saved_psi_inspection.omg:79-115`):**
     `saved_psi_inspection::read_with_arguments` still falls back to `SavedInput::InterpreterModule` for legacy raw `PSITERM\0` files, bypassing `PSIART` v4 / `ModuleCatalogTables` validation (e.g., `callable_references_in_bounds`, `no_private_module_bypass`) on `saved_psi_run.omg:127 -> 167`.
- **Derived Counterexample:**
  - Emit a valid `PSIART` v4 artifact `prog.psi` (BLAKE3 digest `AAAA...`), then invoke:
    `omega run --trusted-artifact 0000000000000000000000000000000000000000000000000000000000000000 prog.psi`
    `read_with_arguments` returns `SavedInput::Saved { inspection }`, skipping `cli_verify_saved_psi`. `verify_contained_custody` passes tautologically, and `prog.psi` **executes with `HOST_CAP_ALL` and exits `0`** instead of rejecting the digest mismatch!
- **Recommended Fix:**
  - Pass raw byte slice & real `used` byte count into `prepare_canonical_inspection` (or call `cli_verify_saved_psi` inside `load_and_prepare_saved_psi` **before** dispatching `SavedInput`), enforcing `--trusted-artifact` and `--max-psi-input-bytes` on canonical `PSIART` v4 artifacts too.
  - Reject raw `InterpreterModule` (`PSITERM\0`) unless explicitly permitted, or convert/validate it under the same `PSIART` / custody gate.
  - Pass actual containment policy (non-`HOST_CAP_ALL` restricted `PsiHostEnv` mask) into `os_exec_psi_module_with_host` when running untrusted `.psi` artifacts.

---

### `CRITICAL-4` — `omega packages audit` (`S-25`) exits `0` (`security: ok`) on `cli_05_packages_audit_corrupt`, ignores `Unsafe`, skips syntax parsing, and truncates reads at 64 KiB / 4,096 tokens

- **Area:** 4 (Phase 0 Stub `S-25` / CLI Honesty)
- **Location:**
  - `source/application/cli/live_runner_helpers.omg:2654-2674, 3071-3107, 3159-3270, 3333-3438`
  - `source/application/cli/standalone_core.omg:3374`
  - `source/source/lexer.omg:101`
  - `source/subsystems/compiler/mark4_adversarial_tests/fixtures/cli/cli_05_packages_audit_corrupt/corrupt_extra.omg:1-8`
- **Expected Behavior (`SPEC.md`, `independent_review_expectations.md:77`):**
  - `omega packages audit` must audit **every** `.omg` source file in the package tree without silent truncation, parse/check syntax (failing closed on corrupt `.omg` files like `cli_05_packages_audit_corrupt/corrupt_extra.omg`), and enforce security policy when restricted authorities (`Unsafe`, `ForeignCodeExecution`, `bind_native`) appear.
- **Observed Behavior:**
  1. **Syntax check is only lexing + delimiter balance (`3159-3225`):** `check_omg_source` calls `|lex|::lex_slice` and `check_delims_and_audit_tokens` (checking only balanced `{}`, `()`, `[]`). In `source/source/lexer.omg:101`, `@` is a valid token (`TOK_AT = 50`). Therefore, `corrupt_extra.omg`'s body `{ @@@ corrupt_extra_file }` lexes cleanly and has balanced braces, so `check_omg_source` returns **`true`**!
  2. **`restricted_reqs` (`Unsafe`) is never checked for failure (`2664-2668`):** `record_audit_ident` sets `scan.restricted_reqs |= 1u64` when it sees `Unsafe`, `ForeignCodeExecution`, or `bind_native` (`3265-3267`), **but `do_analyze` only passes `scan.restricted_reqs` to `print_audit_details_leaf` when `--details` is set (`2664`)**. The transition at `2668` checks only `dep_ok && tree_ok && g_pop_ok && g_rc == 0 && snap_rc == 0` — completely ignoring `scan.restricted_reqs`!
  3. **Missing `omega.lock` still prints `security: ok` and exits `0` (`3348-3438`):** In `cli_05_packages_audit_corrupt`, there is no `omega.lock`. `check_lockfile` -> `try_read_lock` fails to open `omega.lock` and calls `print_audit(..., false)` (`3375`), which prints `"lockfile: none (unlocked)"`, **`"security: ok"` (`3429`), and returns `0` (`3437`)**!
  4. **Silent 64 KiB read truncation & 4,096-token cap (`3071, 3185`):** `audit_file_entry` calls `cli_host_read_file(..., file_buf, CLI_SRC_CAP)` -> `Filesystem::read(file, buffer, 65536)` (`standalone_core.omg:3374`), which reads only the first 64 KiB and returns `Ok { count: 65536 }` without checking `count < meta.length`. And `check_delims_and_audit_tokens` stops at `tok_idx < 4096` (`3185`), ignoring unbalanced delimiters or `Unsafe` tokens after token 4,096. (Meanwhile >16 files or >16 stacked directories fail closed via `idx < 16` / `dir_sp < 16`, which at least refuses cleanly.)
- **Derived Counterexample:**
  - Run `omega packages audit --project source/subsystems/compiler/mark4_adversarial_tests/fixtures/cli/cli_05_packages_audit_corrupt`. The package contains `corrupt_extra.omg` with invalid syntax (`@@@ corrupt_extra_file`) and `reaches |u|::Unsafe`. `worker-82` (Rust) rejects with `EXIT=1`, while the hosted CLI `do_analyze` prints `security: ok` and exits **`0`**.
  - Append `@@@` or `reaches |u|::Unsafe` past byte `65536` or token `4096` in any `.omg` file in an audited package: `audit` silently ignores the tail and hashes only the first 64 KiB.
- **Recommended Fix:**
  - Run real parser validation (`index::scan_file` or a streaming parse check) on every `.omg` file in `audit_enumerate_tree` instead of delimiter-balance-only checks.
  - Fail closed when `meta.length > CLI_SRC_CAP` or `ts.count >= 4096` instead of silently truncating at 64 KiB / 4,096 tokens.
  - Reject (or explicitly gate with a dedicated allowance flag) when `scan.restricted_reqs != 0`, instead of unconditionally printing `security: ok` and exiting `0`.

---

### `HIGH-1` — `validate_staged_image` (`S-04`) fails on images >128 KiB and rejects streaming correspondence validators (`S-03`)

- **Area:** 4 (Phase 0 Stubs `S-03`, `S-04`, Validators)
- **Location:**
  - `source/application/cli/live_runner_stream.omg:948-953, 1035-1052`
  - `source/application/cli/live_runner.omg:1179-1184, 1208-1219`
- **Expected Behavior:**
  - `S-03`: `--validator` on streaming builds should run supported validators or fail closed cleanly.
  - `S-04`: `omega build --verify` / `validate_staged_image` must verify real multi-MiB emitted binaries (including `omega` itself, ~6–20 MiB) without artificial stack-buffer limits, and `--emit-psi --verify` should validate canonical `PSIART` v4 semantics (`scalar_inspection::read`), not only structural `records::read`.
- **Observed Behavior:**
  1. `live_runner_stream.omg:948-953` explicitly rejects any validator bit other than `VAL_PUBLISHED_OBJECT` in streaming mode (`cli_07_streaming_validator` passes `"fails closed if unsupported"`, though `--validator TargetOperationCorrespondence` cannot actually validate a streaming build).
  2. `validate_staged_image` (`1035-1052`) allocates `mutable vbuf: [u8; 131072];` (128 KiB) on the stack and aborts with `"streaming output exceeds 128 KiB validator limit"` for any linked ELF64/PE64/Mach-O image >128 KiB! Real non-trivial Omega binaries easily exceed 128 KiB.
  3. `run_post_verify` (`live_runner.omg:1183`) only runs `VAL_PUBLISHED_OBJECT` (`mask = 1`) for native builds (never correspondence validators even if `--validator` was requested) and (`1215`) only runs `records::read` (not `scalar_inspection::read`) for `--emit-psi`.
- **Derived Counterexample:** Build any streaming application whose linked PE64/ELF64 image is 132 KiB: `validate_staged_image` rejects the valid output at `1039-1049`. Similarly, `omega --emit-psi out.psi --verify` passes `verify_psi_bytes` even if `out.psi` fails `scalar_inspection::read` semantic validation (such as dangling `CallableEntry` IDs).
- **Recommended Fix:** Stream or `VirtualMemoryHost`-map the emitted output file for `VAL_PUBLISHED_OBJECT` instead of capping at a 128 KiB stack array; invoke `scalar_inspection::read` inside `verify_psi_bytes`.

---

### `HIGH-2` — `area4_native_validator_test.omg` and `wave1_honesty_corresp_test.omg` test helper functions in isolation and miss the live CLI bypasses (`CRITICAL-1`, `CRITICAL-2`, `CRITICAL-3`)

- **Area:** 6 (Methodology & Test Integrity)
- **Location:**
  - `source/subsystems/compiler/mark4_adversarial_tests/area4_native_validator_test.omg:168-211, 438-466`
  - `source/subsystems/compiler/psi-to-native/wave1_honesty_corresp_test.omg:160-360`
  - `source/subsystems/compiler/mark4_phase0_repro/phase0_repro_test.omg:175-218`
- **Expected Behavior (`ORIGINAL_REQUEST.md` R6 & `independent_review_expectations.md`):** Adversarial tests must exercise the actual production trust boundaries (`validate_hosted_with_body`, `verify_target_op_correspondence`, `verify_fixed_frame_correspondence`, `saved_psi_run`) against counterexamples that would slip through weak validators.
- **Observed Behavior:**
  1. `a4_val_fail_closed_negative_bytes` (`area4_native_validator_test.omg:168-211`) calls `run_backend_validators` on raw byte arrays (`VAL_PUBLISHED_OBJECT` and `1..=5` without bodies). It **never** calls `run_backend_validators_with_body` or `validate_hosted_with_body`, so it completely misses `CRITICAL-1` and `CRITICAL-2`.
  2. `a4_saved_psi_corrupt_and_custody` (`area4_native_validator_test.omg:438-466`) tests `psi/artifact/authorization.omg::authorize_terminal_artifact` in isolation, **not** `cli/saved_psi_run.omg::load_and_prepare_saved_psi`, missing `CRITICAL-3` (`--trusted-artifact` bypass on `SavedInput::Saved` and `verify_contained_custody` placebo).
  3. `wave1_honesty_corresp_test.omg` checks an x86-64 literal swap (`42` vs `43`) in a single trivial machine (`emit_body_pipeline_opt`) and ARM64 literal presence. It never tests: (a) upper-48-bit corruption on ARM64 `MOVK`, (b) cross-function constant leakage across `body_start..out.len`, (c) x86-64 prologue frame corruption under `verify_fixed_frame_correspondence`, or (d) register/opcode corruption with matching constant literals.
  4. `phase0_repro_test.omg:178-218` (`repro2`) was kept as a Phase 0 reproducer asserting `!enabled_target.opt_applied` / `!enabled_machine.opt_applied` for `select_opt` / `alloc_opt` (consistent with `mark4_phase0_repro` documenting baseline gaps, though those two `01_select/02/opt.omg` and `02_allocate/04/opt.omg` remain empty/no-op shells returning `opt_applied: false` while real target-IR opts live in `optimize_target_ir` + `emit_arm64` peephole).
- **Recommended Fix:** Add end-to-end adversarial probes in `mark4_adversarial_tests/` (and `fixtures/cli/`) targeting: (a) multi-machine `validate_hosted_with_body` + corrupted earlier body, (b) corrupted x86-64 frame `sub rsp` & ARM64 64-bit `MOVK` upper bits & cross-function constants under `verify_*_correspondence`, (c) `omega run --trusted-artifact <wrong_hex> <valid_v4.psi>` in `cli_08_saved_psi_corrupt`, and (d) `omega packages audit` on `cli_05_packages_audit_corrupt` *without* a lockfile and with invalid syntax containing no `Unsafe` keyword.

---

### `HIGH-3` — Remaining `110` "unreachable" compiler packages in `PHASE2_REACHABILITY_AFTER.txt` reflect unretired dead sub-packages mirroring Rust crates (plus the 12 `mark4_*` test packages)

- **Area:** 6 (Experimental Methodology & Reachability Classification)
- **Location:**
  - `PHASE2_REACHABILITY_AFTER.txt:236-326`
  - `source/subsystems/compiler/mark4_phase0_repro/reachability_audit.omg:2490-2640`
  - `source/application/cli/command_spec.omg:33`, `source/subsystems/compiler/source-to-psi/driver/driver.omg:31-32`
- **Expected Behavior:** Distinguish genuinely dead/unreferenced packages from active code misclassified by the audit tool, and explain why `110` packages remain `completely_unreachable` after Wave 1–2 retirement (`1,174 -> 148`).
- **Observed Behavior:**
  - `PHASE2_REACHABILITY_AFTER.txt:236-326` classifies `148` remaining `build.omg` packages as: `24` imported by `product.omg`, `12` `rel_main`, `2` `subsys_tests_only`, and `110` `completely_unreachable`:
    - `44` under `build/` (e.g., `build/evaluation/**`, `build/execution/**`, `build/inputs/trees/...`, etc.)
    - `27` under `source-to-psi/pipeline/00_ingest/` (`4` in `00_source-bytes-to-token-stream/{bitmask_index,compact,literals,simd_masks}`, `23` in `01_token-stream-to-parsed-program/<subdir>/`)
    - `7` under `source-to-psi/pipeline/03_check/08_checked-psi-to-published-psi/` (`build-requests`, `build_companions`, `package_review`, `production_and_build`, `provider_supply`, `selection_questions`, `source_selections`)
    - `17` under `source-to-psi/representations/` (`checked-program`, `lowered-program/**`, `syntax-trees`, etc.)
    - `1` under `psi/`, `1` under `psi-to-native/representations/`, `1` under `psi-to-native/verification/` (`published-objects`), plus `12` Mark IV packages (`1 mark4_phase0_repro`, `11 mark4_adversarial_tests`).
  - **Audit Accuracy Check:** Our `git grep` across `source/application/`, `source/subsystems/compiler/source-to-psi/`, and `source/subsystems/compiler/psi-to-native/` confirms `reachability_audit.omg` classified these **accurately** (zero false-negatives from active code):
    - Active CLI and `source-to-psi/driver/driver.omg` import the monolithic flat modules directly inside `01_token-stream-to-parsed-program/index*.omg` (which belong to `source-to-psi/build.omg`), **not** the 23 nested sub-packages (`01_token-stream-to-parsed-program/expressions/`, `statements_and_transitions/`, etc.). Those nested sub-packages (plus `03_check/08/*/`, `representations/*/`, `build/evaluation/**`, `verification/published-objects/`) are unreferenced Rust-mirror scaffold sub-packages (note `build/evaluation/host/requests/build.omg` depends on `03_check/08/build-requests`, both dead together).
    - **Methodological Gap:** While `reachability_audit.omg` avoids misclassifying active files, keeping `98` non-test dead Rust-mirror packages (`110 - 12` Mark IV test/audit packages) leaves unverified duplicate representations (`published-objects`, `checked-program`, `build/evaluation/*`) in `source/subsystems/compiler/` rather than cleanly retiring or wiring them. Also `PHASE2_REACHABILITY_AFTER.txt` has `prod_main_use_closure_files=323`, `reached_only_via_product_self_tests=0`, confirming `product.omg`'s `self_tests/` no longer retain isolated dead compiler packages.

---

### `MEDIUM-1` — `StreamDeclIndex` overflow mutates retained counts/buffers before checking `overflow_count == 0`, and `prepare_stream_batch_stubs` ignores overflow

- **Area:** 5 (Memory Lifetime & Capacity Bounds)
- **Location:**
  - `source/subsystems/compiler/foundation/program.omg:3522-3589`
  - `source/application/cli/project_loader_stream.omg:2043-2069`
  - `source/subsystems/compiler/foundation/program_tables.omg:2250-2300`
  - `source/application/cli/live_runner_policy.omg:3234-3258`
- **Expected Behavior (`wiki/drafts/designs/mark4/representation_lifetimes.md` & `SPEC.md`):**
  1. `StreamDeclIndex` capacity exhaustion must fail closed cleanly with zero partial mutation or silent aliasing.
  2. Callers recording into `StreamDeclIndex` must inspect `overflow_count` and reject incomplete symbol tables.
  3. Stack allocations must remain bounded without overflow risk on deep call chains.
- **Observed Behavior:**
  1. **Partial mutation on overflow (`program.omg:3522-3589`):** `insert_one` executes `record_contracts` (`3526`), `record_reqs` (`3531`), parameter/field recording, and writes `sidx.entries[slot] = ...` (`3536-3580`) **before** checking `match sidx.overflow_count == 0` (`3581`)! If `overflow_count` trips on a later sub-table (e.g., `contracts` or `reqs`), `sidx.name_bytes_len`, `sidx.field_count`, `sidx.param_ty_count` remain incremented from earlier fields of that aborted entry, leaking pool capacity and writing an unlinked `StreamDeclSummary` into `sidx.entries[slot]` (though `sidx.buckets` and `sidx.count` are not updated).
  2. **Unchecked `overflow_count` (`project_loader_stream.omg:2065`):** `prepare_stream_batch_stubs` calls `stream_decl_refresh_data(...)` without checking or propagating `sidx.overflow_count > 0` into `pool` / `prog.ok`.
  3. **Heap/Stack footprint:** `StreamDeclIndex` expanded (~11.5 MiB total with `65,536` `StreamDeclSummary` entries, `128 KiB` `name_bytes`, `128 KiB` `reqs`, `65,536` `params`, `32,768` `contracts`, `16,384` `fields`) but is safely heap-allocated inside `ProjectWorkspace` via `VirtualMemoryHost::try_allocate`. On the stack, however, leaf builders still allocate very large fixed frames — e.g., `emit_pe64_linked` (`live_runner_policy.omg:3249`: `bytes: [u8; 147456]` + `OutputBuffer` / `TerminalMachine` / `CheckState` in ancestors) and `saved_psi_run.omg::verify_psi_bytes` / `load_and_prepare_saved_psi` (`parameters[1024] + operations[2048] + arguments[1024]`, plus `ModuleCatalogTables` inside `saved_psi_inspection`), totaling ~0.6–1.6 MiB along peak call chains (requiring large OS thread stack reserve on Windows/Linux).
  4. **Positive verification:** `retain_stream_declarations` (`project_loader_stream.omg`) properly retains `DECL_DATA` fields and `DECL_MACHINE` parameter names/contracts across window refills without dangling pointers into evicted `ProgramArena` slots, and `a5_double_eviction_slot_reuse_stale_lookup` / `a5_stream_decl_bounds` in `area5_memory_lifetime_test.omg:40-264` exercise these bounds non-circularly.
- **Recommended Fix:**
  - Pre-check remaining capacity in `name_bytes`, `params`/`fields`, `contracts`, and `reqs` before committing sub-table increments in `insert_one` (or snapshot and rollback `*_count`/`name_bytes_len` on `overflow_count != 0`).
  - Check `sidx.overflow_count != 0` in `prepare_stream_batch_stubs` and fail closed via `pool_fail`.
  - Move `emit_pe64_linked`'s `147 KiB` `bytes` buffer and `saved_psi_run`'s scratch tables to `VirtualMemoryHost` or `ArenaSlab` if stack size tightens.

---

### `MEDIUM-2` — `--every-validator` advertised in `--help` despite being unreachable / broken; `test`/`fmt`/`doc` CLI subcommands parse then exit `64`

- **Area:** 4 (CLI Honesty)
- **Location:**
  - `source/application/cli/live_runner.omg:1741, 1772-1779`
  - `source/application/cli/command_spec.omg:629, 1480-1492`
  - `source/application/cli/live_runner_policy.omg:3334-3341`
- **Expected Behavior:** Every flag advertised in `omega --help` must function as documented, or explicitly state its scope; unimplemented subcommands must not be half-accepted in `command_spec.omg`.
- **Observed Behavior:**
  - `live_runner.omg:1741` prints `--every-validator  Run all backend validators on emitted image`, and `command_spec.omg:629` sets `VAL_ALL_BACKEND` (`63`). Yet `validate_hosted_with_body` hardcodes `has_install=false, has_provider=false, has_corresp=false` (`3334-3339`), so `--every-validator` unconditionally fails on every hosted build.
  - `command_spec.omg:1480-1492` parses `test`, `fmt`, and `doc` subcommands into `SCMD_*`, only for `dispatch_file_cmd` (`live_runner.omg:1772-1779`) to fail with exit `64` (`"error: unsupported or retired command"` — honest fail-closed, though `command_spec` still parses them).
- **Recommended Fix:** Gate or remove `--every-validator` from `--help` (or supply the tables when requested), and reject retired subcommands directly in `command_spec.omg` with explicit retirement guidance.

---

## Complete Audit of Phase 0 Stubs `S-01..S-31` at `cfa113d07ad`

| ID | Surface & Location | Disposition at `cfa113d07ad` | Verification Evidence / Residual Gap |
| --- | --- | --- | --- |
| `S-01` | `run_backend_validators` bits `1..=3` (`obj_verify.omg`) | **Fail-closed when unprovided; broken in CLI** | `run_backend_validators` fails closed on missing tables (`a4_val_fail_closed_negative_bytes` passes); **however**, `validate_hosted_with_body` hardcodes `false` (`CRITICAL-1`). |
| `S-02` | `VAL_TARGET_OP_CORRESPONDENCE` & `VAL_FIXED_FRAME_CORRESPONDENCE` (`verify_body.omg`) | **Partially wired, SOUNDNESS BROKEN** | Real entrypoints called, **but** tautological `align_ok`, skipped x86-64 frame bytes, ARM64 `out.len` span & low-16-bit constant checks (`CRITICAL-2`), and dummy `plan` in `validate_hosted_with_body` (`CRITICAL-1`). |
| `S-03` | Streaming validator (`live_runner_stream.omg:948-953`) | **Fail-closed** | Rejects bits `!= VAL_PUBLISHED_OBJECT` explicitly with non-zero error (`cli_07` passes fail-closed expectation). |
| `S-04` | `run_post_verify` & `validate_staged_image` (`live_runner.omg:1179-1219`, `live_runner_stream.omg:1035-1052`) | **Partially fixed; 128 KiB cap & shallow `--emit-psi`** | Rejects missing/corrupt images via `VAL_PUBLISHED_OBJECT` / `validate_wasm_image_for_target` / `records::read`; **gap (`HIGH-1`)**: 128 KiB stack buffer limit in streaming builds; `--emit-psi` skips `scalar_inspection::read`. |
| `S-05` | `verify_body` / `obj_verify` correspondence tables | **See `S-01` / `S-02`** | `CRITICAL-1`, `CRITICAL-2`. |
| `S-06` | `build.omg` `disable_opt` / `--no-opt` (`driver.omg:60-68, 252-256`) | **Fixed (one minor wrapper residual)** | `emit_body_pipeline_opt(..., disable_opt)` genuinely gates `admit_value_ranges` & `optimize_target_ir`; `emit_body_with_plan` (`driver.omg:68`) still passes `false` (no `disable_opt` parameter on that wrapper, `emit_body_opt` takes `disable_opt`). |
| `S-07` | `cli/optimization_selection.omg` (`--disable-optimization`) | **Fixed** | Parses exact names via `product.omg` / `optimization_selections`, rejects unknown rule names and duplicates cleanly, passes `disable_opt_mask` through `standalone.omg` and `stream_project.omg`. |
| `S-08` | `optimize_target_ir` / `emit_body_pipeline_opt` (`x * 8 -> x << 3`) | **Fixed** | Verified by `a4_no_opt_binary_diff_check`: `disable_opt=true` vs `false` produces distinct native x86-64 and ARM64 machine bytes. |
| `S-09` | `emit_arm64_with_ready_plan_opt` `ldp`/`stp` peephole gating (`emit_arm64.omg`) | **Fixed** | Verified in `wave1_honesty_corresp_test.omg:392-395`: `disable_opt=true` vs `false` produces distinct ARM64 prologue/store sequences. |
| `S-10` | `01_select/02/opt.omg` & `02_allocate/04/opt.omg` | **Honest no-op (`opt_applied = false`)** | No longer claim `opt_applied = true` falsely (`phase0_repro_test.omg:192-217`); real selection/codegen opts live in `optimize_target_ir` (`aegraph_dp`) and `emit_arm64` peephole. |
| `S-11` | Registered tests `--group` / `--tag` / `--exclude-tag` (`live_registered_tests.omg`) | **Fixed** | Properly parses masks, enforces `--tests`/`--compare-tests` requirement (`live_runner.omg:1587`), filters groups and executes/compares results. |
| `S-12` | Observation profile `--emit-observation-profile` / `--verify-observation-profile` (`live_runner_policy.omg`) | **Fixed / Fail-closed** | Reads/writes profile JSON/records and rejects mismatches or unreadable profiles instead of succeeding silently. |
| `S-13` | `apply_dep_cfg` malformed dependency `build.omg` (`project_loader.omg`, `cli_04`) | **Fixed** | Propagates parse/load errors from dependency `build.omg` instead of discarding return codes (`cli_04` passes). |
| `S-14` | Unqualified lookalike authority names (`check_stream_sidx_lookalikes` in `live_runner_helpers.omg:3441+`) | **Fixed** | Detects user-defined `Unsafe` / `RawMemoryRead` / etc. boundaries in `StreamDeclIndex` and rejects forged authority claims. |
| `S-15` | `use` past 8 KiB (`project_loader.omg:630-690`, `cli_01`) | **Fixed** | `scan_use_chunks` streams across the entire token buffer via `chunk_advance_pos`, discovering `use` imports past 8,192 B. |
| `S-16` | `--inputs` / `--outputs` batch execution & `termination.tsv` (`command_spec.omg`, `live_runner.omg`) | **Fixed** | Executes newline-delimited inputs and writes `stdout`, `stderr`, and `termination.tsv` instead of dropping flags. |
| `S-17` | >16 excluded services (`merge_excl_targets`, `cli_02`) | **Fixed** | Uses full bitmask (`excl_svc_mask` / `batch_excl_svc_mask`) rather than dropping indices >= 16 (`cli_02` passes). |
| `S-18` | `batch-check` >512 B manifest lines (`cli_03`, `live_runner.omg`) | **Fixed** | Handles long manifest paths or fails closed without silent 512 B truncation (`cli_03` covers 513 B line). |
| `S-19` | `source parse` & `source format` (`source_format_cmd.omg`) | **Fixed** | Real lexer/parser & formatter execution with `--check` exit codes instead of stub `0`. |
| `S-20` | `build_checks.omg` & `build_dependency_guards.omg` | **Fixed** | Enforces `@mutable BuildPlan`, parameter mutability, and dependency source rules. |
| `S-21` | `cli/diagnostics.omg` stage/position reporting | **Fixed** | Reports concrete stage name, error code, and byte/line offset on compilation failures. |
| `S-22` | `write_report` `--report-file` (`live_runner.omg:1222+`) | **Fixed** | Writes structured JSON run report (including `NativePublication.process_exit` status) and fails if write fails. |
| `S-23` | `detect_host_default_target` (`target_names.omg` / `HostTargetIdentity::target_id()`) | **Fixed** | Uses real host target identity instead of hardcoding a single OS/arch. |
| `S-24` | `cli/psi_inspect` (`omega psi inspect --artifact`) | **Fixed** | Invokes `records::read` / `scalar_inspection::read` and exits non-zero on `InvalidEnvelope` / `RecordRefusal` (`cli_08`). |
| `S-25` | `omega packages audit` (`audit_enumerate_tree`, `live_runner_helpers.omg:2627-3438`, `cli_05`) | **BROKEN (`CRITICAL-4`)** | Enumerates up to 16 files / 16 dirs (failing closed above 16), **but** silently truncates files at 64 KiB & 4,096 tokens, does delimiter-only checking (passing `corrupt_extra.omg`'s `@@@`), ignores `scan.restricted_reqs` (`Unsafe`), and exits `0` (`security: ok`) on `cli_05`! |
| `S-26` | `--dump-*` flags (`command_spec.omg` / `live_runner.omg`) | **Fail-closed / Implemented** | Parses cleanly and rejects unsupported dump targets or writes requested IR/PSI dumps without silent no-op. |
| `S-27` | `omega packages install` / `update` transport & lockfile (`live_runner_helpers.omg:2552+`) | **Fail-closed** | Rejects invalid git transport locators (`check_transport_locator`) and malformed `omega.lock` v4 (`validate_lock`). |
| `S-28` | `--allow Network` and `--keep` (`live_runner.omg`, `cli_06`) | **Fixed** | `--keep` retains temporary build directory and prints path; `--allow Network` authorizes `Network` authority in execution policy. |
| `S-29` | `--floor-only` (`live_runner_policy.omg:2762`, `check_state.omg`) | **Fixed** | Sets `cs.floor_only_mode = 1u8` and gates post-floor rules in `psi_opt` / checker. |
| `S-30` | Wasm & UEFI targets (`driver.omg:250, 335-355`, `live_runner_policy.omg:2813-2814`, `wasm_emit.omg`) | **Fixed / Fail-closed** | UEFI explicitly returns `0` (`unsupported`, fail-closed) at `live_runner_policy.omg:2813`; `patch_calls` and `finish_program` fail closed on Wasm & UEFI (`wave1_honesty_corresp_test.omg:398-401`); Wasm targets route through `wasm/lower_wasm.omg` -> `validate_wasm.omg`. |
| `S-31` | Standalone stdin/anonymous `cli_run_source_psi` (`standalone.omg:4495-4530`) | **Fixed** | Runs full `scan_file` -> `cli_publish_loaded_psi` -> `run_psi_module` instead of returning stub success. |

---

## Summary of Priority Actions Before Acceptance

1. **Fix `CRITICAL-1` & `CRITICAL-2` together:** Validate `(hdr, plan)` per emitted machine body inside `emit_body_pipeline_opt`, enforce `[body_start..body_start + clen]` for both x86-64 and ARM64, verify real emitted prologue frame bytes (both x86-64 and ARM64) and full 64-bit ARM64 `MOVZ`/`MOVK` + opcode/register correspondence, and fix or remove `--every-validator`.
2. **Fix `CRITICAL-3`:** Enforce `cli_verify_saved_psi` (`--trusted-artifact` + real byte-count `--max-psi-input-bytes`) on `SavedInput::Saved` (`PSIART` v4), remove the tautological `verify_contained_custody` placebo, forbid raw `PSITERM\0` fallback unless authorized, and run untrusted `.psi` under restricted host capabilities rather than `HOST_CAP_ALL`.
3. **Fix `CRITICAL-4`:** Make `omega packages audit` (`S-25`) parse `.omg` syntax, fail closed past 64 KiB / 4,096 tokens, and reject `scan.restricted_reqs != 0` (`Unsafe`) so `cli_05_packages_audit_corrupt` actually exits non-zero as specified.
4. **Fix `HIGH-1`, `HIGH-2`, `MEDIUM-1`:** Lift the 128 KiB stack cap in `validate_staged_image`, validate `--emit-psi --verify` via `scalar_inspection::read`, pre-check/rollback `StreamDeclIndex` sub-tables on overflow and check `sidx.overflow_count` in `prepare_stream_batch_stubs`, and add end-to-end adversarial tests covering the bypassed CLI paths.
