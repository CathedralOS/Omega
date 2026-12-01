# M27 Engineering Blueprint — Full Byte-Addressable Psi Interpreter, Host Services & Complete Spec CLI

## 1. Byte-Addressable Psi Memory & Host Services (`source/subsystems/interpreter/`)
- **`psi_memory.omg` (`PsiMemArena`, ~20 KiB leaf-allocated, 0 overhead on `PsiExecState`):**
  - 16 KiB linear byte slab (`dirty_bytes` O(dirty) reset), LE `u8/u16/u32/u64` aligned/bounds-checked loads/stores.
  - Live `Extent` authority (`issue_root`, `split_at` lineage bits, monotonic `attenuate`, sibling `merge`).
  - Cross-frame `PsiRefSlot` references/borrows (aliasing check, dangling-return escape check `CHK_MEM_DANGLING_REF`), record/array/slice/case ops.
  - Component byte & scalar loans (`PsiLoanScope`, in-place home mutation, bounded atomic range check, `CHK_MEM_LOAN_ENDED`).
  - Runtime storage-access authorization (`psi_authorize_field_access`: Read/Take/Write/CompoundMutation/11 Atomic ops, ordering legality, region projection).
  - Cooperative suspension `ParkOccurrence { namespace, visit }` + `psi_exec_resume_parked`.
- **`psi_host.omg` (`PsiHostEnv`, ~14 KiB leaf-allocated):**
  - Console stdin/stdout/stderr with output ceilings (`CHK_HOST_LIMIT`), monotonic clock & wait budget, virtual mapped filesystem (`--run-directories-readonly`/`readwrite`, escape refusal `CHK_HOST_FS_ESCAPE`), dynamic extent alloc/free, and IEEE-754 numeric host imports (`f32`/`f64` FMA + 5-case `Classify`).

## 2. Complete Spec CLI Surface (`source/application/cli_spec.omg`)
- Exact exit codes: `0=Complete`, `1=Reject`, `2=Incomplete`, `3=InternalFailure`, `64=UsageError`. Retired flat commands (`install`, `update`, `audit`, `inspect-terminal`) rejected with `64`.
- `omega psi inspect` (`--machine`, `--artifact`, `--emit-observation-profile` / `--verify-observation-profile` `TerminalTraceV1` SHA-256 fingerprint & row groups).
- `omega source parse` (syntax-only, exit `0/1/2`) & `omega source rewrite` (explicit refusal, exit `64`).
- Full `omega packages` (`install`, `update`, `audit --project/--kind`, `--resume`, `--discard-review`, `--offline`, `--details`, `--dangerously-accept-all`) wired to `omega_package_manager`.
- Saved `.psi` trust & containment (`--trusted-artifact <hex64>`, `--max-psi-input-bytes`, `--max-psi-output-bytes`).
- `omega run` batch case runner (`--inputs`/`--input`, `--outputs`, `results.tsv`/`termination.tsv`, `--entry-ram POS=HEX`, `--psi-work-budget`, `--keep`) & compile-control/build-grant flags (`--floor-only`, `--verify`, `--timings`, `--report-file`, `--allow Network/ProgramLaunch`, `--network-peer`, `--program*`).

## 3. Test Suite (`source/application/m27_test.omg`, 10 Positive/Negative Twin Groups)
- G1–G6: Linear memory & `Extent` split/merge, cross-frame refs/records/slices, component byte/scalar loans, runtime storage-access auth, `ParkOccurrence` suspension, host console/clock/VFS/numeric imports.
- G7–G10: `omega psi inspect` + `TerminalTraceV1`, `source parse/rewrite` + `packages`, saved `.psi` trust & batch `omega run`, compile-control + Build grants + `0/1/2/3/64` exit codes.
