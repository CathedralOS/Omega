# M27 Engineering Blueprint — Full Byte-Addressable Psi Interpreter, Host Services & Complete Spec CLI

## 1. Byte-Addressable Psi Memory & Host Services (`source/subsystems/interpreter/`)
- **`psi_memory.omg` (`PsiMemArena`, ~20 KiB leaf-allocated, 0 overhead on `PsiExecState`):**
  - 16 KiB byte slab (`dirty_bytes` O(dirty) reset) with aligned, bounds-checked LE `u8/u16/u32/u64` loads/stores.
  - Live `Extent` authority: `issue_root`, `split_at` lineage bits, monotonic `attenuate`, sibling `merge`.
  - Cross-frame `PsiRefSlot` borrows (aliasing check, dangling-return `CHK_MEM_DANGLING_REF`), plus record/array/slice/case ops.
  - Component byte/scalar loans (`PsiLoanScope`, in-place home mutation, bounded atomic ranges, `CHK_MEM_LOAN_ENDED`).
  - Runtime access checks (`psi_authorize_field_access`: Read/Take/Write/CompoundMutation/11 Atomic ops, ordering rules, region projection).
  - Cooperative suspension: `ParkOccurrence { namespace, visit }`, `psi_exec_resume_parked`.
- **`psi_host.omg` (`PsiHostEnv`, ~14 KiB leaf-allocated):**
  - Console stdin/stdout/stderr with caps (`CHK_HOST_LIMIT`), monotonic clock/wait budget, mapped VFS (`--run-directories-readonly`/`readwrite`, escape refusal `CHK_HOST_FS_ESCAPE`), dynamic extent alloc/free, and IEEE-754 imports (`f32`/`f64` FMA, 5-case `Classify`).

## 2. Complete Spec CLI Surface (`source/application/cli_spec.omg`)
- Return exact exits: `0=Complete`, `1=Reject`, `2=Incomplete`, `3=InternalFailure`, `64=UsageError`. Reject retired commands (`install`, `update`, `audit`, `inspect-terminal`) with `64`.
- `omega psi inspect`: `--machine`, `--artifact`, `--emit-observation-profile` / `--verify-observation-profile`, `TerminalTraceV1` SHA-256 fingerprints and row groups.
- `omega source parse` (syntax-only, exit `0/1/2`); `omega source rewrite` (refusal, exit `64`).
- Wire `omega packages` (`install`, `update`, `audit --project/--kind`, `--resume`, `--discard-review`, `--offline`, `--details`, `--dangerously-accept-all`) to `omega_package_manager`.
- Enforce `.psi` trust and limits (`--trusted-artifact <hex64>`, `--max-psi-input-bytes`, `--max-psi-output-bytes`).
- Support `omega run` batch cases (`--inputs`/`--input`, `--outputs`, `results.tsv`/`termination.tsv`, `--entry-ram POS=HEX`, `--psi-work-budget`, `--keep`) and build/control flags (`--floor-only`, `--verify`, `--timings`, `--report-file`, `--allow Network/ProgramLaunch`, `--network-peer`, `--program*`).

## 3. Test Suite (`source/application/m27_test.omg`, 10 Positive/Negative Twin Groups)
- G1–G6: memory/`Extent` split/merge, cross-frame refs/records/slices, component loans, access checks, `ParkOccurrence`, host console/clock/VFS/numeric imports.
- G7–G10: `omega psi inspect` / `TerminalTraceV1`, `source parse/rewrite` / `packages`, `.psi` trust / batch `omega run`, compile/Build flags, `0/1/2/3/64` exits.
