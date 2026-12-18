// We encode and validate AArch64 relative control-flow instructions:
// - `branch_forms`: `b.cond`, `cbz`/`cbnz`, and fused `cmp #0` + `b.ne` -> `cbnz`,
//   each supporting both single-word signed `imm19` (±1 MiB) and two-word
//   widened inverted-branch + `b imm26` (±128 MiB) relaxation forms.
// - `jump`: unconditional `b imm26` relative jumps.

pub(crate) mod branch_forms;
pub(crate) mod jump;
