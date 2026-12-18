// We encode and validate AArch64 call templates across all four call surfaces:
// - `scalar_call`: internal direct calls (`bl #0`), tail calls (`b #0`), and
//   indirect dynamic dispatch via a selector table (`x16`/`x17`).
// - `normalized_foreign_call`: foreign import calls preceded by `adrp`+`add`
//   callback address materializations and record-field callback insertions.
// - `system_call`: Linux AArch64 `svc #0` sequences with the syscall number
//   materialized into `x8`.
// - `table_call`: indirect calls through an offset in a base-addressed table.
//
// Each encoder pairs its emitted bytes with either an explicit fixup record
// (for unresolved call/callback relocations) or an independent structural
// validator checked against the AArch64 register-constraint catalog.

#[path = "normalized_foreign_call/normalized_foreign_call.rs"]
pub(crate) mod normalized_foreign_call;
pub(crate) mod scalar_call;
pub(crate) mod system_call;
pub(crate) mod table_call;
