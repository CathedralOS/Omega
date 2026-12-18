//! Conditional branch and unconditional jump encodings.

// PC-relative control-transfer encoders and validators for x86-64.
//
// `branch_forms` handles conditional `jcc` encodings in both 2-byte short
// (`rel8`) and 6-byte near (`rel32`) forms; `jump` handles unconditional
// 5-byte near `jmp rel32`. Both validate the canonical register model,
// alternative key, and signed displacement bounds before emitting or
// checking exact bytes.

pub(crate) mod branch_forms;
pub(crate) mod jump;
