// Groups the error types for x86-64 64-bit integer immediate materialization
// forms (`mov r32, imm32` zero-extended and `mov r64, imm32` sign-extended).
// The byte emission for `MaterializeI64` itself lives in `scalar_forms.rs`.

pub(crate) mod mov_r32_imm32;
pub(crate) mod mov_r64_imm32_sign_extended;
