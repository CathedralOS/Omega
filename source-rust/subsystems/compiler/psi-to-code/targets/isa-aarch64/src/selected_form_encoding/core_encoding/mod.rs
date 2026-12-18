// We provide the core building blocks for AArch64 selected-form encoding:
// - `enc`: low-level AArch64 instruction-word constructors, condition-code
//   constants, and stack-allocated `WordBuf` byte packing.
// - `encoding_types`: validated encoding wrapper, effect footprint, and error
//   variants shared across all form encoders.
// - `movn_materialization`: canonical 1-to-4-word 64-bit constant materialization.
// - `plan_words`: small symbolic-label assembler for multi-word branchy forms.
// - `selected_forms`: top-level dispatch, scalar/saturating word emission, and
//   machine-effect footprint derivation.

pub(crate) mod enc;
pub(crate) mod encoding_types;
pub(crate) mod movn_materialization;
pub(crate) mod plan_words;
pub(crate) mod selected_forms;
