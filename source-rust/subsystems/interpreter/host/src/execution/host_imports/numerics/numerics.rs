// We group the scalar numeric, C-word, C-string, integer-parsing, and fixed-word
// C-record host import adapters alongside the shared scalar byte codec
// (`scalar_codec`) and single-field word-envelope helpers (`native_word`,
// `scalar_record`).
//
// Each adapter validates its normalized platform locator, declaration signature,
// and calling-convention ABI plan at admission time. Execution runs in safe Rust
// over copied scalars or captured boundary storage, so nothing touched by these
// adapters outlives the call or reaches ambient host state.

pub(super) mod affine_transform;
pub(super) mod c_integer_word;
pub(super) mod c_string_length;
pub(super) mod integer_division;
pub(super) mod integer_parsing;
pub(super) mod native_word;
pub(super) mod scalar_codec;
pub(super) mod scalar_record;
