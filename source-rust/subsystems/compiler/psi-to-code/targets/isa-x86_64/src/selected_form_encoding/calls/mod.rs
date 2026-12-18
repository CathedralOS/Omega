//! Call, table-call, system-call, and normalized foreign-call templates.

// x86-64 call-site encoding and validation across all four call families.
//
// Each submodule owns one call mechanism and pairs canonical machine-code
// emission with validation against `target_x86_64` effects or the canonical
// register constraint catalog:
// - `scalar_call`: direct internal `call rel32`, tail `jmp rel32`, and dynamic
//   indirect calls through a selector offset in `r11`.
// - `table_call`: indirect calls loaded from a table register into `r11`.
// - `system_call`: Linux `syscall` supervisor calls with `rax` call-number setup.
// - `normalized_foreign_call`: ABI-normalized foreign calls with RIP-relative
//   private callback-address materialization prologues and relocation metadata.

#[path = "normalized_foreign_call/normalized_foreign_call.rs"]
pub(crate) mod normalized_foreign_call;
pub(crate) mod scalar_call;
pub(crate) mod system_call;
pub(crate) mod table_call;
