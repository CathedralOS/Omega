// Auxiliary types, operand projections, match-pattern macros, and whole-module
// traversal helpers for `OperationKind` and `OperationResult`. Splitting these
// out keeps `machines/operation.rs` focused on the core enum definition while
// giving lowering, checking, and codegen shared, exhaustive operand walkers
// (`operation_arguments`), compact result wrappers (`operation_result`),
// storage/view operand types (`operands`, `record_field`, `scalar_case_field`),
// shared match-arm macros (`operation_patterns`), and module-level machine
// reachability queries (`instructions`).

//! Machine operations, instructions, operands, arguments, patterns, results, and field helpers.

pub(crate) mod instructions;
pub(crate) mod operands;
pub(crate) mod operation_arguments;
pub(crate) mod operation_patterns;
pub(crate) mod operation_result;
pub(crate) mod record_field;
pub(crate) mod scalar_case_field;
