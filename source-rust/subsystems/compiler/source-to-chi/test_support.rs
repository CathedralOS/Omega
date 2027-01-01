// Re-exports raw stage crates and fixture helpers so tests can build and inspect
// intermediate representations directly.
pub use chi_to_lowered_program as lowering;
pub use lowered_program_to_checked_program as checking;
pub use prepared_typed_trees_to_chi as extraction;
pub use source_lexer as lexing;
pub use source_parser as parsing;
pub use symbol_resolved_trees_to_typed_trees as typing;
pub use syntax_trees_to_symbol_resolved_trees as resolution;
pub use typed_trees_to_prepared_typed_trees as preparation;

#[cfg(test)]
#[path = "../../../../tests/support/fixture_repository.rs"]
pub(crate) mod fixture_repository;
#[cfg(test)]
#[path = "../../../../tests/support/frontend_operations.rs"]
pub(crate) mod frontend_fixture;
