// Re-export facade for source-to-psi representations shared with Build and
// external tooling.
//
// Exposes `publication` and `PublishedTargetProgram` alongside the upstream
// `prepared_source`, `source_declarations`, `source_symbol_table`, and
// `typed_trees` representation modules so downstream callers can inspect
// published target metadata and source state from one entrance.

pub mod publication;
mod published_target_program;
pub use published_target_program::{
    PublishedTargetProgram, RuntimeNominalIdentity, RuntimeNominalOwner,
    RuntimePermissionDeclarations, RuntimeServiceDeclaration, RuntimeServiceRequirementDeclaration,
};

pub use prepared_source::ConstantRead;
pub use source_declarations::declaration_selection;
pub use source_symbol_table::{source_inputs, source_symbols};
pub use typed_trees::source_state;
