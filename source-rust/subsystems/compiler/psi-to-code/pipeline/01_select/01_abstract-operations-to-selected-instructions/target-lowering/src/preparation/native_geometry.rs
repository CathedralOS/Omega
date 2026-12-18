// Supplies closed scalar types (`ModuleTypes`) and re-exports per-catalog structural
// layout caches (`NativeGeometries`, `NativeGeometry`) for stage-04 preparation.
//
// Preparation closes every scalar type it writes into the execution plan through
// `ModuleTypes` so downstream instruction selection never has to query or validate
// which integer widths or scalar types exist. `accepted_types` enforces provenance by
// requiring both `closed.identity() == psi` and pointer equality (`std::ptr::eq`)
// against the exact `TerminalModule` instance admitted by origin admission—clones of
// the same `ClosedTerminalModule` share that pointer, whereas an equal-byte module
// constructed by another owner is refused.
//
// Provenance: unit test lives in `tests.rs`.

pub(crate) use legalized_operations::native_geometry::{NativeGeometries, NativeGeometry};

/// The integer types the accepted module retains.
///
/// Preparation closes every scalar it writes into the plan here, so the
/// plan carries only closed types and selection never asks which types
/// exist. Only the exact module origin admission used can supply these:
/// see [`accepted_types`].
#[derive(Debug, Clone)]
pub struct ModuleTypes(terminal_codec::ClosedTypeCatalog);

impl ModuleTypes {
    pub(crate) fn integer(
        &self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Option<semantic_vocabulary::ClosedIntegerType> {
        self.0.integer(integer).ok()
    }

    pub(crate) fn scalar(
        &self,
        scalar: semantic_vocabulary::ScalarType,
    ) -> Option<semantic_vocabulary::ClosedScalarType> {
        self.0.scalar(scalar).ok()
    }

    /// Whether a closed type the plan states is one the module retains.
    pub(crate) fn retains(&self, scalar: semantic_vocabulary::ClosedScalarType) -> bool {
        self.scalar(scalar.as_checking()) == Some(scalar)
    }

    /// The types a unit fixture's own closed module retains.
    #[cfg(test)]
    pub(crate) fn of(closed: &terminal_codec::ClosedTerminalModule) -> Self {
        Self(closed.closed_types().clone())
    }
}

/// The accepted module's retained types. The module must be the exact one
/// origin admission used; clones of the retained owner share that
/// immutable module, and a module with equal bytes but another owner is
/// refused.
pub fn accepted_types(
    closed: &terminal_codec::ClosedTerminalModule,
    psi: terminal_psi::TerminalPsiIdentity,
    module: &terminal_psi::TerminalModule,
) -> Option<ModuleTypes> {
    (closed.identity() == psi && std::ptr::eq(closed.module(), module))
        .then(|| ModuleTypes(closed.closed_types().clone()))
}

#[cfg(test)]
mod tests;
