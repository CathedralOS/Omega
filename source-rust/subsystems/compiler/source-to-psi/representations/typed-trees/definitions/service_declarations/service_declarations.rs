/*
Boundary service declarations say which calls a provider promises to implement.
We keep those contracts independent of target calling plans, retaining each exact
typed declaration and application for later provider selection.
*/

mod inventory_records;
mod memberships;

pub fn service_declaration_scope(
    typed: &crate::source_state::TypedTrees,
    owner: symbols::SymbolHandle,
) -> Result<source_provenance::DependencyScope, &'static str> {
    if typed.symbols.source_files().next().is_none() {
        // Without source files there are no scoped source instances to choose.
        return Ok(source_provenance::DependencyScope::default());
    }
    let span = typed
        .symbols
        .symbol_provenance_source_span(owner)
        .ok_or("boundary declaration lost its retained source provenance")?;
    let file = typed
        .symbols
        .source_file(span)
        .ok_or("boundary declaration provenance has no retained source file")?;
    Ok(file.dependency_scope)
}

pub fn service_declaration_commitment(
    typed: &crate::source_state::TypedTrees,
    owner: &crate::source_state::trait_definition::TraitDefinition,
) -> Result<[u8; 32], diagnostics::Diagnostic> {
    // The declaration's actual source instance selects its checking context.
    // This describes the complete service; it grants no execution permission.
    let scope = service_declaration_scope(typed, owner.symbol).map_err(|message| {
        diagnostics::Diagnostic::error(message)
            .with_refusal_kind(diagnostics::TypingRefusalKind::ServiceCatalogInvalid)
    })?;
    Ok(
        crate::source_state::service_declarations::projection::from_typed(
            crate::source_state::provider_declarations::ProviderPlanningContext::new(typed, scope),
            owner,
        )?
        .declaration
        .declaration_commitment(),
    )
}

pub mod provider_declarations;

pub mod projection;
pub use projection::ProjectedServiceSurface;
pub(crate) mod catalog;
pub mod signatures;
pub use catalog::{
    PreparedServiceCatalog, PreparedServiceDeclaration, PreparedServiceRequirement,
    PreparedServiceSurface, RetainedServiceSurface, ServiceCatalog, exact_identity,
};

// Nominal declaration coordinates only; this carries no source tree or proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ProviderSchemaDeclaration {
    BoundaryTrait(symbols::SymbolHandle),
    BoundaryRequirement(symbols::SymbolHandle),
    BoundaryOperator(symbols::SymbolHandle),
    SealedAccessor(symbols::SymbolHandle),
}

impl ProviderSchemaDeclaration {
    pub const fn symbol(self) -> symbols::SymbolHandle {
        match self {
            Self::BoundaryTrait(symbol)
            | Self::BoundaryRequirement(symbol)
            | Self::BoundaryOperator(symbol)
            | Self::SealedAccessor(symbol) => symbol,
        }
    }
}
