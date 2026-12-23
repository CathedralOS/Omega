// Admits Build `ProviderSelection` requests over frozen syntax and resolved side-tables.

use crate::compile_product::provider_declarations::{
    SideTableProviderSelection, collect_product_provider_selections_from_side_tables,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use diagnostics::Diagnostic;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Admits `BuildOperation::ProviderSelection` requests over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
pub fn admit_product_provider_requests_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    names: crate::compile_product::ProductNames<'_>,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    collect_product_provider_selections_from_side_tables(
        syntax,
        dense_index,
        resolved,
        names,
        activation,
        declared,
        executed,
        BuildOperation::ProviderSelection,
    )
}
