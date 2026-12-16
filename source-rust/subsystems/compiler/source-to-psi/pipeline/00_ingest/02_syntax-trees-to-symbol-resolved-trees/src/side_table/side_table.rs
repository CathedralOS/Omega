//! Additive zero-copy Stage 02 resolver populating [`ResolvedSideTable`] over
//! frozen [`SyntaxTrees`] via [`DenseSyntaxIndex`].
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve_syntax.omg`:
//! - Moves [`SyntaxTrees`] zero-copy into [`ResolvedSyntaxProgram`].
//! - Pre-sizes dense sentinel side-tables (`expr_syms`, `type_syms`, `item_syms`, `local_syms`)
//!   in O(1) from [`DenseSyntaxIndex`].
//! - Uses flat dense arrays and sorted sparse vectors with zero `HashMap`/`BTreeMap`.
//! - Fails closed by recording structured [`ResolveRefusal`] entries in `side_table.resolve_refusals`.

mod bodies;
mod declarations;
mod symbols;

use crate::resolver::ResolutionRequest;
use symbol_resolved_trees::side_table::ResolvedSyntaxProgram;
use symbols::SideTableSymbolIndex;

/// Resolve a [`ResolutionRequest`] directly into a zero-copy [`ResolvedSyntaxProgram`]
/// without cloning or mutating syntax nodes.
///
/// Callers check [`ResolvedSyntaxProgram::is_ok`] and inspect
/// `program.side_table.refusals()` for fail-closed Stage 02 resolution diagnostics.
pub fn resolve_to_side_table(request: ResolutionRequest) -> ResolvedSyntaxProgram {
    let ResolutionRequest {
        syntax,
        sources,
        top_level_bindings,
        retained_base: _,
    } = request;

    let mut program = ResolvedSyntaxProgram::from_syntax_trees(syntax);
    let mut symbol_index = SideTableSymbolIndex::new();

    declarations::index_file_aliases(
        &mut program,
        &mut symbol_index,
        sources.as_deref(),
        &top_level_bindings,
    );
    declarations::index_all_declarations(&mut program, &mut symbol_index);
    bodies::resolve_all_bodies(&mut program, &mut symbol_index);

    program
}
