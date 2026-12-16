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

#[cfg(test)]
mod tests {
    use super::resolve_to_side_table;
    use crate::resolver::ResolutionRequest;
    use arena::HandleSpan;
    use source_text::{SourceId, SourceSpan, Span};
    use symbol_resolved_trees::side_table::ResolveRefusalKind;
    use syntax_trees::SyntaxTrees;
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{Item, Machine, State, TraitDefinition};
    use syntax_trees::types::TypeReferenceNode;

    fn make_ident(text: &str, source_id: SourceId) -> Identifier {
        let span = SourceSpan::new(source_id, Span::new(0, text.len()));
        Identifier::new(text, span)
    }

    #[test]
    fn service_reach_resolves_transitively_loaded_public_trait_and_refuses_unknown_or_private() {
        let run_case = |reach_name: &str, trait_is_public: bool| {
            let auth_source = SourceId(1);
            let app_source = SourceId(2);
            let mut syntax = SyntaxTrees::new(app_source);

            let trait_name = make_ident("ClockObservation", auth_source);
            syntax.push_root_item(Item::Trait(TraitDefinition {
                is_boundary: true,
                is_public: trait_is_public,
                name: trait_name,
                lifetime_parameters: Vec::new(),
                type_parameters: HandleSpan::empty(),
                conformance_bounds: Vec::new(),
                parents: HandleSpan::empty(),
                requires: HandleSpan::empty(),
                machines: HandleSpan::empty(),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines: None,
                refinement_clauses: Vec::new(),
            }));

            let reach_ident = make_ident(reach_name, app_source);
            let reach_ref = syntax
                .type_references
                .insert(TypeReferenceNode::Named(reach_ident));
            let reach_slot = syntax
                .type_references
                .append_type_reference_handle(reach_ref);
            let reach_span = HandleSpan::from_parts(reach_slot, 1);

            let state_name = make_ident("run_main", app_source);
            let state = syntax.items.insert_state(&State {
                name: state_name.clone(),
                ..Default::default()
            });
            let state_slot = syntax.items.append_state_handle(state);
            let states = HandleSpan::from_parts(state_slot, 1);
            syntax.push_root_item(Item::Machine(Machine {
                name: state_name,
                service_reaches: reach_span,
                states,
                ..Default::default()
            }));

            resolve_to_side_table(ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
                retained_base: None,
            })
        };

        // Positive: bare `reaches ClockObservation` resolves against a public boundary trait
        // loaded in another source module without requiring a direct file alias.
        let pos = run_case("ClockObservation", true);
        assert!(
            pos.is_ok(),
            "transitively loaded public authority trait must resolve in reaches: {:?}",
            pos.side_table.refusals()
        );

        // Negative twin 1: unknown authority name must fail closed with UndeclaredType.
        let neg_unknown = run_case("UnknownAuthority", true);
        assert!(
            neg_unknown
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredType),
            "unknown authority in reaches must be refused with UndeclaredType"
        );

        // Negative twin 2: non-public trait in another module must NOT resolve transitively.
        let neg_private = run_case("ClockObservation", false);
        assert!(
            neg_private
                .side_table
                .refusals()
                .iter()
                .any(|refusal| refusal.kind == ResolveRefusalKind::UndeclaredType),
            "private trait in another module must fail closed with UndeclaredType in reaches"
        );
    }
}
