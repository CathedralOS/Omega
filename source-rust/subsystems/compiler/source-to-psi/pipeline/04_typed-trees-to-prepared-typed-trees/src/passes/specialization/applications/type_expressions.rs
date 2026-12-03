//! Calls in a computed type operand select the same specialization as calls in a body.

use super::sites::Site;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::references::collect_authored_program_type_occurrences;
use crate::source_state::types::TypeReferenceNode;
use crate::source_state::{SubtreeEdges, TypedTrees};
use std::collections::HashSet;
use symbols::SymbolHandle;

pub(super) fn call_sites(program: &TypedTrees) -> Vec<(SymbolHandle, Site)> {
    let mut sites = Vec::new();
    let mut roots = HashSet::new();
    let mut seen = HashSet::new();
    for occurrence in collect_authored_program_type_occurrences(program) {
        let TypeReferenceNode::ConstExpression(root) = program
            .type_reference_table
            .type_reference(occurrence.reference)
        else {
            continue;
        };
        if roots.insert(*root) {
            program.subtree_for_each(*root, SubtreeEdges::default(), |handle, node| {
                if let ExpressionNode::Call(call) = node
                    && !call.machine_arguments.is_empty()
                    && seen.insert(handle)
                {
                    sites.push((occurrence.lexical_owner, Site::Expression(handle)));
                }
            });
        }
    }
    sites
}
