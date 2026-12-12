//! Give references inside a data declaration the same lexical names as its
//! hoisted declarations. Inner scopes finish first. Membership facts retain
//! the same selection whether the parser stored a simple fact or a Boolean
//! expression combining several facts.

use super::owner::{DataOwner, HiddenParameters};
use arena::PagedArenaFrontier;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionFrontier, ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, ProofFact};
use syntax_trees::types::{TypeReferenceFrontier, TypeReferenceHandle, TypeReferenceNode};

#[derive(Default)]
pub(super) struct NestedData {
    pub(super) declarations: Vec<Item>,
    pub(super) qualified_types: Vec<TypeReferenceHandle>,
    qualified_constructors: Vec<ExpressionHandle>,
    hidden_scopes: Vec<(
        TypeReferenceFrontier,
        TypeReferenceFrontier,
        HiddenParameters,
    )>,
}

pub(super) struct ScopeStart {
    types: TypeReferenceFrontier,
    expressions: ExpressionFrontier,
    facts: PagedArenaFrontier<ProofFact>,
}

impl ScopeStart {
    pub(super) fn at(syntax: &SyntaxTrees) -> Self {
        Self {
            types: syntax.type_references.node_count(),
            expressions: syntax.expressions.frontier(),
            facts: syntax.items.proof_fact_frontier(),
        }
    }
}

impl NestedData {
    /// Inner declarations finish first. A sibling reference selects the enclosing
    /// arguments visible at the reference even if its own declaration shadows one.
    pub(super) fn finish_scope(
        &mut self,
        syntax: &SyntaxTrees,
        start: &ScopeStart,
        hidden: HiddenParameters,
    ) {
        if !hidden.names.is_empty() {
            self.hidden_scopes
                .push((start.types, syntax.type_references.node_count(), hidden));
        }
    }

    pub(super) fn qualify_names(
        &mut self,
        syntax: &mut SyntaxTrees,
        start: ScopeStart,
        scope: &DataOwner,
        names: &[Identifier],
    ) {
        if names.is_empty() {
            return;
        }
        let owner = scope.qualified.as_str(syntax);
        let applied = scope.requires_arguments(syntax);
        let names: Vec<_> = names.iter().map(|name| name.as_str(syntax)).collect();
        let qualify = |name: &Identifier, head: &str| {
            names.contains(&head).then(|| {
                Identifier::new(
                    format!("{owner}::{}", name.as_str(syntax)),
                    name.source_span(),
                )
            })
        };
        let joined = |name: &Identifier| {
            let text = name.as_str(syntax);
            qualify(name, text.split("::").next().unwrap_or(text))
        };
        // A path retains separate identifiers. Once its head is qualified,
        // it cannot match another scope's single-segment declaration name.
        let path = |members: &[Identifier]| {
            let first = members.first()?;
            qualify(first, first.as_str(syntax))
        };

        let mut types = Vec::new();
        for (handle, node) in syntax.type_references.iter_type_references() {
            if !start.types.contains(handle) || self.qualified_types.contains(&handle) {
                continue;
            }
            let head_name = match node {
                TypeReferenceNode::Named(name)
                | TypeReferenceNode::Generic {
                    base_name: name, ..
                } => name,
                TypeReferenceNode::ConstructorCarrier(selection)
                | TypeReferenceNode::StaticSelection(selection) => {
                    let Some(head) = selection.path.first() else {
                        continue;
                    };
                    head
                }
                _ => continue,
            };
            if let Some(qualified) = joined(head_name) {
                let span = head_name.source_span();
                let mut node = node.clone();
                if !applied {
                    match &mut node {
                        TypeReferenceNode::Named(name)
                        | TypeReferenceNode::Generic {
                            base_name: name, ..
                        } => *name = qualified,
                        TypeReferenceNode::ConstructorCarrier(selection)
                        | TypeReferenceNode::StaticSelection(selection) => {
                            if let Some(head) = selection.path.first_mut() {
                                *head = qualified;
                            }
                        }
                        _ => unreachable!("matched nominal type reference above"),
                    }
                }
                types.push((handle, node, span));
            }
        }

        let mut constructors = Vec::new();
        let mut expression_paths = Vec::new();
        for (handle, node) in syntax.expressions.iter_expressions() {
            if !start.expressions.contains(handle) {
                continue;
            }
            let members = match node {
                ExpressionNode::Membership(test) => test.domain,
                ExpressionNode::Name { members, .. } if members.len() > 1 => *members,
                ExpressionNode::StructLiteral(literal) => {
                    if !self.qualified_constructors.contains(&handle)
                        && let Some(qualified) = joined(&literal.constructor_name)
                    {
                        let mut literal = literal.clone();
                        literal.constructor_name = qualified;
                        constructors.push((handle, literal));
                    }
                    continue;
                }
                _ => continue,
            };
            if let Some(head) = path(syntax.expressions.identifier_path_members(members)) {
                expression_paths.push((members, head));
            }
        }

        let fact_paths: Vec<_> = syntax
            .items
            .proof_facts_from(start.facts)
            .filter_map(|fact| {
                let ProofFact::Membership(test) = fact else {
                    return None;
                };
                let head = path(syntax.items.identifier_path_members(test.domain))?;
                Some((test.domain, head))
            })
            .collect();

        for (handle, node, span) in types {
            let node = if applied {
                let hidden = self
                    .hidden_scopes
                    .iter()
                    .find(|(start, end, _)| start.contains(handle) && !end.contains(handle))
                    .map(|(_, _, hidden)| hidden);
                let leaf = node
                    .nominal_selection(&syntax.type_references)
                    .expect("a nested type name has a nominal head");
                let path = scope.applied_member(syntax, leaf, span, hidden);
                if matches!(node, TypeReferenceNode::ConstructorCarrier(_)) {
                    TypeReferenceNode::ConstructorCarrier(Box::new(path))
                } else {
                    TypeReferenceNode::StaticSelection(Box::new(path))
                }
            } else {
                node
            };
            syntax.type_references.replace_type_reference(handle, node);
            self.qualified_types.push(handle);
        }
        for (handle, literal) in constructors {
            syntax
                .expressions
                .replace_expression(handle, ExpressionNode::StructLiteral(literal));
            self.qualified_constructors.push(handle);
        }
        for (members, head) in expression_paths {
            syntax.expressions.identifier_path_members_mut(members)[0] = head;
        }
        for (members, head) in fact_paths {
            syntax.items.identifier_path_members_mut(members)[0] = head;
        }
    }
}
