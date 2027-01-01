// Rewrites unqualified references inside a `data` declaration's arena frontier
// to the hoisted `Owner::Name` spellings once each inner scope finishes.

use super::owner::{DataOwner, HiddenParameters};
use arena::PagedArenaFrontier;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionFrontier, ExpressionHandle, ExpressionNode};
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, ProofFact};
use syntax_trees::types::{TypeReferenceFrontier, TypeReferenceHandle, TypeReferenceNode};

#[derive(Default)]
pub(super) struct NestedData {
    pub(super) declarations: Vec<Item>, // Hoisted nested `data` and type-alias items in parse order.
    pub(super) qualified_types: Vec<TypeReferenceHandle>, // Handles already rewritten by an inner scope so enclosing scopes skip them.
    qualified_constructors: Vec<ExpressionHandle>, // Struct-literal handles already qualified by an inner scope.
    hidden_scopes: Vec<(
        // `(start, end, hidden)` type-reference ranges where an inner declaration shadowed an ancestor binder.
        TypeReferenceFrontier,
        TypeReferenceFrontier,
        HiddenParameters,
    )>,
}

pub(super) struct ScopeStart {
    types: TypeReferenceFrontier, // Arena watermark before parsing this `data` scope's type references.
    expressions: ExpressionFrontier, // Arena watermark before parsing this `data` scope's expressions.
    facts: PagedArenaFrontier<ProofFact>, // Arena watermark before parsing this `data` scope's proof facts.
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

fn nominal_head(node: &TypeReferenceNode) -> Option<&Identifier> {
    match node {
        TypeReferenceNode::Named(name)
        | TypeReferenceNode::Generic {
            base_name: name, ..
        } => Some(name),
        TypeReferenceNode::ConstructorCarrier(selection)
        | TypeReferenceNode::StaticSelection(selection) => selection.path.first(),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

fn qualified_name(syntax: &SyntaxTrees, owner: &Identifier, name: &Identifier) -> Identifier {
    Identifier::new(
        format!("{}::{}", owner.as_str(syntax), name.as_str(syntax)),
        name.source_span(),
    )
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
        let applied = scope.requires_arguments(syntax);
        let names: Vec<_> = names.iter().map(|name| name.as_str(syntax)).collect();
        let matches_head = |name: &Identifier| {
            let Some(path) = name.locator(syntax) else {
                return false;
            };
            path.alias.is_none()
                && names.contains(&path.namespace().map_or(path.declaration, |(head, _)| head))
        };
        // A path retains separate identifiers. Once its head is qualified,
        // it cannot match another scope's single-segment declaration name.
        let path = |members: &[Identifier]| {
            let first = members.first()?;
            names
                .contains(&first.as_str(syntax))
                .then(|| qualified_name(syntax, &scope.qualified, first))
        };

        // The arena visits each handle once. Only earlier scopes can have
        // qualified it already. Keep this scope's work in the same handle list.
        let previous_types = self.qualified_types.len();
        for (handle, node) in syntax.type_references.iter_type_references() {
            if start.types.contains(handle)
                && nominal_head(node).is_some_and(matches_head)
                && !self.qualified_types[..previous_types].contains(&handle)
            {
                self.qualified_types.push(handle);
            }
        }

        let mut constructors = Vec::new();
        let mut expression_paths = Vec::new();
        for (handle, node) in syntax.expressions.iter_expressions() {
            if !start.expressions.contains(handle) {
                continue;
            }
            let members = match node {
                ExpressionNode::Membership(membership_handle) => {
                    syntax.expressions.membership(*membership_handle).domain
                }
                ExpressionNode::Name { members, .. } if members.len() > 1 => *members,
                ExpressionNode::StructLiteral(literal_handle) => {
                    let literal = syntax.expressions.struct_literal(*literal_handle);
                    if !self.qualified_constructors.contains(&handle)
                        && matches_head(&literal.constructor_name)
                    {
                        let mut literal = literal.clone();
                        literal.constructor_name =
                            qualified_name(syntax, &scope.qualified, &literal.constructor_name);
                        constructors.push((handle, literal));
                    }
                    continue;
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => continue,
            };
            if let Some(head) = path(syntax.expressions.identifier_path_members(members)) {
                expression_paths.push((handle, head));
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

        for &handle in &self.qualified_types[previous_types..] {
            let node = syntax.type_references.type_reference(handle);
            let head = nominal_head(node).expect("matched a nominal head");
            let node = if applied {
                let carrier = matches!(node, TypeReferenceNode::ConstructorCarrier(_));
                let hidden = self
                    .hidden_scopes
                    .iter()
                    .find(|(start, end, _)| start.contains(handle) && !end.contains(handle))
                    .map(|(_, _, hidden)| hidden);
                let leaf = node
                    .nominal_selection(&syntax.type_references)
                    .expect("a nested type name has a nominal head");
                let path = scope.applied_member(syntax, leaf, head.source_span(), hidden);
                if carrier {
                    TypeReferenceNode::ConstructorCarrier(std::sync::Arc::new(path))
                } else {
                    TypeReferenceNode::StaticSelection(std::sync::Arc::new(path))
                }
            } else {
                let qualified = qualified_name(syntax, &scope.qualified, head);
                let mut node = node.clone();
                match &mut node {
                    TypeReferenceNode::Named(name)
                    | TypeReferenceNode::Generic {
                        base_name: name, ..
                    } => *name = qualified,
                    TypeReferenceNode::ConstructorCarrier(selection)
                    | TypeReferenceNode::StaticSelection(selection) => {
                        std::sync::Arc::make_mut(selection).path_mut()[0] = qualified
                    }
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => unreachable!("matched a nominal head"),
                }
                node
            };
            syntax.type_references.replace_type_reference(handle, node);
        }
        for (handle, literal) in constructors {
            let literal_handle = syntax.expressions.insert_struct_literal(literal);
            syntax
                .expressions
                .replace_expression(handle, ExpressionNode::StructLiteral(literal_handle));
            self.qualified_constructors.push(handle);
        }
        for (handle, head) in expression_paths {
            syntax.expressions.qualify_path_head(handle, head);
        }
        for (members, head) in fact_paths {
            syntax.items.identifier_path_members_mut(members)[0] = head;
        }
    }
}
