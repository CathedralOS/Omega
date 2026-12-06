//! A constructor written through a transparent alias uses the alias's selected
//! expansion. Its fields and cases belong to the underlying data declaration.

use super::declaration_selection::ConstantSelection;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionNode, TableDestructurePattern, TableStructLiteral};
use syntax_trees::identifier::{Identifier, JoinedSyntaxPath};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) struct SelectedAlias {
    pub(super) carrier: Identifier,
    pub(super) case: Option<Identifier>,
    pub(super) declaration: source_text::SourceSpan,
}

pub(super) fn selected(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection<'_>,
    expected: TypeReferenceHandle,
    authored: &Identifier,
) -> Option<SelectedAlias> {
    let (carrier, case) = if selection.type_alias_source(syntax, authored).is_some() {
        (authored.clone(), None)
    } else {
        let (prefix, case) = authored.as_str(syntax).rsplit_once("::")?;
        let mut span = authored.source_span();
        span.span.end = span.span.start + prefix.len();
        (
            Identifier::new(prefix, span),
            Some(Identifier::new(case, authored.trailing_span(case.len()))),
        )
    };
    let declaration = selection.type_alias_source(syntax, &carrier)?;
    let mut origins = syntax
        .type_references
        .type_alias_applications(expected)
        .filter(|origin| origin.declaration == declaration);
    origins.next()?;
    if origins.next().is_some() {
        return None;
    }
    Some(SelectedAlias {
        carrier,
        case,
        declaration,
    })
}

pub(super) fn expanded_literal_name(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection<'_>,
    literal: &TableStructLiteral,
) -> Option<Identifier> {
    let (carrier, case) = expanded(
        syntax,
        selection,
        literal.application_type,
        &literal.constructor_name,
    )?;
    let mut name = carrier.as_str(syntax).to_owned();
    if let Some(case) = case {
        name.push_str("::");
        name.push_str(case.as_str(syntax));
    }
    Some(Identifier::new(
        name,
        literal.constructor_name.source_span(),
    ))
}

/// An explicitly applied structural head selects its fields and cases on the
/// same alias expansion as a constructor, including an expansion with no fields.
pub(super) fn expand_pattern_head(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection<'_>,
    pattern: &TableDestructurePattern,
) {
    if !pattern.application_type.is_valid() || !pattern.head.is_valid() {
        return;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(pattern.head)
    else {
        return;
    };
    let path = syntax.expressions.identifier_path_members(*members);
    let Some((first, last)) = path.first().zip(path.last()) else {
        return;
    };
    let mut span = first.source_span();
    span.span.end = last.source_span().span.end;
    let name = Identifier::new(path.joined_path_in(syntax), span);
    let Some((owner, case)) = expanded(syntax, selection, pattern.application_type, &name) else {
        return;
    };
    let mut members = arena::HandleSpan::empty();
    for member in std::iter::once(owner).chain(case) {
        syntax
            .expressions
            .append_identifier_path_member_to_span(&mut members, member);
    }
    syntax.expressions.replace_expression(
        pattern.head,
        ExpressionNode::Name {
            members,
            application: None,
        },
    );
}

fn expanded(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection<'_>,
    application: TypeReferenceHandle,
    authored: &Identifier,
) -> Option<(Identifier, Option<Identifier>)> {
    if !application.is_valid() {
        return None;
    }
    let alias = selected(syntax, selection, application, authored)?;
    let mut reference = application;
    let carrier = loop {
        match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => break name,
            TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
            _ => return None,
        }
    };
    let declaration = selection.data(syntax, carrier).ok()?;
    let lookup =
        selection.data_lookup_path_for_declaration(syntax, &declaration.name, &alias.carrier)?;
    Some((
        Identifier::new(lookup, alias.carrier.source_span()),
        alias.case,
    ))
}
