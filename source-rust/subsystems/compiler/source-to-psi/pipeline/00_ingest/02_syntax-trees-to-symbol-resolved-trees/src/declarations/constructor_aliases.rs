//! A constructor written through a transparent alias uses the alias's selected
//! expansion. Its fields and cases belong to the underlying data declaration.

use super::declaration_selection::ConstantSelection;
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionNode, TableDestructurePattern, TableStructLiteral};
use syntax_trees::identifier::{Identifier, JoinedSyntaxPath};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) struct SelectedAlias {
    pub(super) carrier: Identifier,
    pub(super) case: Option<Identifier>,
    pub(super) declaration: source_text::SourceSpan,
}

/// Constructors and pattern heads share the same authored path. A rewritten
/// head can come from another source, so keep its original lookup coordinates.
pub(super) fn constructor_path_name(
    syntax: &SyntaxTrees,
    path: HandleSpan<Identifier>,
) -> Option<Identifier> {
    let members = syntax.expressions.identifier_path_members(path);
    let mut location = members.first()?.source_span();
    let last = members.last()?.source_span();
    if location.source_id == last.source_id {
        return Some(Identifier::from_path(syntax, members));
    }
    location.span.end = last.span.end;
    Some(Identifier::new(members.joined_path_in(syntax), location))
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
    let Some(name) = constructor_path_name(syntax, *members) else {
        return;
    };
    let Some((owner, case)) = expanded(syntax, selection, pattern.application_type, &name) else {
        return;
    };
    let mut members = HandleSpan::empty();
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

#[test]
fn constructor_names_retain_exact_paths_and_normalize_spaced_paths() {
    use source_text::{SourceId, SourceSpan, Span};
    use std::sync::Arc;

    let source_id = SourceId(17);
    let mut syntax = SyntaxTrees::new(source_id);
    let text: Arc<str> = Arc::from("Queue::Ready Queue :: Ready");
    let source = syntax.text.retain(text.clone());
    let location = |start, end| SourceSpan::new(source_id, Span::new(start, end));
    let member = |start, end| Identifier::source_backed(source, location(start, end));
    let mut path = HandleSpan::empty();
    assert!(constructor_path_name(&syntax, path).is_none());
    for name in [member(0, 5), member(7, 12)] {
        syntax
            .expressions
            .append_identifier_path_member_to_span(&mut path, name);
    }
    let exact = constructor_path_name(&syntax, path).unwrap();
    assert!(std::ptr::eq(exact.as_str(&syntax), &text[..12]));
    assert_eq!(exact.source_span(), location(0, 12));

    let mut spaced = HandleSpan::empty();
    for name in [member(13, 18), member(22, 27)] {
        syntax
            .expressions
            .append_identifier_path_member_to_span(&mut spaced, name);
    }
    let normalized = constructor_path_name(&syntax, spaced).unwrap();
    assert_eq!(normalized.as_str(&syntax), "Queue::Ready");
    assert_eq!(normalized.source_span(), location(13, 27));
}
