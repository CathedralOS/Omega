//! A constructor written through a transparent alias uses the alias's selected
//! expansion. Its fields and cases belong to the underlying data declaration.

use super::declaration_selection::ConstantSelection;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::TableStructLiteral;
use syntax_trees::identifier::Identifier;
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
    let application = literal.application_type;
    if !application.is_valid() {
        return None;
    }
    let alias = selected(syntax, selection, application, &literal.constructor_name)?;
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
    let mut lookup =
        selection.data_lookup_path_for_declaration(syntax, &declaration.name, &alias.carrier)?;
    if let Some(case) = alias.case {
        lookup.push_str("::");
        lookup.push_str(case.as_str(syntax));
    }
    Some(Identifier::new(
        lookup,
        literal.constructor_name.source_span(),
    ))
}
