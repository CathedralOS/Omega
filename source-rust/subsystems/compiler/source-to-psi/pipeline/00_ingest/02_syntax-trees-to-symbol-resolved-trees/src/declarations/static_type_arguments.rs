//! Convert the operands of a scoped source selection to type references. Each
//! application belongs to the declaration immediately before its argument list.

use super::declaration_selection::{ConstantSelection, GenericParameterRole, RootHeaders};
use diagnostics::{Diagnostic, ResolutionRefusalKind};
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionNode, StaticMachineArgument};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) fn joined_name(
    syntax: &SyntaxTrees,
    path: &[Identifier],
) -> Result<Identifier, Diagnostic> {
    let Some(first) = path.first() else {
        return Err(
            Diagnostic::error("a static type selection has no declaration path")
                .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication),
        );
    };
    let mut span = first.source_span();
    for member in &path[1..] {
        if member.source_span().source_id != span.source_id {
            return Err(
                Diagnostic::error("a static type selection mixes supplying sources")
                    .with_source_span(span)
                    .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication),
            );
        }
        span.span.end = member.source_span().span.end;
    }
    Ok(Identifier::from_path(syntax, path))
}

pub(super) fn argument_type(
    syntax: &mut SyntaxTrees,
    argument: &StaticMachineArgument,
) -> Result<TypeReferenceHandle, Diagnostic> {
    if argument.type_reference.is_valid() {
        return Ok(argument.type_reference);
    }
    if let Some(literal) = &argument.const_literal {
        let expression = syntax
            .expressions
            .insert(ExpressionNode::Integer(literal.clone()));
        return Ok(syntax
            .type_references
            .insert(TypeReferenceNode::ConstExpression(expression)));
    }
    if argument.evidence_projection.is_some()
        || argument
            .application
            .as_ref()
            .is_some_and(|application| application.member.is_valid())
    {
        return Ok(syntax
            .type_references
            .insert(TypeReferenceNode::StaticSelection(Box::new(
                argument.clone(),
            ))));
    }
    let name = joined_name(syntax, &argument.path)?;
    let reference = if let Some(application) = &argument.application {
        let arguments = application
            .arguments
            .iter()
            .map(|argument| argument_type(syntax, argument))
            .collect::<Result<Vec<_>, _>>()?;
        TypeReferenceNode::Generic {
            base_name: name,
            lifetime_arguments: application.lifetime_arguments.to_vec(),
            arguments: syntax
                .type_references
                .insert_type_reference_handles(arguments),
        }
    } else {
        TypeReferenceNode::Named(name)
    };
    Ok(syntax.type_references.insert(reference))
}

pub(super) fn constructor_carrier(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection<'_>,
    headers: &RootHeaders,
    path: StaticMachineArgument,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let name = path.selected_name(syntax).ok_or_else(|| {
        Diagnostic::error("an applied constructor has no declaration path")
            .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication)
    })?;
    let path = if matches!(
        selection.type_declaration_kind(syntax, &name)?,
        Some(symbols::SymbolKind::Data | symbols::SymbolKind::TypeAlias)
    ) {
        path
    } else {
        without_case(syntax, path)?.ok_or_else(|| {
            Diagnostic::error(format!(
                "applied constructor `{}` requires a declared record or sum",
                name.as_str(syntax)
            ))
            .with_source_span(name.source_span())
            .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication)
        })?
    };
    if let Some(application) = &path.application
        && !application.member.is_valid()
    {
        let name = joined_name(syntax, &path.path)?;
        if let Some(roles) =
            selection.generic_parameter_roles_in(syntax, headers, &name, &[SymbolKind::Data])
        {
            let expected = roles
                .iter()
                .filter(|role| **role != GenericParameterRole::PackageWitness)
                .count();
            let supplied = application.arguments.len();
            if expected != supplied {
                return Err(Diagnostic::error(format!(
                    "constructor `{}` takes {expected} static arguments, received {supplied}",
                    name.as_str(syntax)
                ))
                .with_source_span(name.source_span())
                .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication));
            }
        }
    }
    argument_type(syntax, &path)
}

/// A case is the final path member and takes no arguments of its own. Keep
/// every application on the path to its declaring sum intact.
fn without_case(
    syntax: &mut SyntaxTrees,
    mut path: StaticMachineArgument,
) -> Result<Option<StaticMachineArgument>, Diagnostic> {
    if let Some(application) = &mut path.application {
        let Some(member) = syntax
            .expressions
            .static_member(application.member)
            .cloned()
        else {
            let name = path
                .selected_name(syntax)
                .expect("a selected constructor has a path");
            return Err(
                Diagnostic::error("constructor arguments must apply to a declared type")
                    .with_source_span(name.source_span())
                    .with_refusal_kind(ResolutionRefusalKind::InvalidConstructorApplication),
            );
        };
        application.member = without_case(syntax, member)?
            .map_or_else(Default::default, |member| {
                syntax.expressions.insert_static_member(member)
            });
    } else {
        let Some((_, carrier)) = path.path.split_last() else {
            return Ok(None);
        };
        if carrier.is_empty() {
            return Ok(None);
        }
        path.path = carrier.into();
    }
    Ok(Some(path))
}

#[cfg(test)]
mod tests {
    use super::{Identifier, SyntaxTrees, joined_name};
    use source_text::{SourceId, SourceSpan, Span};
    use std::sync::Arc;

    #[test]
    fn static_paths_borrow_exact_spelling_and_keep_normalized_ranges() {
        let mut syntax = SyntaxTrees::new(SourceId(17));
        let text: Arc<str> = Arc::from("Map<catalog::Entry, catalog :: Entry>");
        let source = syntax.text.retain(text.clone());
        let member = |start, end| {
            Identifier::source_backed(source, SourceSpan::new(SourceId(17), Span::new(start, end)))
        };
        let exact = [member(4, 11), member(13, 18)];
        let name = joined_name(&syntax, &exact).unwrap();
        assert!(std::ptr::eq(name.as_str(&syntax), &text[4..18]));
        let normalized = joined_name(&syntax, &[member(20, 27), member(31, 36)]).unwrap();
        assert_eq!(normalized.as_str(&syntax), "catalog::Entry");
        assert_eq!(
            normalized.source_span(),
            SourceSpan::new(SourceId(17), Span::new(20, 36))
        );

        let foreign = Identifier::new("Entry", SourceSpan::new(SourceId(18), Span::new(0, 5)));
        let error = joined_name(&syntax, &[exact[0].clone(), foreign]).unwrap_err();
        assert_eq!(error.source_span, Some(exact[0].source_span()));
    }
}
