/*
    Resolve carrier-binder domain heads before substituting their carrier.

    `T in T::Marked` selects a family in the template author's scope. Once
    `T` becomes an array or a foreign nominal type, the original carrier prefix
    can no longer resolve there. Select the exact exposed generic-carrier family
    while the owning telescope is available and retain its complete declaration
    address with the authored use span. Original templates and their instances
    then use the same ordinary domain lookup and authored-selection evidence;
    the receiving package's imports cannot redirect either one.
    Alias constituents use the same selection: their carrier prefix refers to
    the alias's binder, not a top-level module with the same spelling. This
    binds names only; typed alias application still checks subject compatibility
    and the selected family's requirements before expanding its atoms.
*/

use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use diagnostics::Diagnostic;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DataMember, Item, TypeParameterKind};
use syntax_trees::types::{TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode};

use crate::declarations::declaration_selection::ConstantSelection;
use crate::tables::HandleSet;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
use syntax_trees::item::TypeParameter;

type PendingDomainHead = (TypeReferenceHandle, usize, String, source_text::SourceSpan);

pub(crate) fn normalize(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection,
) -> Result<(), Vec<Diagnostic>> {
    let mut pending = Vec::new();
    let mut alias_heads = Vec::new();
    let mut hidden = Vec::new();
    let mut expressions = HandleSet::new();
    for &declaration in syntax.root_item_handles() {
        let item = syntax.root_item(declaration);
        if let Some(domain) = item.as_domain() {
            let Some(alias) = &domain.alias else {
                continue;
            };
            let parameters = syntax.items.type_parameters(domain.type_parameters);
            if !parameters
                .iter()
                .any(|parameter| matches!(parameter.kind, TypeParameterKind::Type))
            {
                continue;
            }
            for (ordinal, constituent) in alias.constituents.iter().enumerate() {
                let members = syntax.items.identifier_path_members(*constituent);
                if members.len() < 2 {
                    continue;
                }
                let Some(carrier) = members.first() else {
                    continue;
                };
                if !parameters.iter().any(|parameter| {
                    parameter.name.as_str(syntax) == carrier.as_str(syntax)
                        && matches!(parameter.kind, TypeParameterKind::Type)
                }) {
                    continue;
                }
                let [_, leaf] = members else {
                    return Err(vec![Diagnostic::error(format!(
                        "domain alias type parameter `{}` must be followed by a single domain name",
                        carrier.as_str(syntax)
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainCarrier)
                    .with_source_span(carrier.source_span())]);
                };
                if named_carrier(syntax, domain.target_type) != Some(carrier.as_str(syntax)) {
                    return Err(vec![Diagnostic::error(format!(
                        "domain alias member `{}::{}` must name this alias's base type parameter",
                        carrier.as_str(syntax), leaf.as_str(syntax)
                    ))
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainCarrier)
                    .with_source_span(carrier.source_span())]);
                }
                alias_heads.push((
                    declaration,
                    ordinal,
                    leaf.as_str(syntax).to_owned(),
                    carrier.source_span(),
                ));
            }
            continue;
        }
        let Some(definition) = item.as_data() else {
            continue;
        };
        let parameters = syntax.items.type_parameters(definition.type_parameters);
        if !parameters
            .iter()
            .any(|parameter| matches!(parameter.kind, TypeParameterKind::Type))
        {
            continue;
        }
        for member in syntax.items.data_members(definition.members) {
            match member {
                DataMember::Field(field) => {
                    hidden.clear();
                    collect_domain_heads_in_type(
                        syntax,
                        parameters,
                        field.type_reference,
                        &mut hidden,
                        &mut expressions,
                        &mut pending,
                    )?;
                }
                DataMember::Variant(variant) => {
                    for field in syntax_items(syntax).data_payload_fields(variant.payload) {
                        hidden.clear();
                        collect_domain_heads_in_type(
                            syntax,
                            parameters,
                            field.type_reference,
                            &mut hidden,
                            &mut expressions,
                            &mut pending,
                        )?;
                    }
                }
                DataMember::Retired(_) => {}
            }
        }
    }
    if pending.is_empty() && alias_heads.is_empty() {
        return Ok(());
    }
    for (site, ordinal, leaf, reference) in pending {
        let Some(address) = selection.generic_carrier_domain_address(syntax, &leaf, reference)
        else {
            return Err(vec![
                Diagnostic::error(format!(
                    "type-qualified domain `{leaf}` does not match a single visible generic domain family"
                ))
                .with_source_span(reference)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainCarrier),
            ]);
        };
        let &TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = syntax.type_references.type_reference(site)
        else {
            continue;
        };
        let mut constraints = syntax.type_references.constraints(constraints).to_vec();
        let Some(TypeConstraintNode::Domain(domain)) = constraints.get_mut(ordinal) else {
            continue;
        };
        domain.name = Identifier::new(address, reference);
        let constraints = syntax.type_references.insert_constraints(constraints);
        syntax.type_references.replace_type_reference(
            site,
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            },
        );
    }
    for (declaration, ordinal, leaf, reference) in alias_heads {
        let Some(address) = selection.generic_carrier_domain_address(syntax, &leaf, reference)
        else {
            return Err(vec![
                Diagnostic::error(format!(
                    "type-qualified domain `{leaf}` does not match a single visible generic domain family"
                ))
                .with_source_span(reference)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainCarrier),
            ]);
        };
        let Item::Domain(mut domain) = syntax.root_item(declaration).clone() else {
            continue;
        };
        let Some(alias) = &mut domain.alias else {
            continue;
        };
        alias.constituents[ordinal] = syntax
            .tables
            .items
            .insert_identifier_path_members([Identifier::new(address, reference)]);
        syntax.items.replace_item(declaration, Item::Domain(domain));
    }
    Ok(())
}

fn collect_domain_heads_in_type(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    site: TypeReferenceHandle,
    hidden: &mut Vec<String>,
    expressions: &mut HandleSet<ExpressionNode>,
    pending: &mut Vec<PendingDomainHead>,
) -> Result<(), Vec<Diagnostic>> {
    match syntax.type_references.type_reference(site) {
        TypeReferenceNode::Reference { referee, .. } => {
            collect_domain_heads_in_type(syntax, parameters, *referee, hidden, expressions, pending)
        }
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => collect_domain_heads_in_type(
            syntax,
            parameters,
            *element_type,
            hidden,
            expressions,
            pending,
        ),
        TypeReferenceNode::Generic { arguments, .. } => {
            for &reference in syntax.type_references.type_reference_handles(*arguments) {
                collect_domain_heads_in_type(
                    syntax,
                    parameters,
                    reference,
                    hidden,
                    expressions,
                    pending,
                )?;
            }
            Ok(())
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            for (ordinal, constraint) in syntax_type_references(syntax)
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                let TypeConstraintNode::Domain(domain) = constraint else {
                    continue;
                };
                if let Some((carrier, leaf)) = domain.name.as_str(syntax).rsplit_once("::")
                    && parameters.iter().any(|parameter| {
                        parameter.name.as_str(syntax) == carrier
                            && matches!(parameter.kind, TypeParameterKind::Type)
                            && !hidden.iter().any(|name| name == carrier)
                    })
                {
                    if named_carrier(syntax, *base_type) != Some(carrier) {
                        return Err(vec![Diagnostic::error(format!(
                            "domain qualification `{}` must name this field's base type parameter",
                            domain.name.as_str(syntax)
                        ))
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidDomainCarrier,
                        )
                        .with_source_span(domain.name.source_span())]);
                    }
                    pending.push((site, ordinal, leaf.to_owned(), domain.name.source_span()));
                }
                for &reference in
                    syntax_type_references(syntax).type_reference_handles(domain.arguments)
                {
                    collect_domain_heads_in_type(
                        syntax,
                        parameters,
                        reference,
                        hidden,
                        expressions,
                        pending,
                    )?;
                }
            }
            collect_domain_heads_in_type(
                syntax,
                parameters,
                *base_type,
                hidden,
                expressions,
                pending,
            )
        }
        TypeReferenceNode::ConstructorCarrier(selection)
        | TypeReferenceNode::StaticSelection(selection) => {
            let mut error: Option<Vec<Diagnostic>> = None;
            super::uses::visit_static_argument_type_inputs(
                syntax,
                std::slice::from_ref(selection),
                &mut |reference| {
                    if error.is_none()
                        && let Err(diagnostics) = collect_domain_heads_in_type(
                            syntax,
                            parameters,
                            reference,
                            hidden,
                            expressions,
                            pending,
                        )
                    {
                        error = Some(diagnostics);
                    }
                },
            );
            match error {
                Some(diagnostics) => Err(diagnostics),
                None => Ok(()),
            }
        }
        TypeReferenceNode::Callable { signature } => {
            let inputs = crate::declarations::callable_signatures::SignatureInputs::of(
                syntax,
                syntax.items.state_signature(*signature),
            );
            for &(scope, reference) in &inputs.types {
                let mark = hidden.len();
                hidden.extend(inputs.bound_types(scope));
                let result = collect_domain_heads_in_type(
                    syntax,
                    parameters,
                    reference,
                    hidden,
                    expressions,
                    pending,
                );
                hidden.truncate(mark);
                result?;
            }
            for &(scope, expression) in &inputs.expressions {
                let mark = hidden.len();
                hidden.extend(inputs.bound_types(scope));
                expressions.clear();
                crate::declarations::generic_data::collect_expression_handles(
                    syntax,
                    expression,
                    expressions,
                );
                let mut error: Option<Vec<Diagnostic>> = None;
                let expr_snapshot: Vec<ExpressionHandle> = expressions.iter().copied().collect();
                for expr in expr_snapshot {
                    crate::declarations::generic_data::visit_expression_type_inputs(
                        syntax,
                        expr,
                        &mut |reference| {
                            if error.is_none()
                                && let Err(diagnostics) = collect_domain_heads_in_type(
                                    syntax,
                                    parameters,
                                    reference,
                                    hidden,
                                    expressions,
                                    pending,
                                )
                            {
                                error = Some(diagnostics);
                            }
                        },
                    );
                    if error.is_some() {
                        break;
                    }
                }
                hidden.truncate(mark);
                if let Some(diagnostics) = error {
                    return Err(diagnostics);
                }
            }
            Ok(())
        }
        TypeReferenceNode::Named(_)
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => Ok(()),
    }
}

fn named_carrier(syntax: &SyntaxTrees, mut carrier: TypeReferenceHandle) -> Option<&str> {
    loop {
        match syntax.type_references.type_reference(carrier) {
            TypeReferenceNode::Named(name) => return Some(name.as_str(syntax)),
            TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
            _ => return None,
        }
    }
}
