/*
    A const parameter's requirement type joins the existing nominal callable
    contract only after its owner resolves as a trait. The scoped static
    selection keeps arguments on that owner, independently of its member.
    This normalization runs in the lexical declared-type walk before constant
    discovery and full symbol assignment; no transient selection symbol escapes.
*/

use super::declaration_selection::ConstantSelection;
use super::static_type_arguments::{argument_type, joined_name};
use arena::HandleSpan;
use diagnostics::{Diagnostic, ResolutionRefusalKind};
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::MachineParameterContract;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

pub(super) fn nominal_contract(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection<'_>,
    reference: TypeReferenceHandle,
    bound: &[String],
) -> Result<Option<MachineParameterContract>, Diagnostic> {
    let (owner, member, arguments) = match syntax.type_references.type_reference(reference).clone()
    {
        TypeReferenceNode::Named(name) => {
            let Some((owner, member)) = split_member(syntax, &name) else {
                return Ok(None);
            };
            (owner, member, Vec::new())
        }
        TypeReferenceNode::Generic { base_name, .. } => {
            let Some((owner, _)) = split_member(syntax, &base_name) else {
                return Ok(None);
            };
            if is_trait_owner(syntax, selection, &owner, bound)? {
                let parameters =
                    selection.generic_parameter_roles(syntax, &owner, &[SymbolKind::Trait]);
                if parameters.is_some_and(|parameters| !parameters.is_empty()) {
                    return Err(Diagnostic::error(
                        "named callable type must supply trait arguments before `::requirement`, not on the member",
                    )
                    .with_source_span(base_name.source_span())
                    .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid));
                }
                return Err(applied_member_not_implemented(&base_name));
            }
            return Ok(None);
        }
        TypeReferenceNode::StaticSelection(selected) => {
            let owner = joined_name(syntax, &selected.path)?;
            if !is_trait_owner(syntax, selection, &owner, bound)? {
                return Ok(None);
            }
            let Some(application) = selected.application else {
                return Err(
                    Diagnostic::error("a scoped callable type lost its trait application")
                        .with_source_span(owner.source_span())
                        .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid),
                );
            };
            if !application.lifetime_arguments.is_empty() {
                return Err(Diagnostic::error(
                    "trait application in a named callable type does not take lifetime arguments",
                )
                .with_source_span(owner.source_span())
                .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid));
            }
            if !application.member.is_valid() {
                return Err(Diagnostic::error(
                    "named callable type must name a single trait requirement",
                )
                .with_source_span(owner.source_span())
                .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid));
            }
            let member = syntax
                .expressions
                .static_member(application.member)
                .ok_or_else(|| {
                    Diagnostic::error(
                        "named callable type references an invalid trait requirement member",
                    )
                    .with_source_span(owner.source_span())
                    .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid)
                })?;
            let [name] = member.path.as_ref() else {
                return Err(Diagnostic::error("named callable type must name a single trait requirement after its trait arguments")
                    .with_source_span(owner.source_span())
                    .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid));
            };
            if member.application.is_some() {
                return Err(applied_member_not_implemented(name));
            }
            (owner, name.clone(), application.arguments.into_vec())
        }
        _ => return Ok(None),
    };
    if !is_trait_owner(syntax, selection, &owner, bound)? {
        return Ok(None);
    }
    let arguments = arguments
        .iter()
        .map(|argument| argument_type(syntax, argument))
        .collect::<Result<Vec<_>, _>>()?;
    let trait_arguments = syntax
        .type_references
        .insert_type_reference_handles(arguments);
    let mut requirement = HandleSpan::empty();
    requirement.push_contiguous(syntax.items.append_identifier_path_member(owner));
    requirement.push_contiguous(syntax.items.append_identifier_path_member(member));
    Ok(Some(MachineParameterContract::Nominal {
        requirement,
        trait_arguments,
    }))
}

// An unapplied generic requirement retains its complete family contract. A
// member application has its own telescope; never reinterpret those actuals as
// trait arguments. Supporting that applied type remains compiler work.
fn applied_member_not_implemented(member: &Identifier) -> Diagnostic {
    Diagnostic::error(
        "applying a named trait requirement member in a callable parameter type is not supported",
    )
    .with_source_span(member.source_span())
    .with_refusal_kind(ResolutionRefusalKind::CallableTypeInvalid)
}

fn is_trait_owner(
    syntax: &SyntaxTrees,
    selection: &ConstantSelection<'_>,
    owner: &Identifier,
    bound: &[String],
) -> Result<bool, Diagnostic> {
    let head = owner.as_str(syntax).split("::").next().unwrap_or_default();
    if bound.iter().any(|name| name == head) {
        return Ok(false);
    }
    Ok(selection.type_declaration_kind(syntax, owner)? == Some(SymbolKind::Trait))
}

fn split_member(syntax: &SyntaxTrees, name: &Identifier) -> Option<(Identifier, Identifier)> {
    let (owner, member) = name.as_str(syntax).rsplit_once("::")?;
    let mut owner_span = name.source_span();
    owner_span.span.end = owner_span.span.start + owner.len();
    Some((
        Identifier::new(owner, owner_span),
        Identifier::new(member, name.trailing_span(member.len())),
    ))
}
