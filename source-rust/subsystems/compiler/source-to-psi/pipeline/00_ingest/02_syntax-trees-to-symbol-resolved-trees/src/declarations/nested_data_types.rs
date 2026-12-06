//! Form a nested nominal application from its enclosing data declarations.
//! Each argument list is checked against the declaration at that path component.
//! The ordinary data type then receives the captured arguments in lexical order.

use super::declaration_selection::{ConstantSelection, GenericParameterRole, RootHeaders};
use super::static_type_arguments::argument_type;
use diagnostics::Diagnostic;
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{StaticMachineArgument, StaticSymbolApplication};
use syntax_trees::identifier::Identifier;
use syntax_trees::types::TypeReferenceNode;

/// Plain qualified names only need this pass if a nested declaration can carry
/// enclosing arguments. A resumed body can refer to its predecessor's headers.
pub(super) fn has_candidates(syntax: &SyntaxTrees, selection: &ConstantSelection<'_>) -> bool {
    let scoped = |name: &str, has_statics: bool, has_lifetimes: bool| {
        (has_statics || has_lifetimes) && name.contains("::")
    };
    syntax
        .root_item_handles()
        .iter()
        .any(|handle| match syntax.root_item(*handle) {
            syntax_trees::item::Item::Data(data) => scoped(
                data.name.as_str(syntax),
                !data.type_parameters.is_empty(),
                !data.lifetime_parameters.is_empty(),
            ),
            syntax_trees::item::Item::TypeAlias(alias) => scoped(
                alias.name.as_str(syntax),
                !alias.type_parameters.is_empty(),
                !alias.lifetime_parameters.is_empty(),
            ),
            _ => false,
        })
        || selection.retained_base().is_some_and(|base| {
            base.data_definitions.iter().any(|data| {
                scoped(
                    data.name.as_str(),
                    !data.type_parameters.is_empty(),
                    !data.lifetime_parameters.is_empty(),
                )
            }) || base.type_aliases.iter().any(|alias| {
                scoped(
                    alias.name.as_str(),
                    !alias.type_parameters.is_empty(),
                    !alias.lifetime_parameters.is_empty(),
                )
            })
        })
}

fn captured(role: GenericParameterRole) -> bool {
    !matches!(
        role,
        GenericParameterRole::PackageWitness | GenericParameterRole::Value
    )
}

struct Segment {
    name: Identifier,
    arguments: Option<Box<StaticSymbolApplication>>,
}

fn segments(syntax: &SyntaxTrees, path: &StaticMachineArgument) -> Vec<Segment> {
    let mut result = Vec::new();
    let mut prefix = String::new();
    let mut current = Some(path);
    while let Some(group) = current {
        for identifier in &group.path {
            for part in identifier.as_str(syntax).split("::") {
                if !prefix.is_empty() {
                    prefix.push_str("::");
                }
                prefix.push_str(part);
                result.push(Segment {
                    name: Identifier::new(&prefix, identifier.source_span()),
                    arguments: None,
                });
            }
        }
        if let Some(tail) = result.last_mut() {
            tail.arguments = group.application.clone();
        }
        current = group
            .application
            .as_ref()
            .and_then(|app| syntax.expressions.static_member(app.member));
    }
    result
}

pub(super) fn form(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection<'_>,
    headers: &RootHeaders,
    node: &TypeReferenceNode,
) -> Result<Option<TypeReferenceNode>, Diagnostic> {
    match node {
        TypeReferenceNode::StaticSelection(_) => {}
        TypeReferenceNode::Named(name)
        | TypeReferenceNode::Generic {
            base_name: name, ..
        } if name.as_str(syntax).contains("::") => {}
        _ => return Ok(None),
    }
    let path = node
        .nominal_selection(&syntax.type_references)
        .expect("a scoped type has a nominal selection");
    let parts = segments(syntax, &path);
    let Some((leaf, owners)) = parts.split_last() else {
        return Ok(None);
    };
    if owners.is_empty() {
        return Ok(None);
    }
    let header = |name: &Identifier| {
        selection.generic_header(
            syntax,
            Some(headers),
            name,
            &[SymbolKind::Data, SymbolKind::TypeAlias],
        )
    };
    let Some(leaf_header) = header(&leaf.name) else {
        return Ok(None);
    };
    let owners = owners
        .iter()
        .map(|segment| (segment, header(&segment.name)))
        .collect::<Vec<_>>();
    if !owners.iter().any(|(_, header)| {
        header.as_ref().is_some_and(|header| {
            header.roles.iter().copied().any(captured) || header.lifetimes != 0
        })
    }) {
        return Ok(None);
    }
    let mut inherited = 0;
    let mut inherited_lifetimes = 0;
    let mut lifetimes = Vec::new();
    let mut arguments = Vec::new();
    for (segment, header, is_leaf) in owners
        .into_iter()
        .map(|(segment, header)| (segment, header, false))
        .chain(std::iter::once((leaf, Some(leaf_header), true)))
    {
        let Some(header) = header else {
            if segment.arguments.is_some() {
                return Err(Diagnostic::error(
                    "arguments on a nested data path must follow a data declaration",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::NestedDataArgumentMismatch)
                .with_source_span(segment.name.source_span()));
            }
            continue;
        };
        let local_roles = header.roles.get(inherited..).ok_or_else(|| {
            Diagnostic::error("nested declaration lost its enclosing parameters")
                .with_source_span(segment.name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
        let expected = local_roles
            .iter()
            .filter(|role| {
                !matches!(role, GenericParameterRole::PackageWitness)
                    && (is_leaf || !matches!(role, GenericParameterRole::Value))
            })
            .count();
        let expected_lifetimes = header
            .lifetimes
            .checked_sub(inherited_lifetimes)
            .ok_or_else(|| {
                Diagnostic::error("nested declaration lost its enclosing lifetimes")
                    .with_source_span(segment.name.source_span())
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
        let application = segment.arguments.as_deref();
        let supplied = application.map_or(&[][..], |app| &*app.arguments);
        let operands = supplied
            .iter()
            .map(|arg| argument_type(syntax, arg))
            .collect::<Result<Vec<_>, _>>()?;
        let opening = |operand| {
            matches!(
                syntax.type_references.type_reference(operand),
                TypeReferenceNode::SomeOpening(_)
            )
        };
        if is_leaf && operands.iter().copied().any(opening) {
            super::declaration_selection::package_opening_positions(
                syntax,
                &segment.name,
                local_roles,
                &operands,
            )?;
        } else if operands.len() != expected || operands.iter().copied().any(opening) {
            let unit = if expected == 1 {
                "argument"
            } else {
                "arguments"
            };
            return Err(Diagnostic::error(format!(
                "nested data path requires {expected} {unit} on `{}`, received {}",
                segment.name.as_str(syntax),
                supplied.len()
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::NestedDataArgumentMismatch)
            .with_source_span(segment.name.source_span()));
        }
        if let Some(app) = application {
            if !app.lifetime_arguments.is_empty()
                && app.lifetime_arguments.len() != expected_lifetimes
            {
                return Err(Diagnostic::error(format!(
                    "nested data path requires {expected_lifetimes} lifetimes on `{}`",
                    segment.name.as_str(syntax)
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::NestedDataArgumentMismatch)
                .with_source_span(segment.name.source_span()));
            }
            lifetimes.extend_from_slice(&app.lifetime_arguments);
        }
        arguments.extend(operands);
        inherited = header
            .roles
            .into_iter()
            .filter(|&role| captured(role))
            .count();
        inherited_lifetimes = header.lifetimes;
    }
    if !lifetimes.is_empty() && lifetimes.len() != inherited_lifetimes {
        return Err(Diagnostic::error(
            "explicit nested data lifetimes must cover each declaring path member",
        )
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::NestedDataArgumentMismatch)
        .with_source_span(leaf.name.source_span()));
    }
    let name = path
        .selected_name(syntax)
        .expect("a nested application has a name");
    Ok(Some(if arguments.is_empty() && lifetimes.is_empty() {
        TypeReferenceNode::Named(name)
    } else {
        TypeReferenceNode::Generic {
            base_name: name,
            lifetime_arguments: lifetimes,
            arguments: syntax
                .type_references
                .insert_type_reference_handles(arguments),
        }
    }))
}
