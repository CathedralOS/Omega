//! Resolve nominal data carriers, synthesized instances, constructors, and
//! canonical type labels for const evaluation.

use super::expressions::{substituted_type_label, validate_canonical_rat};
use super::validation::closed_fixed_array_length;
use super::{CanonicalConstNode, syntax_type_identity};
use crate::declarations::declaration_selection::{
    ConstantSelection, GenericApplicationSubstitution,
};
use crate::declarations::generic_data::arguments::{
    closed_argument_identity, closed_parameter_argument_identity,
};
use crate::declarations::generic_data::{
    CanonicalConstValue, ClosedArgumentIdentity, DataDefinition, DataMember, FixedArrayLength,
    Identifier, Item, SyntaxTrees, TypeReferenceHandle, TypeReferenceNode, type_reference_slug,
};
use crate::tables::syntax_type_references;
use symbols::SymbolKind;
use syntax_trees::item::TypeParameterKind;

/*
    Encoded labels are consistency claims. Nominal equality is established from
    the selected declarations before values lose their authored spelling; the
    receiving generic slot independently rejoins that declared carrier later.
*/
pub(in crate::declarations::generic_data::const_evaluation) fn selected_data<'syntax>(
    syntax: &'syntax SyntaxTrees,
    name: &Identifier,
    selection: Option<&ConstantSelection>,
) -> Result<&'syntax DataDefinition, String> {
    if let Some(selection) = selection {
        return selection.data(syntax, name);
    }
    let mut definitions = syntax.root_items().filter_map(|item| match item {
        Item::Data(definition) if definition.name.as_str(syntax) == name.as_str(syntax) => {
            Some(definition)
        }
        _ => None,
    });
    let definition = definitions.next().ok_or_else(|| {
        format!(
            "`{name}` is not a declared canonical data type",
            name = name.as_str(syntax)
        )
    })?;
    if definitions.next().is_some() {
        return Err(format!(
            "`{name}` has ambiguous nominal declarations",
            name = name.as_str(syntax)
        ));
    }
    Ok(definition)
}

/*
    Select a synthesized closed instance by its exact display name. Synthesized
    declarations are pushed after the header symbol pass, so name law lookup
    cannot reach them; their `generic_instance` evidence is what distinguishes
    one from an authored declaration that happens to share the spelling.
*/
pub(super) fn selected_synthesized_instance<'syntax>(
    syntax: &'syntax SyntaxTrees,
    name: &Identifier,
) -> Result<&'syntax DataDefinition, String> {
    let mut candidates = syntax.root_items().filter_map(|item| match item {
        Item::Data(definition)
            if definition.generic_instance.is_some()
                && definition.name.as_str(syntax) == name.as_str(syntax) =>
        {
            Some(definition)
        }
        _ => None,
    });
    let instance = candidates.next().ok_or_else(|| {
        format!(
            "`{name}` does not select one declared canonical data type",
            name = name.as_str(syntax)
        )
    })?;
    if candidates.next().is_some() {
        return Err(format!(
            "`{name}` has ambiguous nominal declarations",
            name = name.as_str(syntax)
        ));
    }
    Ok(instance)
}

pub(super) fn selected_constructor<'syntax>(
    syntax: &'syntax SyntaxTrees,
    name: &Identifier,
    selection: Option<&ConstantSelection>,
) -> Result<(&'syntax DataDefinition, Option<Identifier>), String> {
    if let Some(selection) = selection {
        return selection.constructor(syntax, name);
    }
    let record = selected_data(syntax, name, None).ok();
    let case = name.as_str(syntax).rsplit_once("::").and_then(|(owner, case)| {
       let owner = Identifier::new(owner, name.source_span());
       selected_data(syntax, &owner, None)
           .ok()
           .filter(|definition| {
               syntax.items.data_members(definition.members).iter().any(|member| {
                   matches!(member, DataMember::Variant(variant) if variant.name.as_str(syntax) == case)
               })
           })
           .map(|definition| (definition, Identifier::new(case, name.source_span())))
   });
    match (record, case) {
        (Some(definition), None) => Ok((definition, None)),
        (None, Some((definition, case))) => Ok((definition, Some(case))),
        _ => Err(format!(
            "`{name}` does not select one declared constructor carrier",
            name = name.as_str(syntax)
        )),
    }
}

/*
    The shared canonical-leaf packaging: re-label the selected type, gate a
    `Rat` carrier through its canonical-form check, and wrap the node.
*/
pub(super) fn canonical_const_result(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    node: CanonicalConstNode,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    canonical_const_result_in_application(
        syntax,
        type_reference,
        node,
        selection,
        &GenericApplicationSubstitution::new(),
    )
}

pub(super) fn canonical_const_result_in_application(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    node: CanonicalConstNode,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<CanonicalConstValue, String> {
    let required = substituted_type_label(syntax, type_reference, substitution, selection)?;
    if required == "Rat"
        && nominal_const_origin(syntax, type_reference, selection, substitution)
            != Some(source_admission::SourceOrigin::User)
    {
        validate_canonical_rat(&node)?;
    }
    Ok(CanonicalConstValue::new(
        required,
        node.encoding(),
        node.display(),
    ))
}

// A user record can have the same label as core's rational. Follow the
// receiving binder once, then select the declaration in its own source.
// Without an identified user declaration the existing rational check applies.
pub(super) fn nominal_const_origin(
    syntax: &SyntaxTrees,
    mut reference: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Option<source_admission::SourceOrigin> {
    let selection = selection?;
    let mut receiving_bindings = Some(substitution);
    loop {
        match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
            TypeReferenceNode::Named(name) => {
                if let Some(argument) = receiving_bindings
                    .take()
                    .and_then(|scope| scope.get(name.as_str(syntax)))
                {
                    reference = *argument;
                    continue;
                }
                let declaration = selection.data(syntax, name).ok()?;
                return Some(
                    selection
                        .header_symbols()
                        .source_file(declaration.name.source_span())?
                        .origin,
                );
            }
            _ => return None,
        }
    }
}

pub(super) fn selected_type_label(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
) -> Result<String, String> {
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name)
            if !selection
                .and_then(|selection| selection.builtin_type(syntax, name))
                .is_some_and(crate::constants::is_builtin_scalar_carrier) =>
        {
            let origin = syntax.type_references.generic_application_origin(reference);
            if origin.is_valid() && origin != reference {
                return selected_type_label(syntax, origin, selection);
            }
            Ok(selected_data(syntax, name, selection)?
                .name
                .as_str(syntax)
                .to_owned())
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let argument_handles = syntax.type_references.type_reference_handles(*arguments);
            if argument_handles.is_empty() {
                return Ok(selected_synthesized_instance(syntax, base_name)?
                    .name
                    .as_str(syntax)
                    .to_owned());
            }
            let definition = selected_data(syntax, base_name, selection)?;
            generic_application_label(syntax, definition, argument_handles, selection)
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(length),
        } => Ok(format!(
            "[{}; {length}]",
            selected_type_label(syntax, *element_type, selection)?
        )),
        TypeReferenceNode::Constrained { base_type, .. } => {
            selected_type_label(syntax, *base_type, selection)
        }
        _ => syntax_type_identity(syntax, reference),
    }
}

/*
    The canonical carrier label of one closed generic application: the exact
    name the synthesized instance owns (`synthetic_name`), matching the
    downstream `definition.name` label contract. When the instance already
    exists its declaration name is authoritative — the deduplicated `__n`
    spellings can only be reproduced that way. Before synthesis completes, the
    same leaf-plus-slugs construction predicts it.
*/
pub(super) fn generic_application_label(
    syntax: &SyntaxTrees,
    definition: &DataDefinition,
    argument_handles: &[TypeReferenceHandle],
    selection: Option<&ConstantSelection>,
) -> Result<String, String> {
    if let Some(instance) = synthesized_instance(syntax, selection, definition, argument_handles) {
        return Ok(instance.name.as_str(syntax).to_owned());
    }
    let parameters = syntax.items.type_parameters(definition.type_parameters);
    let argument_names =
        closed_application_argument_labels(syntax, parameters, argument_handles, selection)?;
    Ok(format!(
        "{}<{}>",
        definition.name.as_str(syntax),
        argument_names.join(", ")
    ))
}

/*
    Render only an independently closed tuple under its selected receiving
    telescope. Code and data select different namespaces; labels are metadata,
    while the exact declaration and recursive argument keys above own identity.
*/
pub(super) fn closed_application_argument_labels(
    syntax: &SyntaxTrees,
    parameters: &[syntax_trees::item::TypeParameter],
    arguments: &[TypeReferenceHandle],
    selection: Option<&ConstantSelection>,
) -> Result<Vec<String>, String> {
    if parameters.len() != arguments.len() {
        return Err("generic const carrier has an incomplete argument tuple".to_owned());
    }
    parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| {
            closed_parameter_argument_identity(syntax, selection, *argument, &parameter.kind)
                .ok_or("generic const carrier is not a closed monomorphizable application")?;
            if matches!(parameter.kind, TypeParameterKind::Implementation) {
                return selected_implementation_label(syntax, *argument, selection);
            }
            if let Some(slug) = type_reference_slug(syntax, *argument, selection) {
                return Ok(slug);
            }
            let label = selected_type_label(syntax, *argument, selection)?;
            qualify_application_label(syntax, *argument, label, SymbolKind::Data, selection)
        })
        .collect()
}

pub(super) fn selected_implementation_label(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
) -> Result<String, String> {
    let origin = syntax.type_references.generic_application_origin(reference);
    let reference = if origin.is_valid() { origin } else { reference };
    let (name, arguments) = match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => (name, &[][..]),
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => (
            base_name,
            syntax.type_references.type_reference_handles(*arguments),
        ),
        _ => return Err("closed implementation argument lost its application".to_owned()),
    };
    let selection =
        selection.ok_or("closed implementation argument has no declaration selection")?;
    let declaration = selection.implementation_item(syntax, name)?;
    let Item::Conformance(implementation) = syntax.root_item(declaration) else {
        return Err("closed implementation argument lost its declaration".to_owned());
    };
    let alias = implementation
        .alias
        .as_ref()
        .ok_or("closed implementation declaration has no name")?;
    let parameters = syntax.items.type_parameters(implementation.type_parameters);
    let arguments =
        closed_application_argument_labels(syntax, parameters, arguments, Some(selection))?;
    let label = if arguments.is_empty() {
        alias.as_str(syntax).to_owned()
    } else {
        format!("{}<{}>", alias.as_str(syntax), arguments.join(", "))
    };
    qualify_application_label(
        syntax,
        reference,
        label,
        SymbolKind::Conformance,
        Some(selection),
    )
}

pub(super) fn qualify_application_label(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    label: String,
    kind: SymbolKind,
    selection: Option<&ConstantSelection>,
) -> Result<String, String> {
    let name = match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name)
        | TypeReferenceNode::Generic {
            base_name: name, ..
        } => name,
        _ => return Ok(label),
    };
    if let Some(selection) = selection
        && let Some(path) = selection.declaration_lookup_path(syntax, name, kind)
        && let Some((prefix, _)) = path.rsplit_once("::")
    {
        Ok(format!("{prefix}::{label}"))
    } else {
        Ok(label)
    }
}

/*
    The already-synthesized instance for one selected template and closed
    argument tuple, found by the same `Instance` identity deduplication uses —
    never by rendered-name equality.
*/
pub(super) fn synthesized_instance<'syntax>(
    syntax: &'syntax SyntaxTrees,
    selection: Option<&ConstantSelection>,
    template: &DataDefinition,
    argument_handles: &[TypeReferenceHandle],
) -> Option<&'syntax DataDefinition> {
    let parameters = syntax.items.type_parameters(template.type_parameters);
    if parameters.len() != argument_handles.len() {
        return None;
    }
    let identity = parameters
        .iter()
        .zip(argument_handles)
        .map(|(parameter, argument)| {
            closed_parameter_argument_identity(syntax, selection, *argument, &parameter.kind)
        })
        .collect::<Option<Vec<_>>>()?;
    let template_handle = syntax.root_item_handles().iter().copied().find(|handle| {
       matches!(syntax.root_item(*handle), Item::Data(data) if std::ptr::eq(data, template))
   })?;
    syntax.root_items().find_map(|item| match item {
        Item::Data(data) => {
            let origin = data.generic_instance?;
            match closed_argument_identity(syntax, selection, origin, false) {
                Some(ClosedArgumentIdentity::Instance(declaration, identities))
                    if declaration == template_handle && identities == identity =>
                {
                    Some(data)
                }
                _ => None,
            }
        }
        _ => None,
    })
}

/*
    Receiving formals substitute once. Inserted caller types are then compared
    outside this telescope; original array children keep the receiving scope.
*/
pub(super) fn same_carrier_in_application(
    syntax: &SyntaxTrees,
    declared: TypeReferenceHandle,
    required: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<bool, String> {
    if let TypeReferenceNode::Named(name) = syntax.type_references.type_reference(required)
        && let Some(actual) = substitution.get(name.as_str(syntax))
    {
        return same_carrier(syntax, declared, *actual, selection);
    }
    match (
        syntax.type_references.type_reference(declared),
        syntax.type_references.type_reference(required),
    ) {
        (
            TypeReferenceNode::FixedArray {
                element_type: actual,
                length: actual_length,
            },
            TypeReferenceNode::FixedArray {
                element_type: demanded,
                length: demanded_length,
            },
        ) => Ok(closed_fixed_array_length(
            syntax,
            actual_length,
            &GenericApplicationSubstitution::new(),
            selection,
        )? == closed_fixed_array_length(syntax, demanded_length, substitution, selection)?
            && same_carrier_in_application(syntax, *actual, *demanded, selection, substitution)?),
        (TypeReferenceNode::Constrained { base_type, .. }, _) => {
            same_carrier_in_application(syntax, *base_type, required, selection, substitution)
        }
        (_, TypeReferenceNode::Constrained { base_type, .. }) => {
            same_carrier_in_application(syntax, declared, *base_type, selection, substitution)
        }
        _ => same_carrier(syntax, declared, required, selection),
    }
}

pub(super) fn same_carrier(
    syntax: &SyntaxTrees,
    declared: TypeReferenceHandle,
    required: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
) -> Result<bool, String> {
    if declared == required {
        return Ok(true);
    }
    if syntax_type_references(syntax)
        .generic_application_origin(declared)
        .is_valid()
        || syntax_type_references(syntax)
            .generic_application_origin(required)
            .is_valid()
    {
        return Ok(
            closed_argument_identity(syntax, selection, declared, false).is_some()
                && closed_argument_identity(syntax, selection, declared, false)
                    == closed_argument_identity(syntax, selection, required, false),
        );
    }
    match (
        syntax.type_references.type_reference(declared),
        syntax.type_references.type_reference(required),
    ) {
        (TypeReferenceNode::Named(left), TypeReferenceNode::Named(right)) => {
            let left_atom = selection.and_then(|selection| selection.builtin_type(syntax, left));
            let right_atom = selection.and_then(|selection| selection.builtin_type(syntax, right));
            if left_atom.is_some_and(crate::constants::is_builtin_scalar_carrier)
                || right_atom.is_some_and(crate::constants::is_builtin_scalar_carrier)
            {
                return Ok(left_atom.is_some() && left_atom == right_atom);
            }
            Ok(std::ptr::eq(
                selected_data(syntax, left, selection)?,
                selected_data(syntax, right, selection)?,
            ))
        }
        (
            TypeReferenceNode::FixedArray {
                element_type: left,
                length: left_length,
            },
            TypeReferenceNode::FixedArray {
                element_type: right,
                length: right_length,
            },
        ) => Ok(left_length.same_value(right_length, syntax)
            && same_carrier(syntax, *left, *right, selection)?),
        (TypeReferenceNode::Constrained { base_type, .. }, _) => {
            same_carrier(syntax, *base_type, required, selection)
        }
        (_, TypeReferenceNode::Constrained { base_type, .. }) => {
            same_carrier(syntax, declared, *base_type, selection)
        }
        (TypeReferenceNode::Generic { .. }, _) | (_, TypeReferenceNode::Generic { .. }) => {
            match (
                closed_argument_identity(syntax, selection, declared, false),
                closed_argument_identity(syntax, selection, required, false),
            ) {
                (Some(declared_identity), Some(required_identity)) => {
                    Ok(declared_identity == required_identity)
                }
                _ => Ok(false),
            }
        }
        (TypeReferenceNode::Unit, TypeReferenceNode::Unit) => Ok(true),
        _ => Ok(false),
    }
}
