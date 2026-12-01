//! Validate const declaration and index types, fixed-array lengths, and
//! declaration-value canonicalization.

use super::expressions::canonicalize_const_expression_with_admission;
use super::identity::{canonical_const_result, selected_data, selected_synthesized_instance};
use crate::declarations::declaration_selection::{
    ConstantSelection, GenericApplicationSubstitution, substituted_generic_arguments,
};
use crate::declarations::generic_data::{
    CanonicalConstValue, ConstDefinition, DataMember, ExpressionNode, FixedArrayLength,
    SyntaxTrees, TypeReferenceHandle, TypeReferenceNode,
};
use crate::tables::syntax_type_references;
use application_identity::const_value::DecodedCanonicalConstValue;

/*
    Payload encoding and destination establishment are different judgments.
    Only the compile-time owner may keep a pending payload private or consume
    an exact checked destination receipt. Neither encoding mode approximates
    predicates from syntax: unchecked domain or data/case predicates are refused
    so they route through ordinary checked evaluation.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::declarations::generic_data) enum ConstPredicateAdmission {
    RefuseUncheckedPredicates,
    CheckedDestination,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ConstValuePurpose {
    Declaration,
    Index,
}

/*
    Representation choice remains on the declaration and its canonical carrier
    label. Only value eligibility and payload replay inspect semantic data. The
    selected, sealed Core declaration supplies this relationship; user data,
    including same-spelled opaque data, retains ordinary nominal checking.
*/
pub(super) fn representation_semantic_type(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    selection: Option<&ConstantSelection>,
) -> Result<Option<TypeReferenceHandle>, String> {
    let TypeReferenceNode::Generic {
        base_name,
        lifetime_arguments,
        arguments,
    } = syntax.type_references.type_reference(reference)
    else {
        return Ok(None);
    };
    if arguments.is_empty() {
        return Ok(None);
    }
    let Some(selection) = selection else {
        return Ok(None);
    };
    let definition = selection.data(syntax, base_name)?;
    if !selection.is_core_layout_storage(syntax, definition) {
        return Ok(None);
    }
    let [semantic_type, _policy] = syntax.type_references.type_reference_handles(*arguments) else {
        return Err(
            "Core representation requires its semantic type and explicit policy".to_owned(),
        );
    };
    if !lifetime_arguments.is_empty() {
        return Err("Core representation has no lifetime parameters".to_owned());
    }
    Ok(Some(*semantic_type))
}

pub(in crate::declarations::generic_data::const_evaluation) fn validate_selected_const_index_type(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    visiting: &mut Vec<source_text::SourceSpan>,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
) -> Result<(), String> {
    validate_selected_const_type(
        syntax,
        type_reference,
        visiting,
        selection,
        substitution,
        ConstValuePurpose::Index,
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_selected_declaration_value(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    selection: Option<&ConstantSelection>,
) -> Result<CanonicalConstValue, String> {
    if definition.preparation().pending_qualification.is_some() {
        return Err("constant destination qualification remains pending".to_owned());
    }
    canonicalize_selected_declaration_value_with_admission(
        syntax,
        definition,
        selection,
        ConstPredicateAdmission::RefuseUncheckedPredicates,
    )
}

pub(in crate::declarations::generic_data) fn canonicalize_selected_declaration_value_with_admission(
    syntax: &SyntaxTrees,
    definition: &ConstDefinition,
    selection: Option<&ConstantSelection>,
    admission: ConstPredicateAdmission,
) -> Result<CanonicalConstValue, String> {
    if !definition.type_reference.is_valid() {
        return Err("unannotated constant type is inferred during typing".to_owned());
    }
    let substitution = GenericApplicationSubstitution::new();
    validate_selected_const_type(
        syntax,
        definition.type_reference,
        &mut Vec::new(),
        selection,
        &substitution,
        ConstValuePurpose::Declaration,
    )?;
    let node = canonicalize_const_expression_with_admission(
        syntax,
        definition.type_reference,
        definition.value(),
        selection,
        &substitution,
        admission,
    )?;
    canonical_const_result(syntax, definition.type_reference, node, selection)
}

/* Structural geometry consumes values selected by the lexical resolver. */
pub(crate) fn closed_fixed_array_length(
    syntax: &SyntaxTrees,
    length: &FixedArrayLength,
    substitution: &GenericApplicationSubstitution,
    selection: Option<&ConstantSelection>,
) -> Result<usize, String> {
    if let FixedArrayLength::ConstParameter(name) = length
        && !substitution.contains_key(name.as_str(syntax))
    {
        return selection
            .ok_or_else(|| "array extent has no resolved value selection".to_owned())?
            .selected_array_length(name.source_span());
    }
    declared_fixed_array_length(syntax, length, substitution, selection)
}

/*
    A constant declaration has no activation-local bindings. Its own selected
    header and substituted binders determine the declared value's array carrier.
    Generic use-site geometry instead requires the resolved reader above.
*/
pub(super) fn declared_fixed_array_length(
    syntax: &SyntaxTrees,
    length: &FixedArrayLength,
    substitution: &GenericApplicationSubstitution,
    selection: Option<&ConstantSelection>,
) -> Result<usize, String> {
    match length {
        FixedArrayLength::Literal(length) => Ok(*length),
        FixedArrayLength::ConstParameter(name) => {
            if let Some(argument) = substitution.get(name.as_str(syntax)) {
                return syntax_type_references(syntax)
                    .type_reference(*argument)
                    .as_named()
                    .ok_or_else(|| {
                        "array extent binding is not a completed integer literal".to_owned()
                    })?
                    .as_str(syntax)
                    .parse::<usize>()
                    .map_err(|_| {
                        "array extent binding is not a nonnegative host-sized integer".to_owned()
                    });
            }
            let selection = selection.ok_or_else(|| {
                "array extent requires an exact selected constant declaration".to_owned()
            })?;
            let definition = selection
                .select(syntax, name)
                .map_err(|diagnostic| diagnostic.message.to_string())?
                .ok_or_else(|| {
                    "array extent requires an exact selected constant declaration".to_owned()
                })?;
            if !definition.type_reference.is_valid() {
                return Err(
                    "array extent constant has no declared carrier before typing".to_owned(),
                );
            }
            let mut carrier = definition.type_reference;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                syntax.type_references.type_reference(carrier)
            {
                carrier = *base_type;
            }
            if !matches!(syntax.type_references.type_reference(carrier), TypeReferenceNode::Named(name)
               if matches!(selection.builtin_type(syntax, name), Some(symbols::BuiltinTypeAtom::Integer(_))))
            {
                return Err("array extent constant must have an integer carrier".to_owned());
            }
            if !matches!(
                syntax.expressions.expression(definition.value()),
                ExpressionNode::Integer(_)
            ) {
                return Err("array extent constant is not a completed integer literal".to_owned());
            }
            let value =
                crate::declarations::generic_data::canonicalize_selected_declared_const_definition(
                    syntax,
                    &definition,
                    Some(selection),
                )?;
            let Some(DecodedCanonicalConstValue::Integer { value, .. }) = value.decode_encoding()
            else {
                return Err("array extent constant must have an integer carrier".to_owned());
            };
            usize::try_from(value).map_err(|_| {
                "array extent constant is not a nonnegative host-sized integer".to_owned()
            })
        }
        FixedArrayLength::Expression(value) => syntax_type_references(syntax)
            .type_reference(*value)
            .as_named()
            .and_then(|value| value.as_str(syntax).parse::<usize>().ok())
            .ok_or_else(|| {
                "array extent expression requires completed constant evaluation".to_owned()
            }),
        FixedArrayLength::ConstCall(_) => {
            Err("array extent call requires completed constant evaluation".to_owned())
        }
    }
}

pub(super) fn validate_selected_const_type(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    visiting: &mut Vec<source_text::SourceSpan>,
    selection: Option<&ConstantSelection>,
    substitution: &GenericApplicationSubstitution,
    purpose: ConstValuePurpose,
) -> Result<(), String> {
    if let Some(name) = syntax_type_references(syntax)
        .type_reference(type_reference)
        .as_named()
        && let Some(argument) = substitution.get(name.as_str(syntax))
    {
        return validate_selected_const_type(
            syntax,
            *argument,
            visiting,
            selection,
            &GenericApplicationSubstitution::new(),
            purpose,
        );
    }
    let origin = syntax_type_references(syntax).generic_application_origin(type_reference);
    if origin.is_valid() && origin != type_reference {
        return validate_selected_const_type(
            syntax,
            origin,
            visiting,
            selection,
            substitution,
            purpose,
        );
    }
    if purpose == ConstValuePurpose::Declaration
        && let Some(semantic_type) =
            representation_semantic_type(syntax, type_reference, selection)?
    {
        return validate_selected_const_type(
            syntax,
            semantic_type,
            visiting,
            selection,
            substitution,
            purpose,
        );
    }
    let no_bindings = GenericApplicationSubstitution::new();
    match syntax.tables.type_references.type_reference(type_reference) {
       TypeReferenceNode::Named(name) => {
           let atom = selection.and_then(|selection| selection.builtin_type(syntax, name));
           if atom.is_some_and(crate::constants::is_structural_scalar_carrier) {
               return Ok(());
           }
           if purpose == ConstValuePurpose::Declaration
               && matches!(atom, Some(symbols::BuiltinTypeAtom::F32 | symbols::BuiltinTypeAtom::F64))
           {
               return Ok(());
           }
           if matches!(atom, Some(symbols::BuiltinTypeAtom::F32 | symbols::BuiltinTypeAtom::F64)) {
               return Err(format!(
                   "`{name}` is not eligible as a const index: runtime floating/text identity is not canonical structural data"
               , name = name.as_str(syntax)));
           }
           let definition = selected_data(syntax, name, selection)?;
           let declaration = definition.name.source_span();
           if visiting.contains(&declaration) {
               return Ok(());
           }
           if !definition.type_parameters.is_empty() || !definition.lifetime_parameters.is_empty() {
               return Err("generic data const carriers require closed template normalization".to_owned());
           }
           visiting.push(declaration);
           if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
               return Err(format!(
                   "boundary-opaque data `{name}` is not eligible as a const index"
               , name = name.as_str(syntax)));
           }
           if definition.quotient.is_some() {
               return Err(format!(
                   "quotient data `{name}` is not eligible as a structural const index until quotient-backed canonical representatives land"
               , name = name.as_str(syntax)));
           }
           for member in syntax.tables.items.data_members(definition.members) {
               match member {
                   DataMember::Field(field) => validate_selected_const_type(syntax,
                       field.type_reference,
                       visiting,
                       selection,
                       &no_bindings, purpose)?,
                   DataMember::Variant(variant) => {
                       for field in syntax.tables.items.data_payload_fields(variant.payload) {
                           validate_selected_const_type(syntax, field.type_reference, visiting, selection, &no_bindings, purpose)?;
                       }
                   }
                   DataMember::Retired(_) => {}
               }
           }
           visiting.pop();
           Ok(())
       }
       TypeReferenceNode::Generic {
           base_name,
           lifetime_arguments,
           arguments,
       } => {
           let argument_handles = syntax_type_references(syntax).type_reference_handles(*arguments);
           if argument_handles.is_empty() {
               let definition = selected_synthesized_instance(syntax, base_name)?;
               let declaration = definition.name.source_span();
               if visiting.contains(&declaration) {
                   return Ok(());
               }
               visiting.push(declaration);
               for member in syntax.tables.items.data_members(definition.members) {
                   match member {
                       DataMember::Field(field) => validate_selected_const_type(syntax,
                           field.type_reference,
                           visiting,
                           selection,
                           &no_bindings, purpose)?,
                       DataMember::Variant(variant) => {
                           for field in
                               syntax.tables.items.data_payload_fields(variant.payload)
                           {
                               validate_selected_const_type(syntax,
                                   field.type_reference,
                                   visiting,
                                   selection,
                                   &no_bindings, purpose)?;
                           }
                       }
                       DataMember::Retired(_) => {}
                   }
               }
               visiting.pop();
               return Ok(());
           }
           let definition = selected_data(syntax, base_name, selection)?;
           let parameters = syntax.items.type_parameters(definition.type_parameters);
           if !lifetime_arguments.is_empty()
               || !definition.lifetime_parameters.is_empty()
               || argument_handles.len() != arguments.len()
               || parameters.len() != definition.type_parameters.len()
               || parameters.len() != argument_handles.len()
           {
               return Err(
                   "generic const carriers require closed lifetime-free applications"
                       .to_owned(),
               );
           }
           if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
               return Err(format!(
                   "boundary-opaque data `{base_name}` is not eligible as a const index"
               , base_name = base_name.as_str(syntax)));
           }
           if definition.quotient.is_some() {
               return Err(format!(
                   "quotient data `{base_name}` is not eligible as a structural const index until quotient-backed canonical representatives land"
               , base_name = base_name.as_str(syntax)));
           }
           let declaration = definition.name.source_span();
           if visiting.contains(&declaration) {
               return Ok(());
           }
           visiting.push(declaration);
           let next_substitution = substituted_generic_arguments(syntax, parameters, argument_handles, substitution)?;
           for member in syntax.tables.items.data_members(definition.members) {
               match member {
                   DataMember::Field(field) => validate_selected_const_type(syntax,
                       field.type_reference,
                       visiting,
                       selection,
                       &next_substitution, purpose)?,
                   DataMember::Variant(variant) => {
                       for field in syntax.tables.items.data_payload_fields(variant.payload) {
                           validate_selected_const_type(syntax, field.type_reference, visiting, selection, &next_substitution, purpose)?;
                       }
                   }
                   DataMember::Retired(_) => {}
               }
           }
           visiting.pop();
           Ok(())
       }
       TypeReferenceNode::FixedArray {
           element_type,
           length,
       } => {
           declared_fixed_array_length(syntax, length, substitution, selection)?;
           validate_selected_const_type(syntax,
               *element_type,
               visiting,
               selection,
               substitution, purpose)
       }
       TypeReferenceNode::Constrained { base_type, .. } => {
           validate_selected_const_type(syntax, *base_type, visiting, selection, substitution, purpose)
       }
       TypeReferenceNode::SomeOpening(_) => Err("a per-value type opening is not a constant parameter type".to_owned()),
       TypeReferenceNode::Unit => Ok(()),
       TypeReferenceNode::Reference { .. }
       | TypeReferenceNode::Slice { .. }
       | TypeReferenceNode::Callable { .. }

       | TypeReferenceNode::ConstExpression(_)
       | TypeReferenceNode::ConstructorCarrier(_) | TypeReferenceNode::StaticSelection(_)
=> Err(
           "const index types require finite structural values with decidable equality and one canonical form"
               .to_owned(),
       ),
   }
}
