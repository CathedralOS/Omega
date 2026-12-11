//! Validate compiler-owned native binding carriers and their closed widths.

mod function_field;
pub use function_field::{is_function_field_binding, validate_function_field_binding};

use crate::source_state::TypedTrees;
use crate::source_state::data::{DataDefinition, DataMember, TypeParameterKind};
use crate::source_state::types::{
    FixedArrayLength, PrimitiveType, TypeReferenceHandle, TypeReferenceNode,
};
use application_identity::const_value::DecodedCanonicalConstValue;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolHandle;

fn locator_error(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic::error(message).with_refusal_kind(TypingRefusalKind::NativeLocatorInvalid)]
}

#[derive(Debug, Clone, Copy)]
pub struct NativeLocatorVocabulary {
    pub binding: SymbolHandle,
    pub dll_import: SymbolHandle,
}

pub fn vocabulary(
    typed: &TypedTrees,
    in_scope: impl Fn(SymbolHandle) -> bool,
) -> Result<NativeLocatorVocabulary, Vec<Diagnostic>> {
    let mut binding = None;
    let mut dll_import = None;
    for definition in typed.data_definitions() {
        let slot = match definition.name.as_str() {
            "ForeignBinding" => &mut binding,
            "DllImport" => &mut dll_import,
            _ => continue,
        };
        if definition.generic_instance.is_some()
            || !definition.is_public
            || definition.supply_mode != language_core::DataSupplyMode::CheckedShape
            || !in_scope(definition.symbol)
            || !typed
                .symbols
                .core_vocabulary(definition.symbol)
                .is_some_and(|vocabulary| {
                    matches!(
                        vocabulary,
                        language_core::core_vocabulary::CoreVocabulary::ExternalBinding(_)
                    )
                })
        {
            continue;
        }
        if slot.is_some() {
            return Err(locator_error(
                "native locator requires the unique compiler-owned ForeignBinding and DllImport vocabulary",
            ));
        }
        *slot = Some(definition);
    }
    let (Some(binding), Some(dll_import)) = (binding, dll_import) else {
        return Err(locator_error(
            "native locator requires the unique compiler-owned ForeignBinding and DllImport vocabulary",
        ));
    };
    let binding_parameters = exact_width_parameters(typed, binding)?;
    let import_parameters = exact_width_parameters(typed, dll_import)?;
    validate_dll_import_shape(typed, dll_import, import_parameters)?;
    validate_binding_shape(typed, binding, binding_parameters, dll_import.symbol)?;
    Ok(NativeLocatorVocabulary {
        binding: binding.symbol,
        dll_import: dll_import.symbol,
    })
}

pub fn application_widths(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Result<[u64; 3], Vec<Diagnostic>> {
    let application = binding_application(typed, reference).map_err(locator_error)?;
    let TypeReferenceNode::Generic { base_symbol, .. } =
        typed.type_reference_table.type_reference(application)
    else {
        return Err(locator_error(
            "native locator lost its exact generic origin",
        ));
    };
    let binding = exact_vocabulary(
        typed,
        *base_symbol,
        language_core::core_vocabulary::ExternalBindingVocabulary::ForeignBinding,
    )?;
    let import_symbol = typed
        .data_members(binding)
        .first()
        .and_then(DataMember::as_variant)
        .and_then(|variant| typed.data_payload_fields(variant).first())
        .and_then(|field| {
            match typed
                .type_reference_table
                .type_reference(field.type_reference)
            {
                TypeReferenceNode::Generic { base_symbol, .. } => Some(*base_symbol),
                _ => None,
            }
        })
        .ok_or_else(|| {
            locator_error("compiler-owned ForeignBinding lost its exact DllImport payload")
        })?;
    let import = exact_vocabulary(
        typed,
        import_symbol,
        language_core::core_vocabulary::ExternalBindingVocabulary::DllImport,
    )?;
    let parameters = exact_width_parameters(typed, binding)?;
    let import_parameters = exact_width_parameters(typed, import)?;
    validate_dll_import_shape(typed, import, import_parameters)?;
    validate_binding_shape(typed, binding, parameters, import.symbol)?;
    binding_widths_from_application(typed, binding.symbol, application).map_err(locator_error)
}

pub fn export_application_widths(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Result<[u64; 3], Vec<Diagnostic>> {
    let application = binding_application(typed, reference).map_err(locator_error)?;
    let TypeReferenceNode::Generic { base_symbol, .. } =
        typed.type_reference_table.type_reference(application)
    else {
        return Err(locator_error(
            "foreign export locator lost its exact generic origin",
        ));
    };
    let export = exact_vocabulary(
        typed,
        *base_symbol,
        language_core::core_vocabulary::ExternalBindingVocabulary::ForeignExport,
    )?;
    let parameters = exact_export_width_parameters(typed, export)?;
    validate_foreign_export_shape(typed, export, parameters)?;
    binding_widths_from_application(typed, export.symbol, application).map_err(locator_error)
}

fn exact_export_width_parameters(
    typed: &TypedTrees,
    definition: &DataDefinition,
) -> Result<[SymbolHandle; 3], Vec<Diagnostic>> {
    exact_named_width_parameters(
        typed,
        definition,
        ["SymbolLength", "VersionLength", "SectionLength"],
    )
}

fn validate_foreign_export_shape(
    typed: &TypedTrees,
    definition: &DataDefinition,
    widths: [SymbolHandle; 3],
) -> Result<(), Vec<Diagnostic>> {
    let members = typed.data_members(definition);
    let expected = [
        ("PeByName", &["export", "section"][..]),
        ("PeByOrdinal", &["ordinal", "export", "section"][..]),
        ("ElfVersioned", &["symbol", "version", "section"][..]),
        ("MachOSymbol", &["symbol", "section"][..]),
        ("WasmExport", &["name"][..]),
    ];
    if members.len() != expected.len() {
        return Err(locator_error(
            "compiler-owned ForeignExport case set drifted",
        ));
    }
    for (index, (member, (variant_name, field_names))) in members.iter().zip(expected).enumerate() {
        let Some(variant) = member.as_variant() else {
            return Err(locator_error(
                "compiler-owned ForeignExport must remain a closed case sum",
            ));
        };
        let fields = typed.data_payload_fields(variant);
        if variant.name.as_str() != variant_name
            || fields.len() != field_names.len()
            || fields
                .iter()
                .zip(field_names)
                .any(|(field, name)| field.name.as_str() != *name)
        {
            return Err(locator_error(format!(
                "compiler-owned ForeignExport::{variant_name} shape drifted"
            )));
        }
        match index {
            0 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[2])?;
            }
            1 => {
                if typed.primitive_type_reference(fields[0].type_reference)
                    != Some(PrimitiveType::Integer(
                        numerics::integer_carrier::FixedInteger::unsigned(16),
                    ))
                {
                    return Err(locator_error(
                        "compiler-owned PeByOrdinal ordinal must remain u16",
                    ));
                }
                require_fixed_bytes(typed, fields[1].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[2].type_reference, widths[2])?;
            }
            2 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[1])?;
                require_fixed_bytes(typed, fields[2].type_reference, widths[2])?;
            }
            3 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[2])?;
            }
            4 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
            }
            _ => unreachable!(),
        }
    }
    Ok(())
}

fn vocabulary_name(
    vocabulary: language_core::core_vocabulary::ExternalBindingVocabulary,
) -> &'static str {
    match vocabulary {
        language_core::core_vocabulary::ExternalBindingVocabulary::FunctionFieldBinding => {
            "FunctionFieldBinding"
        }
        language_core::core_vocabulary::ExternalBindingVocabulary::ForeignBinding => {
            "ForeignBinding"
        }
        language_core::core_vocabulary::ExternalBindingVocabulary::DllImport => "DllImport",
        language_core::core_vocabulary::ExternalBindingVocabulary::ForeignExport => "ForeignExport",
    }
}

pub(super) fn exact_vocabulary_definition<'a>(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    definition: &'a DataDefinition,
    vocabulary: language_core::core_vocabulary::ExternalBindingVocabulary,
) -> Result<&'a DataDefinition, Vec<Diagnostic>> {
    let admitted = typed.symbols.core_vocabulary(symbol)
        == Some(language_core::core_vocabulary::CoreVocabulary::ExternalBinding(vocabulary))
        && definition.generic_instance.is_none()
        && definition.is_public
        && definition.supply_mode == language_core::DataSupplyMode::CheckedShape;
    if !admitted {
        let name = vocabulary_name(vocabulary);
        return Err(locator_error(format!(
            "native binding requires the exact compiler-owned `{name}` declaration"
        )));
    }
    Ok(definition)
}

fn exact_vocabulary(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    vocabulary: language_core::core_vocabulary::ExternalBindingVocabulary,
) -> Result<&DataDefinition, Vec<Diagnostic>> {
    let definition = typed
        .unique_data_definition_by_symbol(symbol)
        .ok_or_else(|| {
            let name = vocabulary_name(vocabulary);
            locator_error(format!(
                "native binding lost the exact `{name}` template declaration"
            ))
        })?;
    exact_vocabulary_definition(typed, symbol, definition, vocabulary)
}

fn binding_application(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Result<TypeReferenceHandle, String> {
    match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. } => typed
            .unique_data_definition_by_symbol(*symbol)
            .and_then(|definition| definition.generic_instance)
            .ok_or_else(|| "native locator must return a closed Binding application".to_owned()),
        TypeReferenceNode::Generic { .. } => Ok(reference),
        _ => Err("native locator must return a closed Binding application".to_owned()),
    }
}

fn exact_named_width_parameters(
    typed: &TypedTrees,
    definition: &DataDefinition,
    names: [&str; 3],
) -> Result<[SymbolHandle; 3], Vec<Diagnostic>> {
    let parameters = typed.data_type_parameters(definition);
    if parameters.len() != 3 {
        return Err(locator_error(format!(
            "compiler-owned `{}` must retain exactly three width parameters",
            definition.name
        )));
    }
    let mut symbols = [SymbolHandle::invalid(); 3];
    for (index, (parameter, expected_name)) in parameters.iter().zip(names).enumerate() {
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return Err(locator_error(format!(
                "compiler-owned `{}` parameter `{expected_name}` must remain const u64",
                definition.name
            )));
        };
        if parameter.name.as_str() != expected_name
            || typed.primitive_type_reference(type_reference) != Some(PrimitiveType::U64)
        {
            return Err(locator_error(format!(
                "compiler-owned `{}` parameter `{expected_name}` drifted from const u64",
                definition.name
            )));
        }
        symbols[index] = parameter.symbol;
    }
    Ok(symbols)
}

fn exact_width_parameters(
    typed: &TypedTrees,
    definition: &DataDefinition,
) -> Result<[SymbolHandle; 3], Vec<Diagnostic>> {
    exact_named_width_parameters(
        typed,
        definition,
        ["ObjectLength", "SymbolLength", "VersionLength"],
    )
}

fn validate_dll_import_shape(
    typed: &TypedTrees,
    definition: &DataDefinition,
    widths: [SymbolHandle; 3],
) -> Result<(), Vec<Diagnostic>> {
    let members = typed.data_members(definition);
    let expected = [
        ("PeByName", &["library", "export"][..]),
        ("PeByOrdinal", &["library", "ordinal"][..]),
        ("ElfVersioned", &["object", "symbol", "version"][..]),
        ("MachODylibSymbol", &["install_name", "symbol"][..]),
        ("WasmImport", &["module", "name"][..]),
    ];
    if members.len() != expected.len() {
        return Err(locator_error("compiler-owned DllImport case set drifted"));
    }
    for (index, (member, (variant_name, field_names))) in members.iter().zip(expected).enumerate() {
        let Some(variant) = member.as_variant() else {
            return Err(locator_error(
                "compiler-owned DllImport must remain a closed case sum",
            ));
        };
        let fields = typed.data_payload_fields(variant);
        if variant.name.as_str() != variant_name
            || fields.len() != field_names.len()
            || fields
                .iter()
                .zip(field_names)
                .any(|(field, name)| field.name.as_str() != *name)
        {
            return Err(locator_error(format!(
                "compiler-owned DllImport::{variant_name} shape drifted"
            )));
        }
        match index {
            0 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[1])?;
            }
            1 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                if typed.primitive_type_reference(fields[1].type_reference)
                    != Some(PrimitiveType::Integer(
                        numerics::integer_carrier::FixedInteger::unsigned(16),
                    ))
                {
                    return Err(locator_error(
                        "compiler-owned PeByOrdinal ordinal must remain u16",
                    ));
                }
            }
            2 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[1])?;
                require_fixed_bytes(typed, fields[2].type_reference, widths[2])?;
            }
            3 | 4 => {
                require_fixed_bytes(typed, fields[0].type_reference, widths[0])?;
                require_fixed_bytes(typed, fields[1].type_reference, widths[1])?;
            }
            _ => unreachable!(),
        }
    }
    Ok(())
}

fn validate_binding_shape(
    typed: &TypedTrees,
    definition: &DataDefinition,
    widths: [SymbolHandle; 3],
    dll_import: SymbolHandle,
) -> Result<(), Vec<Diagnostic>> {
    let Some(
        [
            DataMember::Variant(import_variant),
            DataMember::Variant(syscall_variant),
        ],
    ) = typed.data_members(definition).as_array()
    else {
        return Err(locator_error(
            "compiler-owned Binding must retain the exact DllImport and Syscall cases",
        ));
    };
    let Some([field]) = typed.data_payload_fields(import_variant).as_array() else {
        return Err(locator_error(
            "compiler-owned ForeignBinding::DllImport payload drifted",
        ));
    };
    if import_variant.name.as_str() != "DllImport" || field.name.as_str() != "import" {
        return Err(locator_error(
            "compiler-owned ForeignBinding::DllImport names drifted",
        ));
    }
    let TypeReferenceNode::Generic {
        base_symbol,
        arguments,
        ..
    } = typed
        .type_reference_table
        .type_reference(field.type_reference)
    else {
        return Err(locator_error(
            "compiler-owned Binding payload must remain an exact DllImport application",
        ));
    };
    let arguments = typed
        .type_reference_table
        .type_reference_handles(*arguments);
    if *base_symbol != dll_import || arguments.len() != 3 {
        return Err(locator_error(
            "compiler-owned Binding payload generic identity drifted",
        ));
    }
    for (argument, expected) in arguments.iter().zip(widths) {
        let Some(symbol) = typed
            .type_reference_table
            .type_reference(*argument)
            .as_named_symbol()
        else {
            return Err(locator_error(
                "compiler-owned Binding widths must pass through exact const binders",
            ));
        };
        if symbol != expected {
            return Err(locator_error(
                "compiler-owned Binding width binder identity drifted",
            ));
        }
    }
    let Some([number]) = typed.data_payload_fields(syscall_variant).as_array() else {
        return Err(locator_error(
            "compiler-owned ForeignBinding::Syscall payload drifted",
        ));
    };
    if syscall_variant.name.as_str() != "Syscall"
        || number.name.as_str() != "number"
        || typed.primitive_type_reference(number.type_reference) != Some(PrimitiveType::U64)
    {
        return Err(locator_error(
            "compiler-owned ForeignBinding::Syscall must retain one u64 `number` field",
        ));
    }
    Ok(())
}

fn require_fixed_bytes(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
    width: SymbolHandle,
) -> Result<(), Vec<Diagnostic>> {
    let TypeReferenceNode::FixedArray {
        element_type,
        length: FixedArrayLength::ConstParameter { symbol, .. },
    } = typed.type_reference_table.type_reference(reference)
    else {
        return Err(locator_error(
            "compiler-owned foreign coordinate must remain a const-sized byte array",
        ));
    };
    if *symbol != width || typed.primitive_type_reference(*element_type) != Some(PrimitiveType::U8)
    {
        return Err(locator_error(
            "compiler-owned foreign coordinate width or element type drifted",
        ));
    }
    Ok(())
}

pub fn binding_widths(
    typed: &TypedTrees,
    binding_symbol: SymbolHandle,
    return_type: TypeReferenceHandle,
) -> Result<[u64; 3], String> {
    let application = match typed.type_reference_table.type_reference(return_type) {
        TypeReferenceNode::Named { symbol, .. } => typed
            .data_definition_by_symbol(*symbol)
            .and_then(|definition| definition.generic_instance)
            .ok_or_else(|| {
                "ordinary external `via` producer must return a closed Binding application"
                    .to_owned()
            })?,
        TypeReferenceNode::Generic { .. } => return_type,
        _ => {
            return Err(
                "ordinary external `via` producer must return a closed Binding application"
                    .to_owned(),
            );
        }
    };
    binding_widths_from_application(typed, binding_symbol, application)
}

fn binding_widths_from_application(
    typed: &TypedTrees,
    binding_symbol: SymbolHandle,
    application: TypeReferenceHandle,
) -> Result<[u64; 3], String> {
    let TypeReferenceNode::Generic {
        base_symbol,
        arguments,
        ..
    } = typed.type_reference_table.type_reference(application)
    else {
        return Err(
            "ordinary external `via` producer return lost its generic Binding origin".to_owned(),
        );
    };
    let arguments = typed
        .type_reference_table
        .type_reference_handles(*arguments);
    if *base_symbol != binding_symbol || arguments.len() != 3 {
        return Err("ordinary external `via` producer must return the exact compiler-owned ForeignBinding<ObjectLength, SymbolLength, VersionLength>".to_owned());
    }
    let mut widths = [0u64; 3];
    for (width, &type_reference) in widths.iter_mut().zip(arguments) {
        let DecodedCanonicalConstValue::Integer { value, .. } = typed
            .static_operand_from_type_reference(type_reference)
            .and_then(|argument| typed.callable_scalar_value(PrimitiveType::U64, &argument))
            .map_err(|reason| {
                format!("foreign binding byte length requires a closed u64: {reason}")
            })?
        else {
            return Err("foreign binding byte length requires an integer".to_owned());
        };
        *width = value
            .to_u64()
            .ok_or("foreign binding byte length does not fit u64")?;
    }
    Ok(widths)
}
