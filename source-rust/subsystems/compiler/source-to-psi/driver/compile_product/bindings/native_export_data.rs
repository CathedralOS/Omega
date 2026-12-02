//! Materialize exported immutable `CLayout`/`LayoutStorage` constants and their
//! `PrivateCallbackSlot` relocations for `BuildProduct::SharedLibrary`.

use application_identity::const_value::DecodedCanonicalConstValue;
use diagnostics::{Diagnostic, DriverRefusalKind};
use layout_plans::LayoutPlacementReport;
use lowered_source_publication::source_roster::{
    PreparedExportedDataObject, PreparedExportedDataRelocation,
};
use numeric_literals::{FloatFormat, LandedIntegerType};
use provider_choice_inputs::{ProviderSelection, ProviderSelectionSubject};
use symbols::SymbolHandle;
use typed_trees::TypedTrees;

#[derive(Debug, Clone)]
pub(crate) struct AdmittedNativeExportConstant {
    pub symbol: SymbolHandle,
    pub declaration_path: String,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub source_span: source_text::SourceSpan,
}

/// Encode every exported `CLayout`/`LayoutStorage` constant into target-ordered
/// initialized data bytes and resolve each `PrivateCallbackSlot` demand to its
/// Build-selected checked callback machine.
pub(crate) fn materialize_exported_constants(
    program: &TypedTrees,
    exports: &[AdmittedNativeExportConstant],
    explicit_providers: &[ProviderSelection],
) -> Result<(Vec<PreparedExportedDataObject>, Vec<SymbolHandle>), Vec<Diagnostic>> {
    let mut objects = Vec::with_capacity(exports.len());
    let mut callback_roots = Vec::new();
    let mut diagnostics = Vec::new();

    for export in exports {
        let target_name = export.target.canonical_name();
        let Some(const_decl) = program
            .const_declarations()
            .iter()
            .find(|decl| decl.symbol == export.symbol)
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` lost its typed declaration",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let Some(underlying) = program.unwrapped_type_reference(const_decl.declared_type) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export operand `{}` must be a machine or an immutable `CLayout`/`LayoutStorage` constant",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        if program.layout_storage_arguments(underlying).is_none() {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export operand `{}` must be a machine or an immutable `CLayout`/`LayoutStorage` constant",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        }
        let Some(evaluated) = const_decl.evaluated_value.as_ref() else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` was not evaluated for target `{target_name}`",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let Some(decoded) = evaluated
            .encoding()
            .and_then(application_identity::const_value::decode_declaration_value)
        else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` has an unreadable canonical value",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            );
            continue;
        };
        let Some(plan) = program.plan_laid_layout_for_type(underlying) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` has no evaluated `LayoutStorage` plan for target `{target_name}`",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        };
        let Some(geometry) = plan.geometry_for_target(program, Some(target_name)) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` has no `LayoutStorage` geometry for target `{target_name}`",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        };
        let Some(size) = geometry.validated_layout.size else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` has a dynamic layout size; exported shared-library data requires a fixed size",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        };
        if size == 0 {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` has zero size and cannot be exported as a shared-library data symbol",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        }
        let Ok(size_usize) = usize::try_from(size) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "native export constant `{}` size overflows host address space",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        };
        let mut bytes = vec![0u8; size_usize];
        if let Err(reason) = encode_layout_record(&decoded, &geometry.validated_layout, &mut bytes)
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "failed to materialize native export constant `{}`: {reason}",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            );
            continue;
        }

        let mut relocations = Vec::new();
        let mut reloc_failed = false;
        for demand in &geometry.private_callback_demands {
            let callback_symbol = match resolve_private_callback_machine(
                program,
                &demand.callback_requirement_identity,
                export.target,
                explicit_providers,
            ) {
                Ok(symbol) => symbol,
                Err(reason) => {
                    diagnostics.push(
                        Diagnostic::error(format!(
                            "native export constant `{}`: {reason}",
                            export.declaration_path
                        ))
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    );
                    reloc_failed = true;
                    continue;
                }
            };
            let [LayoutPlacementReport::At { offset }] = demand.placements.as_slice() else {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "native export constant `{}` places `PrivateCallbackSlot` `{}` with a non-pointer placement; shared-library data exports require a single 8-byte `FieldPlan::At` pointer slot",
                        export.declaration_path, demand.slot_identity
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                );
                reloc_failed = true;
                continue;
            };
            if offset.checked_add(8).is_none_or(|end| end > size) {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "native export constant `{}` `PrivateCallbackSlot` `{}` at offset {offset} exceeds the {size}-byte layout",
                        export.declaration_path, demand.slot_identity
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                );
                reloc_failed = true;
                continue;
            }
            if !callback_roots.contains(&callback_symbol) {
                callback_roots.push(callback_symbol);
            }
            relocations.push(PreparedExportedDataRelocation {
                offset: *offset,
                target_symbol: callback_symbol,
            });
        }
        if reloc_failed {
            continue;
        }

        objects.push(PreparedExportedDataObject {
            target: target_name.to_owned(),
            declaration_path: export.declaration_path.clone(),
            bytes,
            align: geometry.validated_layout.align.max(1),
            relocations,
        });
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok((objects, callback_roots))
}

fn resolve_private_callback_machine(
    program: &TypedTrees,
    requirement_identity: &str,
    target: semantic_vocabulary::source_selections::ProductTarget,
    explicit_providers: &[ProviderSelection],
) -> Result<SymbolHandle, String> {
    let mut matches = Vec::new();

    for selection in explicit_providers {
        if selection.target.is_some_and(|selected| selected != target) {
            continue;
        }
        let Some(conformance) = program
            .conformances()
            .iter()
            .find(|conformance| conformance.symbol == selection.provider_type.symbol)
        else {
            continue;
        };
        for row in &conformance.rows {
            if !row.realization_machine.is_valid() {
                continue;
            }
            let subject_matches = match &selection.subject {
                ProviderSelectionSubject::BoundaryTrait(trait_id) => {
                    row.declaring_trait == trait_id.symbol
                        || conformance.trait_symbol == trait_id.symbol
                }
                ProviderSelectionSubject::BoundaryRequirement(req_id) => {
                    row.requirement == req_id.symbol
                }
                ProviderSelectionSubject::BoundaryOperatorFamily(_) => false,
            };
            if !subject_matches {
                continue;
            }
            let Some((boundary, signature)) = program.trait_machine_signature(row.requirement)
            else {
                continue;
            };
            let candidate_identity =
                program.trait_requirement_callable_identity_text(boundary, signature);
            if candidate_identity == requirement_identity
                && !matches.contains(&row.realization_machine)
            {
                matches.push(row.realization_machine);
            }
        }
    }

    match matches.as_slice() {
        [machine] => Ok(*machine),
        [] => Err(format!(
            "no `Build::select_provider` binding supplies `PrivateCallbackSlot` requirement `{requirement_identity}` for target `{}`",
            target.canonical_name()
        )),
        _ => Err(format!(
            "multiple `Build::select_provider` bindings compete for `PrivateCallbackSlot` requirement `{requirement_identity}` on target `{}`",
            target.canonical_name()
        )),
    }
}

fn encode_layout_record(
    value: &DecodedCanonicalConstValue,
    layout: &layout_plans::LayoutPlanReport,
    out: &mut [u8],
) -> Result<(), String> {
    let DecodedCanonicalConstValue::Record { fields, .. } = value else {
        return Err("exported `LayoutStorage` constant did not evaluate to a record".into());
    };
    for entry in &layout.entries {
        let Some((_, field_value)) = fields.iter().find(|(name, _)| name == &entry.field) else {
            return Err(format!(
                "evaluated record is missing layout field `{}`",
                entry.field
            ));
        };
        match entry.placement {
            LayoutPlacementReport::At { offset } => {
                let start = usize::try_from(offset)
                    .map_err(|_| format!("field `{}` offset overflows", entry.field))?;
                encode_value_at(field_value, out, start)?;
            }
            LayoutPlacementReport::IntegerAt {
                offset,
                stored_width,
                ..
            } => {
                let start = usize::try_from(offset)
                    .map_err(|_| format!("field `{}` offset overflows", entry.field))?;
                let width = usize::try_from(stored_width)
                    .map_err(|_| format!("field `{}` width overflows", entry.field))?;
                let bits = integer_to_u128(field_value)?;
                let le = bits.to_le_bytes();
                if width == 0 || width > le.len() || start + width > out.len() {
                    return Err(format!(
                        "field `{}` placement ({start}..+{width}) exceeds {}-byte buffer",
                        entry.field,
                        out.len()
                    ));
                }
                out[start..start + width].copy_from_slice(&le[..width]);
            }
            LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } => {
                let start = usize::try_from(container)
                    .map_err(|_| format!("field `{}` container offset overflows", entry.field))?;
                let byte_width = usize::try_from(container_width / 8)
                    .map_err(|_| format!("field `{}` container width overflows", entry.field))?;
                if byte_width == 0 || byte_width > 16 || start + byte_width > out.len() {
                    return Err(format!(
                        "field `{}` bitfield container exceeds buffer",
                        entry.field
                    ));
                }
                let src = integer_to_u128(field_value)?;
                let mask = if width >= 128 {
                    u128::MAX
                } else {
                    (1u128 << width) - 1
                };
                let shifted = ((src >> source_lsb) & mask) << destination_lsb;
                let mut container_bytes = [0u8; 16];
                container_bytes[..byte_width].copy_from_slice(&out[start..start + byte_width]);
                let existing = u128::from_le_bytes(container_bytes);
                let updated = (existing & !(mask << destination_lsb)) | shifted;
                out[start..start + byte_width]
                    .copy_from_slice(&updated.to_le_bytes()[..byte_width]);
            }
        }
    }
    Ok(())
}

fn encode_value_at(
    value: &DecodedCanonicalConstValue,
    out: &mut [u8],
    start: usize,
) -> Result<usize, String> {
    match value {
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => {
            let width = integer_byte_width(*integer_type)?;
            if start + width > out.len() {
                return Err(format!(
                    "integer at offset {start} ({width} bytes) exceeds {}-byte buffer",
                    out.len()
                ));
            }
            let bits = integer_bigint_to_u128(*integer_type, value)?;
            out[start..start + width].copy_from_slice(&bits.to_le_bytes()[..width]);
            Ok(width)
        }
        DecodedCanonicalConstValue::Boolean(flag) => {
            if start + 1 > out.len() {
                return Err(format!(
                    "boolean at offset {start} exceeds {}-byte buffer",
                    out.len()
                ));
            }
            out[start] = u8::from(*flag);
            Ok(1)
        }
        DecodedCanonicalConstValue::Float { format, bits } => {
            let width = match format {
                FloatFormat::F32 => 4,
                FloatFormat::F64 => 8,
            };
            if start + width > out.len() {
                return Err(format!(
                    "float at offset {start} ({width} bytes) exceeds {}-byte buffer",
                    out.len()
                ));
            }
            out[start..start + width].copy_from_slice(&bits.to_le_bytes()[..width]);
            Ok(width)
        }
        DecodedCanonicalConstValue::Array { values, .. } => {
            let mut cursor = start;
            for element in values {
                let written = encode_value_at(element, out, cursor)?;
                cursor += written;
            }
            Ok(cursor - start)
        }
        _ => Err(format!(
            "unsupported constant field value in exported `LayoutStorage` record: {value:?}"
        )),
    }
}

fn integer_to_u128(value: &DecodedCanonicalConstValue) -> Result<u128, String> {
    match value {
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => integer_bigint_to_u128(*integer_type, value),
        DecodedCanonicalConstValue::Boolean(flag) => Ok(u128::from(*flag)),
        _ => Err("expected integer or boolean value for bitfield/integer placement".into()),
    }
}

fn integer_byte_width(integer_type: LandedIntegerType) -> Result<usize, String> {
    let bits = integer_type
        .bit_width()
        .ok_or_else(|| format!("unbounded integer `{integer_type}` has no fixed byte width"))?;
    if bits == 0 || !bits.is_multiple_of(8) || bits > 128 {
        return Err(format!(
            "unsupported integer bit width {bits} for `{integer_type}`"
        ));
    }
    Ok((bits / 8) as usize)
}

fn integer_bigint_to_u128(
    integer_type: LandedIntegerType,
    value: &bignum::BigInt,
) -> Result<u128, String> {
    if integer_type.is_signed() {
        value
            .to_i128()
            .map(|signed| signed as u128)
            .ok_or_else(|| "signed integer constant out of i128 range".to_owned())
    } else {
        value
            .to_u128()
            .ok_or_else(|| "unsigned integer constant out of u128 range".to_owned())
    }
}
