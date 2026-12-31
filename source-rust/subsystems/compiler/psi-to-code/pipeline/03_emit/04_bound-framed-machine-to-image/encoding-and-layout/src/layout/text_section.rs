// We construct and validate `RelocationFreeObjectPlan` records from placed
// machine-code text sections (`construct_relocation_free_object_from_text`,
// `validate_relocation_free_object_from_text`). We derive canonical
// object-local function symbols, deduplicate unresolved foreign-call
// `(boundary, ordinal)` coordinates into sorted import symbols continuing the
// function-symbol sequence, separate fixed-activation calls from import calls,
// and share the underlying text-section byte buffer via `Arc`.
//
// Validation checks the object's internal invariants first, then verifies
// elementwise correspondence against the placed text without constructing a
// duplicate object plan on the happy path; on mismatch, we reconstruct to
// preserve source-error precedence (such as `MissingSemanticEntry`).

// Unit tests live in `mod tests` at the bottom of this file.

use std::sync::Arc;

use crate::{
    ObjectLocalSymbolId, RelocationFreeFunctionSymbol, RelocationFreeObjectError,
    RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
    RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
    RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
    RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall,
    canonical_normalized_foreign_import_symbol_name, canonical_private_machine_symbol_name,
    object_target_policy, validate_relocation_free_object,
};
use machine_code::{RelocationFreeTextSectionPlacement, TextSectionRelocationRequirements};
use optimization_core::OptimizationSelectionIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RelocationFreeObjectFromTextError {
    InvalidObject(RelocationFreeObjectError),
    LengthOverflow,
    MissingSemanticEntry,
    SourceMismatch,
}

pub(crate) fn construct_relocation_free_object_from_text(
    text: &Arc<RelocationFreeTextSectionPlacement>,
    selections: OptimizationSelectionIdentity,
) -> Result<RelocationFreeObjectPlan, RelocationFreeObjectFromTextError> {
    let policy = object_target_policy(text.target);
    let mut symbols = Vec::with_capacity(text.functions.len());
    let mut semantic_entry_symbol = None;
    for (index, function) in text.functions.iter().enumerate() {
        let symbol = ObjectLocalSymbolId::at(0, index)
            .ok_or(RelocationFreeObjectFromTextError::LengthOverflow)?;
        let role = if function.machine == text.semantic_entry {
            semantic_entry_symbol = Some(symbol);
            RelocationFreeObjectSymbolRole::SemanticEntryV1
        } else {
            RelocationFreeObjectSymbolRole::PrivateFunctionV1
        };
        symbols.push(RelocationFreeFunctionSymbol {
            symbol,
            source_function_index: function.source_function_index,
            machine: function.machine,
            name: canonical_private_machine_symbol_name(function.machine).into(),
            section_offset: function.section_offset,
            byte_count: function.byte_count,
            linkage: RelocationFreeObjectSymbolLinkage::ObjectLocalV1,
            role,
        });
    }
    assemble_object(
        text,
        symbols,
        semantic_entry_symbol.ok_or(RelocationFreeObjectFromTextError::MissingSemanticEntry)?,
        policy.text_section_name.to_owned(),
        selections,
    )
}

fn expected_relocation_requirements(
    requirements: TextSectionRelocationRequirements,
) -> RelocationFreeObjectRelocationRequirements {
    match requirements {
        TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1 => {
            RelocationFreeObjectRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1
        }
        TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1 => {
            RelocationFreeObjectRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
        }
        TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1 => {
            RelocationFreeObjectRelocationRequirements::UnresolvedObjectSymbolFieldsV1
        }
    }
}

fn object_matches_text_source(
    text: &Arc<RelocationFreeTextSectionPlacement>,
    selections: OptimizationSelectionIdentity,
    object: &RelocationFreeObjectPlan,
) -> bool {
    use machine_code::NormalizedForeignCallResolutionState as State;

    if object.psi != text.psi
        || object.work_schedule != text.work_schedule
        || object.selected != text.selected
        || object.selections != selections
        || object.target != text.target
        || object.semantic_entry != text.semantic_entry
        || object.text_section.alignment != text.section_alignment
        || object.text_section.byte_count != text.byte_count
        || object.relocation_requirements
            != expected_relocation_requirements(text.relocation_requirements)
        || object.symbols.len() != text.functions.len()
        || object.unresolved_image_addresses != text.unresolved_image_addresses
    {
        return false;
    }

    let object_bytes = object.text_section.bytes();
    let text_bytes = text.bytes.as_slice();
    if !std::ptr::eq(object_bytes, text_bytes) && object_bytes != text_bytes {
        return false;
    }

    for (symbol, function) in object.symbols.iter().zip(&text.functions) {
        if symbol.source_function_index != function.source_function_index
            || symbol.machine != function.machine
            || symbol.section_offset != function.section_offset
            || symbol.byte_count != function.byte_count
        {
            return false;
        }
    }

    // Because `validate_relocation_free_object(object)` already proved that
    // `object.normalized_imports` is strictly sorted with canonical symbols and
    // names, every entry in `object.unresolved_normalized_foreign_calls` binds
    // to its matching import, and every declared import is referenced at least
    // once, matching the import-call and fixed-activation streams elementwise
    // proves the sorted deduplicated import table matches too.
    let mut import_call_index = 0usize;
    let mut fixed_call_index = 0usize;
    for field in &text.unresolved_normalized_foreign_calls {
        match field.state {
            State::UnresolvedImportFieldV1 => {
                let Some(bound) = object
                    .unresolved_normalized_foreign_calls
                    .get(import_call_index)
                else {
                    return false;
                };
                if bound.resolution != *field {
                    return false;
                }
                import_call_index += 1;
            }
            State::UnresolvedFixedActivationFieldV1 => {
                let Some(fixed) = object
                    .unresolved_fixed_activation_calls
                    .get(fixed_call_index)
                else {
                    return false;
                };
                if *fixed != *field {
                    return false;
                }
                fixed_call_index += 1;
            }
        }
    }

    import_call_index == object.unresolved_normalized_foreign_calls.len()
        && fixed_call_index == object.unresolved_fixed_activation_calls.len()
}

pub(crate) fn validate_relocation_free_object_from_text(
    text: &Arc<RelocationFreeTextSectionPlacement>,
    selections: OptimizationSelectionIdentity,
    object: &RelocationFreeObjectPlan,
) -> Result<(), RelocationFreeObjectFromTextError> {
    validate_relocation_free_object(object)
        .map_err(RelocationFreeObjectFromTextError::InvalidObject)?;
    if object_matches_text_source(text, selections, object) {
        return Ok(());
    }
    let _ = construct_relocation_free_object_from_text(text, selections)?;
    Err(RelocationFreeObjectFromTextError::SourceMismatch)
}

fn assemble_object(
    text: &Arc<RelocationFreeTextSectionPlacement>,
    symbols: Vec<RelocationFreeFunctionSymbol>,
    semantic_entry_symbol: ObjectLocalSymbolId,
    text_name: String,
    selections: OptimizationSelectionIdentity,
) -> Result<RelocationFreeObjectPlan, RelocationFreeObjectFromTextError> {
    use machine_code::NormalizedForeignCallResolutionState as State;
    let mut unresolved_fixed_activation_calls = Vec::new();
    let mut normalized_imports = Vec::new();
    let mut unresolved_normalized_foreign_calls = Vec::new();
    if !text.unresolved_normalized_foreign_calls.is_empty() {
        let mut import_keys = Vec::new();
        for field in &text.unresolved_normalized_foreign_calls {
            match field.state {
                State::UnresolvedImportFieldV1 => {
                    import_keys.push((field.boundary, field.ordinal));
                }
                State::UnresolvedFixedActivationFieldV1 => {
                    unresolved_fixed_activation_calls.push(field.clone());
                }
            }
        }
        let import_field_count = import_keys.len();
        if import_field_count > 0 {
            if import_keys.len() > 1 {
                if !import_keys.is_sorted() {
                    import_keys.sort_unstable();
                }
                import_keys.dedup();
            }
            normalized_imports.reserve_exact(import_keys.len());
            for &(boundary, ordinal) in &import_keys {
                let symbol = ObjectLocalSymbolId::at(symbols.len(), normalized_imports.len())
                    .ok_or(RelocationFreeObjectFromTextError::LengthOverflow)?;
                normalized_imports.push(RelocationFreeObjectNormalizedImport {
                    symbol,
                    boundary,
                    ordinal,
                    name: canonical_normalized_foreign_import_symbol_name(boundary, ordinal).into(),
                });
            }
            unresolved_normalized_foreign_calls.reserve_exact(import_field_count);
            let single_import = import_keys.len() == 1;
            for resolution in &text.unresolved_normalized_foreign_calls {
                if resolution.state != State::UnresolvedImportFieldV1 {
                    continue;
                }
                let index = if single_import {
                    0
                } else {
                    import_keys
                        .binary_search(&(resolution.boundary, resolution.ordinal))
                        .expect("import key was collected from import fields")
                };
                unresolved_normalized_foreign_calls.push(
                    RelocationFreeObjectUnresolvedForeignCall {
                        symbol: normalized_imports[index].symbol,
                        resolution: resolution.clone(),
                    },
                );
            }
        }
    }
    let relocation_requirements = expected_relocation_requirements(text.relocation_requirements);
    let object = RelocationFreeObjectPlan {
        psi: text.psi,
        work_schedule: text.work_schedule,
        selected: text.selected.clone(),
        selections,
        target: text.target,
        text_section: RelocationFreeObjectTextSection::new(
            text_name,
            text.section_alignment,
            text.byte_count,
            Arc::clone(text),
        ),
        symbol_policy: RelocationFreeObjectSymbolPolicy::PrivateSemanticMachineSymbolsV1,
        symbols,
        semantic_entry: text.semantic_entry,
        semantic_entry_symbol,
        normalized_imports,
        relocation_record_count: u64::try_from(
            unresolved_normalized_foreign_calls.len()
                + unresolved_fixed_activation_calls.len()
                + text.unresolved_image_addresses.len(),
        )
        .map_err(|_| RelocationFreeObjectFromTextError::LengthOverflow)?,
        unresolved_normalized_foreign_calls,
        unresolved_fixed_activation_calls,
        unresolved_image_addresses: text.unresolved_image_addresses.clone(),
        relocation_requirements,
    };
    validate_relocation_free_object(&object)
        .map_err(RelocationFreeObjectFromTextError::InvalidObject)?;
    Ok(object)
}

#[cfg(test)]
mod tests {
    use super::construct_relocation_free_object_from_text;
    use crate::ObjectLocalSymbolId;
    use machine_code::{
        PlacedFunctionFragment, RelocationFreeTextSectionPlacement, TextSectionPlacementPolicy,
        TextSectionRelocationRequirements,
    };
    use optimization_core::OptimizationSelectionIdentity;
    use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    fn text_with_target(target: NativeTarget) -> RelocationFreeTextSectionPlacement {
        let machine = MachineId::new(7).unwrap();
        RelocationFreeTextSectionPlacement {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([4; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            selected: selected_instructions::SelectedInstructionPlanHandle::of(
                &selected_instructions::test_support::placeholder_plan(5),
            ),
            target,
            semantic_entry: machine,
            semantic_entry_offset: 0,
            policy: TextSectionPlacementPolicy::DenseValidatedFragmentOrderNoPaddingV1,
            section_alignment: crate::object_target_policy(target).text_section_alignment,
            byte_count: 4,
            bytes: vec![0x20, 0, 0, 0xb5],
            functions: vec![PlacedFunctionFragment {
                source_function_index: 0,
                machine,
                section_offset: 0,
                byte_count: 4,
                blocks: vec![],
            }],
            resolved_internal_machine_calls: vec![],
            relocation_requirements:
                TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1,
            unresolved_normalized_foreign_calls: vec![],
            unresolved_image_addresses: Vec::new(),
        }
    }

    #[test]
    fn construction_declares_sorted_imports_and_binds_unresolved_fields() {
        let machine = MachineId::new(7).unwrap();
        let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
        let mut text = text_with_target(NativeTarget::linux_x64());
        text.byte_count = 10;
        text.bytes = vec![0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
        text.functions[0].byte_count = 10;
        text.unresolved_normalized_foreign_calls = vec![
            machine_code::PlacedNormalizedForeignCallResolution {
                kind: machine_code::SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                state: machine_code::NormalizedForeignCallResolutionState::UnresolvedImportFieldV1,
                caller: machine,
                block: selected_instructions::SelectedBlockId(0),
                instruction: selected_instructions::SelectedInstructionId(0),
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(11).unwrap(),
                ),
                boundary,
                ordinal: 2,
                call_function_offset: 0,
                call_section_offset: 0,
                call_byte_count: 5,
                opcode_function_offset: 0,
                opcode_section_offset: 0,
                field_function_offset: 1,
                field_section_offset: 1,
                next_instruction_function_offset: 5,
                next_instruction_section_offset: 5,
                field_byte_width: 4,
                addend: 0,
                callback_materializations: Vec::new(),
            },
            machine_code::PlacedNormalizedForeignCallResolution {
                kind: machine_code::SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                state: machine_code::NormalizedForeignCallResolutionState::UnresolvedImportFieldV1,
                caller: machine,
                block: selected_instructions::SelectedBlockId(0),
                instruction: selected_instructions::SelectedInstructionId(1),
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(12).unwrap(),
                ),
                boundary,
                ordinal: 1,
                call_function_offset: 5,
                call_section_offset: 5,
                call_byte_count: 5,
                opcode_function_offset: 5,
                opcode_section_offset: 5,
                field_function_offset: 6,
                field_section_offset: 6,
                next_instruction_function_offset: 10,
                next_instruction_section_offset: 10,
                field_byte_width: 4,
                addend: 0,
                callback_materializations: Vec::new(),
            },
        ];
        text.relocation_requirements =
            TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1;

        let text = std::sync::Arc::new(text);
        let object = construct_relocation_free_object_from_text(
            &text,
            OptimizationSelectionIdentity::from_bytes([6; 32]),
        )
        .expect("unresolved import fields construct an import plan");
        assert_eq!(
            object.relocation_requirements,
            crate::RelocationFreeObjectRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
        );
        assert_eq!(object.relocation_record_count, 2);
        assert!(std::ptr::eq(
            object.text_section.bytes(),
            text.bytes.as_slice()
        ));
        assert_eq!(
            object
                .normalized_imports
                .iter()
                .map(|import| (import.symbol.get(), import.boundary, import.ordinal))
                .collect::<Vec<_>>(),
            vec![
                (ObjectLocalSymbolId::new(2).unwrap().get(), boundary, 1),
                (ObjectLocalSymbolId::new(3).unwrap().get(), boundary, 2),
            ]
        );
        assert_eq!(
            object
                .unresolved_normalized_foreign_calls
                .iter()
                .map(|field| (field.symbol.get(), field.resolution.ordinal))
                .collect::<Vec<_>>(),
            vec![(3, 2), (2, 1)]
        );
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &text,
                OptimizationSelectionIdentity::from_bytes([6; 32]),
                &object,
            ),
            Ok(())
        );
    }

    #[test]
    fn direct_validation_detects_mismatches_and_preserves_text_error_precedence() {
        let machine = MachineId::new(7).unwrap();
        let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
        let selections = OptimizationSelectionIdentity::from_bytes([6; 32]);
        let mut base = text_with_target(NativeTarget::linux_x64());
        base.byte_count = 15;
        base.bytes = vec![0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
        base.functions[0].byte_count = 15;
        base.unresolved_normalized_foreign_calls = vec![
            machine_code::PlacedNormalizedForeignCallResolution {
                kind: machine_code::SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                state: machine_code::NormalizedForeignCallResolutionState::UnresolvedImportFieldV1,
                caller: machine,
                block: selected_instructions::SelectedBlockId(0),
                instruction: selected_instructions::SelectedInstructionId(0),
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(11).unwrap(),
                ),
                boundary,
                ordinal: 2,
                call_function_offset: 0,
                call_section_offset: 0,
                call_byte_count: 5,
                opcode_function_offset: 0,
                opcode_section_offset: 0,
                field_function_offset: 1,
                field_section_offset: 1,
                next_instruction_function_offset: 5,
                next_instruction_section_offset: 5,
                field_byte_width: 4,
                addend: 0,
                callback_materializations: Vec::new(),
            },
            machine_code::PlacedNormalizedForeignCallResolution {
                kind: machine_code::SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
                state: machine_code::NormalizedForeignCallResolutionState::UnresolvedFixedActivationFieldV1,
                caller: machine,
                block: selected_instructions::SelectedBlockId(0),
                instruction: selected_instructions::SelectedInstructionId(1),
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(12).unwrap(),
                ),
                boundary,
                ordinal: 0,
                call_function_offset: 5,
                call_section_offset: 5,
                call_byte_count: 5,
                opcode_function_offset: 5,
                opcode_section_offset: 5,
                field_function_offset: 6,
                field_section_offset: 6,
                next_instruction_function_offset: 10,
                next_instruction_section_offset: 10,
                field_byte_width: 4,
                addend: 0,
                callback_materializations: Vec::new(),
            },
        ];
        base.relocation_requirements =
            TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1;

        let text = std::sync::Arc::new(base.clone());
        let object = construct_relocation_free_object_from_text(&text, selections)
            .expect("mixed import and fixed-activation fields construct valid object");

        // Cloned Arc with identical content matches without relying on pointer identity.
        let equal_clone = std::sync::Arc::new(base.clone());
        assert_eq!(
            crate::validate_relocation_free_object_from_text(&equal_clone, selections, &object),
            Ok(())
        );

        // Selection mismatch fails closed with SourceMismatch.
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &text,
                OptimizationSelectionIdentity::from_bytes([7; 32]),
                &object,
            ),
            Err(super::RelocationFreeObjectFromTextError::SourceMismatch)
        );

        // Byte mismatch fails closed with SourceMismatch.
        let mut altered_bytes = base.clone();
        altered_bytes.bytes[0] = 0x90;
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &std::sync::Arc::new(altered_bytes),
                selections,
                &object,
            ),
            Err(super::RelocationFreeObjectFromTextError::SourceMismatch)
        );

        // Foreign call mismatch fails closed with SourceMismatch.
        let mut altered_call = base.clone();
        altered_call.unresolved_normalized_foreign_calls[0].ordinal = 9;
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &std::sync::Arc::new(altered_call),
                selections,
                &object,
            ),
            Err(super::RelocationFreeObjectFromTextError::SourceMismatch)
        );

        // Fixed-activation mismatch fails closed with SourceMismatch.
        let mut altered_fixed = base.clone();
        altered_fixed.unresolved_normalized_foreign_calls[1].field_section_offset = 7;
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &std::sync::Arc::new(altered_fixed),
                selections,
                &object,
            ),
            Err(super::RelocationFreeObjectFromTextError::SourceMismatch)
        );

        // Malformed text preserves MissingSemanticEntry error precedence over SourceMismatch.
        let mut missing_entry = base;
        missing_entry.semantic_entry = MachineId::new(99).unwrap();
        assert_eq!(
            crate::validate_relocation_free_object_from_text(
                &std::sync::Arc::new(missing_entry),
                selections,
                &object,
            ),
            Err(super::RelocationFreeObjectFromTextError::MissingSemanticEntry)
        );
    }
}
