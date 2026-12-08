//! Internal scalar call and normalized foreign call template encoding with callback materialization.

use super::*;

macro_rules! selected_unresolved_fixup {
    ($encoded:expr, $fixup:expr, $kind:expr, $state:expr, $callbacks:expr) => {
        (
            $encoded.bytes().to_vec(),
            $encoded.effects().clone(),
            SelectedFormNormalizedForeignCallFixup {
                kind: $kind,
                state: $state,
                boundary: $fixup.boundary,
                ordinal: $fixup.ordinal,
                opcode_row_offset: $fixup.opcode_byte_offset,
                patch_row_offset: $fixup.patch_byte_offset,
                reference_row_offset: $fixup.reference_byte_offset,
                patch_byte_width: $fixup.patch_byte_width,
                addend: 0,
                callbacks: $callbacks,
            },
        )
    };
}

pub(super) fn encode_scalar_call(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let views = operand_views(machine);
    if kind
        .call_target()
        .is_some_and(|target| target.indirect_code_offset().is_some())
    {
        let (bytes, effects) = match target.architecture {
            Architecture::Aarch64 => isa_aarch64::encode_aarch64_selected_dynamic_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::Aarch64ScalarCall)?,
            Architecture::X86_64 => isa_x86_64::encode_x86_64_selected_dynamic_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::X86_64ScalarCall)?,
            Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
        };
        return validated_encoded_draft(
            instruction,
            machine,
            &effects,
            bytes,
            SelectedFormEncodingState::Encoded,
        );
    }
    let (bytes, effects, fixup) = match target.architecture {
        Architecture::X86_64 => {
            let encoded = encode_x86_64_selected_scalar_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::X86_64ScalarCall)?;
            let target_fixup = encoded.fixup();
            let kind = match target_fixup.kind {
                X86_64ScalarCallFixupKind::Relative32FromNextInstructionToInternalMachineV1 => {
                    SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1
                }
                X86_64ScalarCallFixupKind::JumpRelative32FromNextInstructionToInternalMachineV1 => {
                    SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1
                }
            };
            let state = match target_fixup.state {
                X86_64ScalarCallFixupState::UnresolvedZeroFieldV1 => {
                    SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
                }
            };
            (
                encoded.bytes().to_vec(),
                encoded.effects().clone(),
                SelectedFormInternalMachineFixup {
                    kind,
                    state,
                    callee: target_fixup.callee,
                    opcode_row_offset: target_fixup.opcode_byte_offset,
                    patch_row_offset: target_fixup.patch_byte_offset,
                    reference_row_offset: target_fixup.reference_byte_offset,
                    patch_byte_width: target_fixup.patch_byte_width,
                    addend: 0,
                },
            )
        }
        Architecture::Aarch64 => {
            let encoded = encode_aarch64_selected_scalar_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &machine.alternative.encoded,
            )
            .map_err(Error::Aarch64ScalarCall)?;
            let target_fixup = encoded.fixup();
            let kind = match target_fixup.kind {
                Aarch64ScalarCallFixupKind::SignedImmediate26WordsFromInstructionToInternalMachineV1 => {
                    SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1
                }
                Aarch64ScalarCallFixupKind::BranchImmediate26WordsFromInstructionToInternalMachineV1 => {
                    SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1
                }
            };
            let state = match target_fixup.state {
                Aarch64ScalarCallFixupState::UnresolvedZeroImmediateV1 => {
                    SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
                }
            };
            (
                encoded.bytes().to_vec(),
                encoded.effects().clone(),
                SelectedFormInternalMachineFixup {
                    kind,
                    state,
                    callee: target_fixup.callee,
                    opcode_row_offset: target_fixup.opcode_byte_offset,
                    patch_row_offset: target_fixup.patch_byte_offset,
                    reference_row_offset: target_fixup.reference_byte_offset,
                    patch_byte_width: target_fixup.patch_byte_width,
                    addend: 0,
                },
            )
        }
        Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
    };
    validated_encoded_draft(
        instruction,
        machine,
        &effects,
        bytes,
        SelectedFormEncodingState::UnresolvedInternalMachineCall {
            fixup: Box::new(fixup),
        },
    )
}

pub(super) fn encode_normalized_foreign_call(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    foreign_calls: &[SelectedNormalizedForeignCall],
) -> Result<SelectedFormEncodedRowDraft, Error> {
    let record = normalized_foreign_call_record(target, instruction, kind, foreign_calls)?;
    let views = operand_views(machine);
    let accesses = machine
        .operands
        .iter()
        .map(|operand| operand.access)
        .collect::<Vec<_>>();
    if record.call.binding.table_dispatch().is_some() {
        let (bytes, reads, writes, effects) = match target.architecture {
            Architecture::X86_64 => {
                let encoded = isa_x86_64::encode_x86_64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    &views,
                    &accesses,
                )
                .map_err(Error::X86_64)?;
                selected_encoded_parts!(encoded)
            }
            Architecture::Aarch64 => {
                let encoded = isa_aarch64::encode_aarch64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    &views,
                    &accesses,
                )
                .map_err(Error::Aarch64)?;
                selected_encoded_parts!(encoded)
            }
            Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
        };
        validate_operand_footprint(instruction, machine, &effects, &reads, &writes)?;
        return validated_encoded_draft(
            instruction,
            machine,
            &effects,
            bytes,
            SelectedFormEncodingState::Encoded,
        );
    }
    if let Some(binding) = record.call.binding.system_call() {
        if !record.call.callbacks.is_empty() {
            return Err(Error::ArtifactMismatch);
        }
        let (bytes, reads, writes, effects) = match target.architecture {
            Architecture::X86_64 => {
                let encoded = isa_x86_64::encode_x86_64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    &views,
                    &accesses,
                    binding.number,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                selected_encoded_parts!(encoded)
            }
            Architecture::Aarch64 => {
                let encoded = isa_aarch64::encode_aarch64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    &views,
                    &accesses,
                    binding.number,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                selected_encoded_parts!(encoded)
            }
            Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
        };
        validate_operand_footprint(instruction, machine, &effects, &reads, &writes)?;
        return validated_encoded_draft(
            instruction,
            machine,
            &effects,
            bytes,
            SelectedFormEncodingState::Encoded,
        );
    }
    let destinations = callback_destinations(record)?;
    let (bytes, effects, fixup) = match target.architecture {
        Architecture::X86_64 => {
            let destinations = destinations
                .iter()
                .map(|destination| match destination {
                    CallbackAddressDestination::Register(register) => Ok(
                        X86_64CallbackMaterializationDestination::Register(*register),
                    ),
                    CallbackAddressDestination::RecordField {
                        root_register,
                        placements,
                    } => Ok(X86_64CallbackMaterializationDestination::RecordField {
                        root_register: *root_register,
                        placements: placements.clone(),
                    }),
                    CallbackAddressDestination::OutgoingStack { byte_offset } => {
                        Ok(X86_64CallbackMaterializationDestination::OutgoingStack {
                            byte_offset: *byte_offset,
                        })
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            let encoded = encode_x86_64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &accesses,
                &machine.alternative.encoded,
                &destinations,
                record,
            )
            .map_err(Error::X86_64NormalizedForeignCall)?;
            let target_fixup = encoded.fixup();
            let kind = match target_fixup.kind {
                X86_64NormalizedForeignCallFixupKind::Relative32FromNextInstructionToNormalizedForeignImportV1 => {
                    SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1
                }
            };
            let state = match target_fixup.state {
                X86_64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1 => {
                    SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
                }
                X86_64NormalizedForeignCallFixupState::UnresolvedImportFieldV1 => {
                    SelectedFormNormalizedForeignCallFixupState::UnresolvedImportFieldV1
                }
            };
            let callbacks = target_fixup
                .callbacks
                .iter()
                .map(|callback| SelectedFormCallbackMaterialization {
                    destination: match callback.destination.clone() {
                        X86_64CallbackMaterializationDestination::Register(register) => {
                            CallbackAddressDestination::Register(register)
                        }
                        X86_64CallbackMaterializationDestination::RecordField {
                            root_register,
                            placements,
                        } => CallbackAddressDestination::RecordField {
                            root_register,
                            placements,
                        },
                        X86_64CallbackMaterializationDestination::OutgoingStack { byte_offset } => {
                            CallbackAddressDestination::OutgoingStack { byte_offset }
                        }
                    },
                    code_row_offset: callback.materialization_byte_offset,
                    code_byte_count: callback.materialization_byte_count,
                    encoding: SelectedFormCallbackMaterializationEncoding::X86_64Relative32 {
                        patch_row_offset: callback.relocation_byte_offset,
                    },
                })
                .collect();
            selected_unresolved_fixup!(encoded, target_fixup, kind, state, callbacks)
        }
        Architecture::Aarch64 => {
            let destinations = destinations
                .iter()
                .map(|destination| match destination {
                    CallbackAddressDestination::Register(register) => Ok(
                        Aarch64CallbackMaterializationDestination::Register(*register),
                    ),
                    CallbackAddressDestination::RecordField {
                        root_register,
                        placements,
                    } => Ok(Aarch64CallbackMaterializationDestination::RecordField {
                        root_register: *root_register,
                        placements: placements.clone(),
                    }),
                    CallbackAddressDestination::OutgoingStack { .. } => {
                        Err(Error::ArtifactMismatch)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            let encoded = encode_aarch64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                &views,
                &accesses,
                &machine.alternative.encoded,
                &destinations,
                record,
            )
            .map_err(Error::Aarch64NormalizedForeignCall)?;
            let target_fixup = encoded.fixup();
            let kind = match target_fixup.kind {
                Aarch64NormalizedForeignCallFixupKind::BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1 => {
                    SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
                }
            };
            let state = match target_fixup.state {
                Aarch64NormalizedForeignCallFixupState::UnresolvedImportFieldV1 => {
                    SelectedFormNormalizedForeignCallFixupState::UnresolvedImportFieldV1
                }
                Aarch64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1 => {
                    SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
                }
            };
            let callbacks = target_fixup
                .callbacks
                .iter()
                .map(|callback| SelectedFormCallbackMaterialization {
                    destination: match callback.destination.clone() {
                        Aarch64CallbackMaterializationDestination::Register(register) => {
                            CallbackAddressDestination::Register(register)
                        }
                        Aarch64CallbackMaterializationDestination::RecordField {
                            root_register,
                            placements,
                        } => CallbackAddressDestination::RecordField {
                            root_register,
                            placements,
                        },
                    },
                    code_row_offset: callback.materialization_byte_offset,
                    code_byte_count: callback.materialization_byte_count,
                    encoding: SelectedFormCallbackMaterializationEncoding::Aarch64PageAddress {
                        page_patch_row_offset: callback.page_relocation_byte_offset,
                        page_offset_patch_row_offset: callback.page_offset_relocation_byte_offset,
                    },
                })
                .collect();
            selected_unresolved_fixup!(encoded, target_fixup, kind, state, callbacks)
        }
        Architecture::Wasm32 | Architecture::Wasm64 => return Err(Error::ArtifactMismatch),
    };
    validated_encoded_draft(
        instruction,
        machine,
        &effects,
        bytes,
        SelectedFormEncodingState::UnresolvedNormalizedForeignCall {
            fixup: Box::new(fixup),
        },
    )
}

fn callback_destinations(
    record: &SelectedNormalizedForeignCall,
) -> Result<Vec<CallbackAddressDestination>, Error> {
    record
        .call
        .callbacks
        .iter()
        .map(|callback| {
            match (
                &callback.destination,
                callback.application.placement.locations.as_slice(),
            ) {
                (NativePlace::Parameter(_), [ValueLocation::Register { register, .. }]) => {
                    Ok(CallbackAddressDestination::Register(*register))
                }
                (
                    NativePlace::Parameter(_),
                    [
                        ValueLocation::Stack {
                            stack_byte_offset, ..
                        },
                    ],
                ) => Ok(CallbackAddressDestination::OutgoingStack {
                    byte_offset: *stack_byte_offset,
                }),
                (NativePlace::Field { .. }, [ValueLocation::Register { register, .. }]) => {
                    let placements = callback
                        .field_placements
                        .clone()
                        .ok_or(Error::ArtifactMismatch)?;
                    Ok(CallbackAddressDestination::RecordField {
                        root_register: *register,
                        placements,
                    })
                }
                _ => Err(Error::ArtifactMismatch),
            }
        })
        .collect()
}
