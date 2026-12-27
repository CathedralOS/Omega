// We encode internal scalar calls (direct fixup templates and dynamic indirect
// calls) and normalized foreign calls (table dispatch, syscalls, and import/fixed-activation
// templates with callback materializations).

use super::*;

macro_rules! intern_unresolved_fixup {
    ($store:expr, $instruction:expr, $machine:expr, $encoded:expr, $fixup:expr, $kind:expr, $state:expr, $callbacks:expr) => {{
        let fixup = SelectedFormNormalizedForeignCallFixup {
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
        };
        intern_validated_call_row(
            $store,
            $instruction,
            $machine,
            $encoded.effects(),
            $encoded.bytes(),
            SelectedFormEncodingState::UnresolvedNormalizedForeignCall {
                fixup: std::sync::Arc::new(fixup),
            },
        )
    }};
}

pub(super) fn encode_scalar_call(
    target: NativeTarget,
    constraint: register_model::RegisterConstraintKey,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    store: &mut SelectedFormEncodedRowStore,
) -> Result<EncodedRowOutcome, Error> {
    let views = operand_views(machine);
    let views = views.as_slice();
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
                views,
                &machine.alternative.encoded,
            )
            .map_err(Error::Aarch64ScalarCall)?,
            Architecture::X86_64 => isa_x86_64::encode_x86_64_selected_dynamic_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                views,
                &machine.alternative.encoded,
            )
            .map_err(Error::X86_64ScalarCall)?,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::ArtifactMismatch);
            }
        };
        return intern_validated_call_row(
            store,
            instruction,
            machine,
            &effects,
            &bytes,
            SelectedFormEncodingState::Encoded,
        );
    }
    match target.architecture {
        Architecture::X86_64 => {
            let encoded = encode_x86_64_selected_scalar_call_template(
                target,
                constraint,
                physical,
                kind,
                machine.alternative.key,
                views,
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
            let fixup = SelectedFormInternalMachineFixup {
                kind,
                state,
                callee: target_fixup.callee,
                opcode_row_offset: target_fixup.opcode_byte_offset,
                patch_row_offset: target_fixup.patch_byte_offset,
                reference_row_offset: target_fixup.reference_byte_offset,
                patch_byte_width: target_fixup.patch_byte_width,
                addend: 0,
            };
            intern_validated_call_row(
                store,
                instruction,
                machine,
                encoded.effects(),
                encoded.bytes(),
                SelectedFormEncodingState::UnresolvedInternalMachineCall {
                    fixup: std::sync::Arc::new(fixup),
                },
            )
        }
        Architecture::Aarch64 => {
            let encoded = encode_aarch64_selected_scalar_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                views,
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
            let fixup = SelectedFormInternalMachineFixup {
                kind,
                state,
                callee: target_fixup.callee,
                opcode_row_offset: target_fixup.opcode_byte_offset,
                patch_row_offset: target_fixup.patch_byte_offset,
                reference_row_offset: target_fixup.reference_byte_offset,
                patch_byte_width: target_fixup.patch_byte_width,
                addend: 0,
            };
            intern_validated_call_row(
                store,
                instruction,
                machine,
                encoded.effects(),
                encoded.bytes(),
                SelectedFormEncodingState::UnresolvedInternalMachineCall {
                    fixup: std::sync::Arc::new(fixup),
                },
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

pub(super) fn encode_normalized_foreign_call(
    target: NativeTarget,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    foreign_calls: &[SelectedNormalizedForeignCall],
    store: &mut SelectedFormEncodedRowStore,
) -> Result<EncodedRowOutcome, Error> {
    let record = normalized_foreign_call_record(target, instruction, kind, foreign_calls)?;
    let views = operand_views(machine);
    let views = views.as_slice();
    let accesses = InlineAccesses::from_machine(machine);
    let accesses = accesses.as_slice();
    let mismatch_err = Error::ImplicitFootprintMismatch(instruction);
    if record.call.binding.table_dispatch().is_some() {
        return match target.architecture {
            Architecture::X86_64 => {
                let encoded = isa_x86_64::encode_x86_64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    views,
                    accesses,
                )
                .map_err(Error::X86_64)?;
                intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
            }
            Architecture::Aarch64 => {
                let encoded = isa_aarch64::encode_aarch64_selected_table_call_form(
                    record,
                    machine.alternative.key,
                    views,
                    accesses,
                )
                .map_err(Error::Aarch64)?;
                intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
        };
    }
    if let Some(binding) = record.call.binding.system_call() {
        if !record.call.callbacks.is_empty() {
            return Err(Error::ArtifactMismatch);
        }
        return match target.architecture {
            Architecture::X86_64 => {
                let encoded = isa_x86_64::encode_x86_64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    accesses,
                    binding.number,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
            }
            Architecture::Aarch64 => {
                let encoded = isa_aarch64::encode_aarch64_selected_system_call_form(
                    target,
                    physical,
                    kind,
                    machine.alternative.key,
                    views,
                    accesses,
                    binding.number,
                )
                .map_err(|_| Error::ArtifactMismatch)?;
                intern_encoded_form!(store, instruction, machine, encoded, mismatch_err)
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
        };
    }
    match target.architecture {
        Architecture::X86_64 => {
            let destinations = x86_64_callback_destinations(record)?;
            let encoded = encode_x86_64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                views,
                accesses,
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
            intern_unresolved_fixup!(
                store,
                instruction,
                machine,
                encoded,
                target_fixup,
                kind,
                state,
                callbacks
            )
        }
        Architecture::Aarch64 => {
            let destinations = aarch64_callback_destinations(record)?;
            let encoded = encode_aarch64_selected_normalized_foreign_call_template(
                target,
                physical,
                kind,
                machine.alternative.key,
                views,
                accesses,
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
            intern_unresolved_fixup!(
                store,
                instruction,
                machine,
                encoded,
                target_fixup,
                kind,
                state,
                callbacks
            )
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => Err(Error::ArtifactMismatch),
    }
}

fn x86_64_callback_destinations(
    record: &SelectedNormalizedForeignCall,
) -> Result<Vec<X86_64CallbackMaterializationDestination>, Error> {
    if record.call.callbacks.is_empty() {
        return Ok(Vec::new());
    }
    let mut destinations = Vec::with_capacity(record.call.callbacks.len());
    for callback in record.call.callbacks.iter() {
        match (
            &callback.destination,
            callback.application.placement.locations.as_slice(),
        ) {
            (NativePlace::Parameter(_), [ValueLocation::Register { register, .. }]) => {
                destinations.push(X86_64CallbackMaterializationDestination::Register(
                    *register,
                ));
            }
            (
                NativePlace::Parameter(_),
                [
                    ValueLocation::Stack {
                        stack_byte_offset, ..
                    },
                ],
            ) => {
                destinations.push(X86_64CallbackMaterializationDestination::OutgoingStack {
                    byte_offset: *stack_byte_offset,
                });
            }
            (NativePlace::Field { .. }, [ValueLocation::Register { register, .. }]) => {
                let placements = callback
                    .field_placements
                    .clone()
                    .ok_or(Error::ArtifactMismatch)?;
                destinations.push(X86_64CallbackMaterializationDestination::RecordField {
                    root_register: *register,
                    placements,
                });
            }
            _ => return Err(Error::ArtifactMismatch),
        }
    }
    Ok(destinations)
}

fn aarch64_callback_destinations(
    record: &SelectedNormalizedForeignCall,
) -> Result<Vec<Aarch64CallbackMaterializationDestination>, Error> {
    if record.call.callbacks.is_empty() {
        return Ok(Vec::new());
    }
    let mut destinations = Vec::with_capacity(record.call.callbacks.len());
    for callback in record.call.callbacks.iter() {
        match (
            &callback.destination,
            callback.application.placement.locations.as_slice(),
        ) {
            (NativePlace::Parameter(_), [ValueLocation::Register { register, .. }]) => {
                destinations.push(Aarch64CallbackMaterializationDestination::Register(
                    *register,
                ));
            }
            (NativePlace::Field { .. }, [ValueLocation::Register { register, .. }]) => {
                let placements = callback
                    .field_placements
                    .clone()
                    .ok_or(Error::ArtifactMismatch)?;
                destinations.push(Aarch64CallbackMaterializationDestination::RecordField {
                    root_register: *register,
                    placements,
                });
            }
            _ => return Err(Error::ArtifactMismatch),
        }
    }
    Ok(destinations)
}
