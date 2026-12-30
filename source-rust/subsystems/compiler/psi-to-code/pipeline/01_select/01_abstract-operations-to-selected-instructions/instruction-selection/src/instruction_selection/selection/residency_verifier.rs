// Fail-closed Stage 01 post-condition verifier for stack-slot justification and
// register-bank residency.
//
// Enforces two invariants on every `SelectedFunction` emitted by Stage 01:
// 1. Every `SelectedLocalStorageSlot` carries an explicit `StackSlotReason` that
//    matches its `LocalStorageSlotId`, and no non-escaping `f32`/`f64` or
//    Vector-SSA-admitted register-sized vector place is silently assigned a
//    `NonRegisterAggregate` stack slot.
// 2. Every instruction operand's `VirtualRegister.class` matches its constraint's
//    declared `RegisterClassId` in `catalog` (so no `Float` or `Vector` virtual
//    register can enter a `Gpr` operand slot without an explicit bitcast,
//    extract, movemask, compare, or memory transfer instruction).

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::structural::vector_ssa::{
    VectorResidencyDecision, VectorSsaPlan,
};
use operation_operands::place_facts::PlaceFact;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterInstructionConstraint;
use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedLocalStorageSlot, StackSlotReason, terminator_instruction,
};
use std::borrow::Cow;

fn slot_reason_matches_id(slot: &SelectedLocalStorageSlot) -> bool {
    match (slot.id, slot.reason) {
        (
            LocalStorageSlotId::Structural {
                place: id_place, ..
            },
            StackSlotReason::EscapedAddress(reason_place)
            | StackSlotReason::NonRegisterAggregate(reason_place),
        ) => id_place == reason_place,
        (
            LocalStorageSlotId::Structural {
                operation: id_op, ..
            },
            StackSlotReason::NonInlinedAbiCall(reason_op)
            | StackSlotReason::BoundaryStaging(reason_op),
        ) => id_op == reason_op,
        (
            LocalStorageSlotId::StructuralParameter { place: id_place },
            StackSlotReason::StructuralParameterHome(reason_place)
            | StackSlotReason::EscapedAddress(reason_place),
        ) => id_place == reason_place,
        (
            LocalStorageSlotId::StructuralBlockParameter {
                place: id_place, ..
            },
            StackSlotReason::StructuralBlockParameterHome(reason_place)
            | StackSlotReason::EscapedAddress(reason_place),
        ) => id_place == reason_place,
        (
            LocalStorageSlotId::StructuralCallArgument {
                operation: id_op, ..
            },
            StackSlotReason::NonInlinedAbiCall(reason_op),
        ) => id_op == reason_op,
        (
            LocalStorageSlotId::InvocationResult { edge: id_edge }
            | LocalStorageSlotId::InvocationArgument { edge: id_edge, .. }
            | LocalStorageSlotId::EdgeSnapshot { edge: id_edge, .. },
            StackSlotReason::EdgeTransferScratch(reason_edge),
        ) => id_edge == reason_edge,
        (
            LocalStorageSlotId::Boundary { operation: id_op }
            | LocalStorageSlotId::BoundaryResult { operation: id_op },
            StackSlotReason::BoundaryStaging(reason_op)
            | StackSlotReason::NonInlinedAbiCall(reason_op),
        ) => id_op == reason_op,
        (
            LocalStorageSlotId::WideScalar { .. } | LocalStorageSlotId::WideScratch { .. },
            StackSlotReason::WideIntegerHome,
        ) => true,
        (
            LocalStorageSlotId::Spill {
                register: id_register,
            },
            StackSlotReason::RegisterSpill(reason_register),
        ) => id_register == reason_register,
        (LocalStorageSlotId::Inlined { .. }, _) => false,
        (
            LocalStorageSlotId::InvocationResult { .. }
            | LocalStorageSlotId::InvocationArgument { .. }
            | LocalStorageSlotId::StructuralParameter { .. }
            | LocalStorageSlotId::StructuralBlockParameter { .. }
            | LocalStorageSlotId::Spill { .. }
            | LocalStorageSlotId::Structural { .. }
            | LocalStorageSlotId::StructuralCallArgument { .. }
            | LocalStorageSlotId::EdgeSnapshot { .. }
            | LocalStorageSlotId::Boundary { .. }
            | LocalStorageSlotId::BoundaryResult { .. }
            | LocalStorageSlotId::WideScalar { .. }
            | LocalStorageSlotId::WideScratch { .. },
            _,
        ) => false,
    }
}

fn resolve_instruction_constraint<'env>(
    function: &SelectedFunction,
    instruction: &SelectedInstruction,
    environment: &'env ValidatedTargetRegisterEnvironment,
) -> Result<Cow<'env, RegisterInstructionConstraint>, SelectedInstructionError> {
    if let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = instruction.kind {
        let record = function
            .normalized_foreign_calls
            .get(ordinal as usize)
            .filter(|record| {
                record.instruction == instruction.id && record.call.boundary == boundary
            })
            .ok_or_else(SelectedInstructionError::custody)?;
        let constraint =
            crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::call_constraint(
                &record.call,
                environment,
            )
            .ok_or_else(SelectedInstructionError::custody)?;
        return Ok(Cow::Owned(constraint));
    }
    let Some(base) = environment.constraint(instruction.constraint) else {
        return Err(SelectedInstructionError::MissingConstraint(
            instruction.constraint,
        ));
    };
    let physical = environment.physical();
    let constraint = if matches!(instruction.kind, SelectedInstructionKind::TailCall { .. }) {
        Cow::Owned(
            selected_instructions::calls::tail_call::instantiate_constraint(base, physical)
                .ok_or_else(SelectedInstructionError::custody)?,
        )
    } else if instruction
        .kind
        .call_target()
        .is_some_and(|target| target.indirect_code_offset().is_some())
    {
        Cow::Owned(
            selected_instructions::calls::dynamic::instantiate_constraint(base, physical)
                .ok_or_else(SelectedInstructionError::custody)?,
        )
    } else {
        Cow::Borrowed(base)
    };
    if instruction.kind.call_target().is_some()
        && function
            .calls
            .iter()
            .find(|record| record.instruction == instruction.id)
            .is_some_and(|record| record.call.suspension_crossing.is_some())
    {
        let owner = selected_instructions::calls::private_inputs::execution_owner(physical)
            .ok_or_else(SelectedInstructionError::custody)?;
        return Ok(Cow::Owned(
            selected_instructions::calls::private_inputs::add(&constraint, owner, physical)
                .ok_or_else(SelectedInstructionError::custody)?,
        ));
    }
    Ok(constraint)
}

pub(crate) fn verify_stage01_register_residency(
    function: &SelectedFunction,
    place_facts: &[PlaceFact],
    vector_ssa: &VectorSsaPlan,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    for fact in place_facts {
        if !fact.escapes_address
            && fact.reg_class.is_vector()
            && vector_ssa.decision(fact.place).is_none()
        {
            return Err(SelectedInstructionError::custody_because(
                "non-escaping vector place was left unclassified by VectorSsaPlan",
            ));
        }
    }

    for slot in &function.local_storage_slots {
        if !slot_reason_matches_id(slot) {
            return Err(SelectedInstructionError::custody_because(
                "local storage slot reason disagrees with its LocalStorageSlotId",
            ));
        }
        match slot.reason {
            StackSlotReason::NonRegisterAggregate(place) => {
                if matches!(
                    vector_ssa.decision(place),
                    Some(VectorResidencyDecision::RegisterSsa(_))
                ) {
                    return Err(SelectedInstructionError::custody_because(
                        "non-escaping register-sized vector place was illegally assigned a stack slot",
                    ));
                }
                if let Ok(index) = place_facts.binary_search_by_key(&place, |fact| fact.place) {
                    let fact = place_facts[index];
                    if !fact.escapes_address && fact.reg_class.is_float() {
                        return Err(SelectedInstructionError::custody_because(
                            "non-escaping scalar float place was illegally assigned a stack slot",
                        ));
                    }
                    if !fact.escapes_address
                        && fact.reg_class.is_vector()
                        && !matches!(
                            vector_ssa.decision(place),
                            Some(VectorResidencyDecision::MemoryRequired(_))
                        )
                    {
                        return Err(SelectedInstructionError::custody_because(
                            "non-escaping vector place received stack slot without explicit MemoryRequired reason",
                        ));
                    }
                }
            }
            StackSlotReason::StructuralBlockParameterHome(place) => {
                if matches!(
                    vector_ssa.decision(place),
                    Some(VectorResidencyDecision::RegisterSsa(_))
                ) {
                    return Err(SelectedInstructionError::custody_because(
                        "promoted vector block parameter was illegally assigned a stack home",
                    ));
                }
            }
            StackSlotReason::EscapedAddress(_)
            | StackSlotReason::NonInlinedAbiCall(_)
            | StackSlotReason::StructuralParameterHome(_)
            | StackSlotReason::EdgeTransferScratch(_)
            | StackSlotReason::BoundaryStaging(_)
            | StackSlotReason::WideIntegerHome
            | StackSlotReason::RegisterSpill(_) => {}
        }
    }

    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            let constraint = resolve_instruction_constraint(function, instruction, environment)?;
            for operand in &instruction.operands {
                let Some(vreg) = function
                    .virtual_registers
                    .get(operand.virtual_register.0 as usize)
                else {
                    return Err(SelectedInstructionError::custody_because(
                        "selected instruction operand references missing virtual register",
                    ));
                };
                if vreg.class != operand.class {
                    return Err(SelectedInstructionError::custody_because(
                        "virtual register bank disagrees with instruction operand class",
                    ));
                }
                if let Some(expected) = constraint
                    .operands
                    .iter()
                    .find(|expected| expected.operand == operand.operand)
                    && expected.class != operand.class
                {
                    return Err(SelectedInstructionError::custody_because(
                        "instruction operand class disagrees with constraint operand class",
                    ));
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, IeeeFloatFormat, IntegerSign, IntegerType, MachineId, OperationId, PlaceId,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    fn minimal_function(
        environment: &register_environment::ValidatedTargetRegisterEnvironment,
        slots: Vec<SelectedLocalStorageSlot>,
        virtual_registers: Vec<VirtualRegister>,
        instructions: Vec<SelectedInstruction>,
    ) -> SelectedFunction {
        let keys = environment.selected_keys();
        let return_instruction = SelectedInstruction {
            id: SelectedInstructionId(instructions.len() as u32),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: keys.return_unit,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: slots,
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    }

    #[test]
    fn rejects_stack_slot_for_non_escaping_float_place() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let place = PlaceId::new(7).unwrap();
        let operation = OperationId::new(1).unwrap();
        let slot = SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Structural { operation, place },
            byte_size: 8,
            alignment: 8,
            reason: StackSlotReason::NonRegisterAggregate(place),
        };
        let function = minimal_function(&environment, vec![slot], Vec::new(), Vec::new());
        let facts = vec![PlaceFact {
            place,
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            byte_size: 8,
            alignment: 8,
            reg_class: operation_operands::place_facts::PlaceRegisterClass::Scalar(
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            ),
            escapes_address: false,
        }];
        let error = verify_stage01_register_residency(
            &function,
            &facts,
            &VectorSsaPlan::default(),
            &environment,
        );
        assert!(
            error.is_err(),
            "non-escaping float stack slot must be rejected"
        );

        let mut escaped_fn = function;
        Arc::make_mut(&mut escaped_fn.contracts).local_storage_slots[0].reason =
            StackSlotReason::EscapedAddress(place);
        let escaped_facts = vec![PlaceFact {
            place,
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            byte_size: 8,
            alignment: 8,
            reg_class: operation_operands::place_facts::PlaceRegisterClass::Scalar(
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            ),
            escapes_address: true,
        }];
        assert!(
            verify_stage01_register_residency(
                &escaped_fn,
                &escaped_facts,
                &VectorSsaPlan::default(),
                &environment,
            )
            .is_ok()
        );
    }

    #[test]
    fn rejects_float_or_vector_vreg_entering_gpr_operand_without_bitcast() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let gpr_class = copy_row.operands[0].class;
        let vec_class = environment
            .constraint(keys.packed_copy_128_reg.unwrap())
            .unwrap()
            .operands[0]
            .class;
        assert_ne!(gpr_class, vec_class);

        let virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                class: vec_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let bad_copy = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: (vec![
                SelectedOperand {
                    operand: copy_row.operands[0].operand,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: copy_row.operands[1].operand,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Def,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let function =
            minimal_function(&environment, Vec::new(), virtual_registers, vec![bad_copy]);
        let error = verify_stage01_register_residency(
            &function,
            &[],
            &VectorSsaPlan::default(),
            &environment,
        );
        assert!(
            error.is_err(),
            "float/vector virtual register entering GPR operand must be rejected"
        );
    }

    #[test]
    fn accepts_indirect_call_returning_vector128_after_dynamic_constraint_instantiation() {
        let environment =
            baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let keys = environment.selected_keys();
        let copy_i64 = environment.constraint(keys.copy_i64).unwrap();
        let gpr_class = copy_i64.operands[0].class;
        let vec_class = environment
            .constraint(keys.packed_copy_128_reg.unwrap())
            .unwrap()
            .operands[0]
            .class;
        let call_key = keys
            .call_aggregate
            .iter()
            .copied()
            .find(|&key| {
                environment.constraint(key).is_some_and(|row| {
                    row.operands.len() == 2
                        && row.operands[0].access == RegisterOperandAccess::Use
                        && row.operands[0].class == gpr_class
                        && row.operands[1].access == RegisterOperandAccess::Def
                        && row.operands[1].class == vec_class
                })
            })
            .expect("call_aggregate key with 1 GPR arg and 1 Vector128 result");
        let instantiated = selected_instructions::calls::dynamic::instantiate_constraint(
            environment.constraint(call_key).unwrap(),
            environment.physical(),
        )
        .expect("dynamic call constraint");
        assert_eq!(instantiated.operands.len(), 3);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let virtual_registers: Vec<VirtualRegister> = instantiated
            .operands
            .iter()
            .enumerate()
            .map(|(index, op)| VirtualRegister {
                id: VirtualRegisterId(index as u32),
                scalar_type: u64_ty,
                class: op.class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: index as u16,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        let operands: Vec<SelectedOperand> = instantiated
            .operands
            .iter()
            .enumerate()
            .map(|(index, op)| SelectedOperand {
                operand: op.operand,
                virtual_register: VirtualRegisterId(index as u32),
                access: op.access,
                class: op.class,
                fixed_view: op.fixed_view,
                tied_to: op.tied_to,
                early_clobber: op.early_clobber,
            })
            .collect();
        let indirect_call = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CallAggregate {
                target: selected_instructions::SelectedCallTarget::Callable {
                    contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                },
            },
            constraint: call_key,
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let function = minimal_function(
            &environment,
            Vec::new(),
            virtual_registers,
            vec![indirect_call],
        );
        assert!(
            verify_stage01_register_residency(
                &function,
                &[],
                &VectorSsaPlan::default(),
                &environment,
            )
            .is_ok()
        );
    }

    #[test]
    fn rejects_unclassified_and_register_ssa_vector_stack_slots_and_accepts_memory_required() {
        use crate::instruction_selection::selection::structural::vector_ssa::{
            VectorMemoryReason, VectorResidencyDecision, VectorSsaSpec,
        };
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let vector_place = PlaceId::new(19).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let operation = OperationId::new(5).unwrap();
        let vector_fact = PlaceFact {
            place: vector_place,
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            byte_size: 16,
            alignment: 16,
            reg_class: operation_operands::place_facts::PlaceRegisterClass::Vector128,
            escapes_address: false,
        };

        // Negative: unclassified non-escaping Vector128 place is rejected even with no slots.
        let empty_slots_fn = minimal_function(&environment, Vec::new(), Vec::new(), Vec::new());
        assert!(
            verify_stage01_register_residency(
                &empty_slots_fn,
                &[vector_fact],
                &VectorSsaPlan::default(),
                &environment,
            )
            .is_err()
        );

        let aggregate_slot = SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Structural {
                operation,
                place: vector_place,
            },
            byte_size: 16,
            alignment: 16,
            reason: StackSlotReason::NonRegisterAggregate(vector_place),
        };
        let aggregate_fn =
            minimal_function(&environment, vec![aggregate_slot], Vec::new(), Vec::new());
        assert!(
            verify_stage01_register_residency(
                &aggregate_fn,
                &[vector_fact],
                &VectorSsaPlan::default(),
                &environment,
            )
            .is_err()
        );

        // Negative: RegisterSsa vector place cannot receive NonRegisterAggregate or block-param home.
        let register_plan = VectorSsaPlan::default().with_decisions(vec![(
            vector_place,
            VectorResidencyDecision::RegisterSsa(VectorSsaSpec {
                total_bytes: 16,
                chunk_bytes: 16,
            }),
        )]);
        assert!(
            verify_stage01_register_residency(
                &aggregate_fn,
                &[vector_fact],
                &register_plan,
                &environment,
            )
            .is_err()
        );
        let block_param_slot = SelectedLocalStorageSlot {
            id: LocalStorageSlotId::StructuralBlockParameter {
                block: block_id,
                place: vector_place,
            },
            byte_size: 16,
            alignment: 16,
            reason: StackSlotReason::StructuralBlockParameterHome(vector_place),
        };
        let block_param_fn =
            minimal_function(&environment, vec![block_param_slot], Vec::new(), Vec::new());
        assert!(
            verify_stage01_register_residency(
                &block_param_fn,
                &[vector_fact],
                &register_plan,
                &environment,
            )
            .is_err()
        );

        // Positive: explicit MemoryRequired decision allows NonRegisterAggregate slot.
        let memory_plan = VectorSsaPlan::default().with_decisions(vec![(
            vector_place,
            VectorResidencyDecision::MemoryRequired(
                VectorMemoryReason::UnsupportedConsumerInstruction,
            ),
        )]);
        assert!(
            verify_stage01_register_residency(
                &aggregate_fn,
                &[vector_fact],
                &memory_plan,
                &environment,
            )
            .is_ok()
        );
    }
}
