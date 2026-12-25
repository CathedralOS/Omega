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
use crate::instruction_selection::selection::structural::vector_ssa::VectorSsaPlan;
use operation_operands::place_facts::PlaceFact;
use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedLocalStorageSlot, StackSlotReason,
    terminator_instruction,
};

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

pub(crate) fn verify_stage01_register_residency(
    function: &SelectedFunction,
    place_facts: &[PlaceFact],
    vector_ssa: &VectorSsaPlan,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    for slot in &function.local_storage_slots {
        if !slot_reason_matches_id(slot) {
            return Err(SelectedInstructionError::custody_because(
                "local storage slot reason disagrees with its LocalStorageSlotId",
            ));
        }
        if let StackSlotReason::NonRegisterAggregate(place) = slot.reason {
            if vector_ssa.spec(place).is_some() {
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
            }
        }
    }

    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            let Some(constraint) = catalog.constraint(instruction.constraint) else {
                return Err(SelectedInstructionError::MissingConstraint(
                    instruction.constraint,
                ));
            };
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
        vregs: Vec<VirtualRegister>,
        instructions: Vec<SelectedInstruction>,
    ) -> SelectedFunction {
        let keys = environment.selected_keys();
        let return_inst = SelectedInstruction {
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
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: return_inst,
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
            id: LocalStorageSlotId::Structural {
                operation: operation,
                place,
            },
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
            environment.constraints(),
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
                environment.constraints(),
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

        let vregs = vec![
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
        let function = minimal_function(&environment, Vec::new(), vregs, vec![bad_copy]);
        let error = verify_stage01_register_residency(
            &function,
            &[],
            &VectorSsaPlan::default(),
            environment.constraints(),
        );
        assert!(
            error.is_err(),
            "float/vector virtual register entering GPR operand must be rejected"
        );
    }
}
