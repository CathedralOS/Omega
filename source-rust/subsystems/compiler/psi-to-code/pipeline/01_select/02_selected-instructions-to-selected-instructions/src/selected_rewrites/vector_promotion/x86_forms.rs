// Choose scalar bit scans and 128-bit pair construction on the final selected CFG.
// A feature probe only authorizes instructions on its proven successor paths.
use super::{
    StructuralRewriteError, ValidatedTargetRegisterEnvironment, constraint_row,
    packed_vector_scalar_type, renumber_function,
};
use crate::selected_rewrites::loop_optimization::LoopFeatureAvailability;
use crate::selected_rewrites::structural_rewrites::instruction_from_row;
use selected_instruction_analyses::feature_availability::analyze_feature_availability;
use selected_instructions::instructions::SseIntegerOp;
use selected_instructions::{
    RegisterOperation, SelectedFunction, SelectedInstructionId, SelectedInstructionKind as Kind,
    SelectedInstructionPlan, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use std::sync::Arc;
use target::{Architecture, X86TargetFeature};

pub(crate) fn select_x86_forms(
    plan: &mut Arc<SelectedInstructionPlan>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<bool, StructuralRewriteError> {
    if environment.target().architecture != Architecture::X86_64 {
        return Ok(false);
    }
    let deployment = plan.contracts.x86_deployment_features().with_implied();
    let policies = LoopFeatureAvailability::target_policies(environment, Some(&plan.contracts));
    let mut changed = Vec::new();
    for index in 0..plan.functions.len() {
        let function = &plan.functions[index];
        if !function.instructions().any(|instruction| {
            matches!(
                instruction.kind,
                Kind::TrailingZerosU64
                    | Kind::TrailingZerosU32
                    | Kind::PackedFromGpr64Pair
                    | Kind::PackedShiftLeftUniformI16x8Reg
                    | Kind::PackedShiftLeftU32x4Reg { .. }
                    | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            )
        }) {
            continue;
        }
        let availability = function
            .instructions()
            .any(|instruction| {
                matches!(
                    instruction.kind,
                    Kind::RegisterAccess {
                        operation: RegisterOperation::CpuFeatureProbe(_)
                    }
                )
            })
            .then(|| analyze_feature_availability(function, policies));
        let mut next_instruction = None;
        for block_index in 0..plan.functions[index].blocks.len() {
            let block = &plan.functions[index].blocks[block_index];
            let features = availability
                .as_ref()
                .map_or(deployment, |facts| facts.x86_features_at_block(block.id));
            let use_tzcnt = features.contains(X86TargetFeature::Bmi1)
                && block.instructions.iter().any(|instruction| {
                    matches!(
                        instruction.kind,
                        Kind::TrailingZerosU64 | Kind::TrailingZerosU32
                    )
                });
            let use_sse2 = !features.contains(X86TargetFeature::Avx)
                && block
                    .instructions
                    .iter()
                    .any(|instruction| instruction.kind == Kind::PackedFromGpr64Pair);
            let use_vex_shift = features.contains(X86TargetFeature::Avx)
                && block.instructions.iter().any(|row| {
                    matches!(
                        row.kind,
                        Kind::PackedShiftLeftUniformI16x8Reg
                            | Kind::PackedShiftLeftU32x4Reg { .. }
                            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
                    )
                });
            if !use_tzcnt && !use_sse2 && !use_vex_shift {
                continue;
            }
            let function = &mut Arc::make_mut(plan).functions[index];
            if changed.last() != Some(&function.machine) {
                changed.push(function.machine);
            }
            if use_vex_shift {
                for row in &mut function.blocks[block_index].instructions {
                    if let Kind::PackedShiftLeftU32x4Reg { count } = row.kind {
                        row.kind = Kind::PackedVexShiftLeftU32x4Reg { count };
                    } else if let Kind::PackedShiftRightArithmeticI32x4Reg { count } = row.kind {
                        row.kind = Kind::PackedVexShiftRightArithmeticI32x4Reg { count };
                    } else if row.kind == Kind::PackedShiftLeftUniformI16x8Reg {
                        // Release the SSE two-address tie before register allocation.
                        let [source, count, destination] = row.operands.as_slice() else {
                            return Err(StructuralRewriteError::custody());
                        };
                        let key = environment
                            .selected_keys()
                            .packed_add_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?;
                        *row = instruction_from_row(
                            row.id,
                            Kind::PackedVexShiftLeftUniformI16x8Reg,
                            &[
                                source.virtual_register,
                                count.virtual_register,
                                destination.virtual_register,
                            ],
                            row.provenance.clone(),
                            constraint_row(environment, key)?,
                        )?;
                    }
                }
            }
            if use_tzcnt {
                for instruction in &mut function.blocks[block_index].instructions {
                    if instruction.kind == Kind::TrailingZerosU64 {
                        instruction.kind = Kind::Bmi1TrailingZerosU64;
                    } else if instruction.kind == Kind::TrailingZerosU32 {
                        instruction.kind = Kind::Bmi1TrailingZerosU32;
                    }
                }
            }
            if use_sse2 {
                let next = next_instruction.get_or_insert_with(|| {
                    function
                        .instructions_and_terminators()
                        .map(|instruction| instruction.id.0)
                        .max()
                        .unwrap_or(0)
                        + 1
                });
                expand_sse2_pairs(function, block_index, next, environment)?;
            }
        }
        if next_instruction.is_some() {
            renumber_function(&mut Arc::make_mut(plan).functions[index]);
        }
    }
    if !changed.is_empty() && !plan.contracts.all_selected_value_ranges().is_empty() {
        changed.sort_unstable();
        Arc::make_mut(plan).contracts =
            Arc::new(plan.contracts.without_selected_value_ranges_for(&changed));
    }
    Ok(!changed.is_empty())
}

// Keep both moves visible to allocation. The tied left input of PUNPCKLQDQ
// dies here, so no fixed scratch register or extra copy is needed.
fn expand_sse2_pairs(
    function: &mut SelectedFunction,
    block_index: usize,
    next_instruction: &mut u32,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    let keys = environment.selected_keys();
    let move_row = constraint_row(
        environment,
        keys.packed_from_gpr64_zero_extend
            .ok_or_else(StructuralRewriteError::custody)?,
    )?;
    let unpack_row = constraint_row(
        environment,
        keys.packed_binary_128_tied_left_reg
            .ok_or_else(StructuralRewriteError::custody)?,
    )?;
    let block = &mut function.blocks[block_index];
    let contracts = Arc::make_mut(&mut function.contracts);
    let original = std::mem::take(&mut block.instructions);
    block.instructions.reserve(original.len() + 2);
    for instruction in original {
        if instruction.kind != Kind::PackedFromGpr64Pair {
            block.instructions.push(instruction);
            continue;
        }
        let [low, high, destination] = instruction.operands.as_slice() else {
            return Err(StructuralRewriteError::custody());
        };
        for settlement in &mut contracts.boundary_settlements {
            if settlement.block == block.id
                && settlement.instruction_index as usize > block.instructions.len()
            {
                settlement.instruction_index += 2;
            }
        }
        let mut move_half = |source| {
            let id = SelectedInstructionId(*next_instruction);
            *next_instruction += 1;
            let register = VirtualRegisterId(contracts.virtual_registers.len() as u32);
            contracts.virtual_registers.push(VirtualRegister {
                id: register,
                scalar_type: packed_vector_scalar_type(),
                class: move_row.operands[1].class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            block.instructions.push(instruction_from_row(
                id,
                Kind::PackedFromGpr64ZeroExtend,
                &[source, register],
                Default::default(),
                move_row,
            )?);
            Ok::<_, StructuralRewriteError>(register)
        };
        let left = move_half(low.virtual_register)?;
        let right = move_half(high.virtual_register)?;
        block.instructions.push(instruction_from_row(
            instruction.id,
            Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::UnpackLowQuadwords,
            },
            &[left, right, destination.virtual_register],
            instruction.provenance,
            unpack_row,
        )?);
    }
    Ok(())
}
