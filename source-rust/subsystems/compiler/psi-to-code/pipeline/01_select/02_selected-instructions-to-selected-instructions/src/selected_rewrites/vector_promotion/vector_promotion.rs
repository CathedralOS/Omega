use super::MachineContexts;
use selected_instruction_analyses::FunctionMachineContext;
#[path = "vectors/slp.rs"]
mod slp;
// We lift memory-based `Packed*` selected instructions into register-resident
// vector operations (`VECTOR128`, plus wide 256/512-bit lanes via
// `vec256_promotion`) and run the companion scalar/control-flow rewrites that
// clean up the lowered IR. Per function, we run pre-cleanup immediate/branch
// folding and non-escaping slot analysis, walk blocks in RPO tracking local
// slot bytes symbolically across unique-predecessor jump chains and promoted
// `BlockParameter`s (capped by `VectorParameterBudget` to avoid exhausting the
// vector register bank), promote scalar floats and wide vectors, hoist loop
// invariants, unroll tiny constant-bound loops, if-convert scalar diamonds
// (`SelectI64` / `ccmp`), fold addressing modes and strength-reduce scalar
// arithmetic, pair AArch64 loads/stores, and finish with interprocedural
// `VZeroUpper` insertion at x86-64 foreign ABI boundaries.
//
// This pass is optional and runs only when the build selects
// `SelectedPackedVectorPromotion` (or `SelectedScalarCleanup` for the lighter
// `normalize_baseline_addressing` path): every target already encodes the
// canonical memory-based `Packed*` forms that selection emits. Checked-assembly
// functions are never rewritten, and functions containing `NormalizedForeignCall`
// with no packed operations bypass slot/vector promotion to run only
// independent scalar aegraph optimization. Every rewrite preserves non-empty
// work, obligation, memory-access, and edge provenance.
//
// Integration suites covering each rewrite family live under `tests/mod.rs`;
// focused CFG, chunk-liveness, `VZeroUpper`, and movemask-fusion unit tests
// live at the bottom of this file.

#[path = "verify_simd_lowering.rs"]
pub mod simd_lowering_verifier;

use crate::selected_rewrites::structural_rewrites::StructuralRewriteError;
use operation_evidence::provenance::ValueDefinitionSite;
use operation_operands::values::ValueBinding;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
};
use selected_instructions::compaction::{
    EdgeRegister, block_instructions, prune_dead_metadata, renumber_function, successor_registers,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedBlocks, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccessRole, SelectedOperand, SelectedSuccessorRole, SelectedTerminator,
    SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};
#[cfg(test)]
use std::collections::{HashMap, HashSet};

const MAX_TRACKED_SLOT_BYTES: usize = 512;
const MAX_EXTERNAL_COALESCE_WINDOW: usize = 24;

/// The scalar type of every `VECTOR128` register this pass creates. A promoted
/// register holds 16 raw bytes of lanes, so it carries an unsigned 128-bit type:
/// Stage 07 reads the width from this type when it spills the register, and a
/// 128-bit width selects a 16-byte packed store and reload. An 8-byte type here
/// would let a spill keep only the low half of the vector.
fn packed_vector_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 integer type"))
}

/// Whether the target supplies the 128-bit packed register forms promotion
/// emits (supplied by both x86-64 and AArch64).
pub(crate) fn supports_target(environment: &ValidatedTargetRegisterEnvironment) -> bool {
    PackedRegKeys::from_keys(&environment.selected_keys(), environment).is_some()
}

pub(crate) fn function_has_packed_op(function: &SelectedFunction) -> bool {
    function.blocks.iter().any(|b| {
        b.instructions.iter().any(|inst| {
            packed_op_spec(&inst.kind).is_some()
                || matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedLoad512 { .. }
                        | SelectedInstructionKind::PackedStore512 { .. }
                )
                || vec256_promotion::is_vec256_instruction(&inst.kind)
                || matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedLoad128 { .. }
                        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                        | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedToGpr64
                        | SelectedInstructionKind::PackedHighToGpr64
                        | SelectedInstructionKind::PackedMovemaskU8x16Reg
                        | SelectedInstructionKind::PackedMovemaskU8x32Reg
                        | SelectedInstructionKind::PackedMovemaskU32x4Reg
                        | SelectedInstructionKind::PackedMovemaskU64x2Reg
                        | SelectedInstructionKind::PackedReduceIntReg { .. }
                        | SelectedInstructionKind::PackedReduceFloatReg { .. }
                        | SelectedInstructionKind::PackedFromGpr64Pair
                )
        })
    })
}

pub(crate) fn promote_packed_functions(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    let keys = environment.selected_keys();
    let Some(packed_keys) = PackedRegKeys::from_keys(&keys, environment) else {
        return Ok(());
    };
    let copy_row = constraint_row(environment, keys.copy_i64)?;
    if copy_row.operands.len() != 2 {
        return Err(StructuralRewriteError::MissingConstraint(keys.copy_i64));
    }
    let vec128_class = constraint_row(environment, packed_keys.add_reg)?.operands[2].class;
    let gpr64_class = copy_row.operands[0].class;

    if functions.len() > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        functions.par_iter_mut().try_for_each(|function| {
            if function_has_packed_op(function) {
                promote_function(
                    function,
                    environment,
                    &keys,
                    &packed_keys,
                    vec128_class,
                    gpr64_class,
                    PromotionMode::Baseline(contracts),
                )?;
            }
            Ok(())
        })
    } else {
        for function in functions.iter_mut() {
            if function_has_packed_op(function) {
                promote_function(
                    function,
                    environment,
                    &keys,
                    &packed_keys,
                    vec128_class,
                    gpr64_class,
                    PromotionMode::Baseline(contracts),
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub(crate) fn promote_and_simplify(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    promote_and_simplify_with_contracts(functions, environment, None)
}

fn is_checked_assembly_function(
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    machine: semantic_vocabulary::MachineId,
) -> bool {
    contracts
        .and_then(|contracts| contracts.function_abi(machine))
        .is_some_and(|abi| abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some())
}

// The calling convention and deployment are invariant under body rewrites.
// Block proofs are not. Only retain the two program-level decisions below.
#[derive(Default)]
struct PromotionFacts {
    external_win64: bool,
    late_x86_rewrites: bool,
}

fn has_feature_probe(function: &SelectedFunction) -> bool {
    function.instructions().any(|instruction| {
        matches!(
            instruction.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
            }
        )
    })
}

pub(crate) fn promote_and_simplify_with_contracts(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> Result<(), StructuralRewriteError> {
    let keys = environment.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, environment).ok_or(
        StructuralRewriteError::UnsupportedTarget {
            optimization: optimization_core::Optimization::SelectedPackedVectorPromotion,
        },
    )?;
    let copy_row = constraint_row(environment, keys.copy_i64)?;
    if copy_row.operands.len() != 2 {
        return Err(StructuralRewriteError::MissingConstraint(keys.copy_i64));
    }
    let vec128_class = constraint_row(environment, packed_keys.add_reg)?.operands[2].class;
    let gpr64_class = copy_row.operands[0].class;
    encoded_scalar_specialization::specialize_encoded_scalar_codecs(
        functions,
        contracts,
        environment,
        &keys,
        gpr64_class,
    );
    use selected_instruction_analyses::auto_vectorize::LoopIsa;
    use target::X86TargetFeature;
    use worker_budget::prelude::*;
    let parallel = functions.len() > 1 && worker_budget::current_workers() > 1;
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[
            X86TargetFeature::Avx512vl,
            X86TargetFeature::Avx512f,
            X86TargetFeature::Avx512bw,
            X86TargetFeature::Avx512dq,
            X86TargetFeature::Avx2,
            X86TargetFeature::Avx,
        ],
    );
    let contexts = || contracts.map(|program| MachineContexts::new(program, environment));
    let run = |machines: &mut Option<MachineContexts<'_>>,
               (index, function): (usize, &mut SelectedFunction)| {
        let mut facts = PromotionFacts::default();
        let mut isa = LoopIsa::Unavailable;
        let admitted = if let (Some(program), Some(machines)) = (contracts, machines) {
            let Some(machine) = machines.for_function(function, entries[index]) else {
                facts.late_x86_rewrites = has_feature_probe(function);
                return Ok(facts);
            };
            facts.external_win64 = machine.is_external_win64();
            if is_checked_assembly_function(contracts, function.machine) {
                facts.late_x86_rewrites = has_feature_probe(function);
                return Ok(facts);
            }
            let deployment = machine.deployment_x86_features();
            facts.late_x86_rewrites = deployment.contains(X86TargetFeature::Avx512f)
                || deployment.contains(X86TargetFeature::Avx2)
                || deployment.contains(X86TargetFeature::Bmi2);
            if program.allows_auto_vectorization() {
                isa = LoopIsa::for_target(program.profile(), machine.deployment_x86_features());
                if slp::has_candidates(function) {
                    slp::pack(function, environment, &keys, machine, program.profile());
                    machine.refresh(function);
                }
            }
            Some((program, machine))
        } else {
            None
        };
        let ranges = contracts.and_then(|contracts| {
            crate::aegraph::EntryRanges::for_machine(contracts, function.machine)
        });
        promote_function(
            function,
            environment,
            &keys,
            &packed_keys,
            vec128_class,
            gpr64_class,
            PromotionMode::Explicit(ranges, admitted),
        )?;
        // Inlining and packed promotion can expose a sign extension that
        // selection saw as a conversion helper. The original scalar path
        // remains responsible for the last partial vector.
        if isa != LoopIsa::Unavailable {
            use selected_instruction_analyses::auto_vectorize::{
                LoopPass, VectorizationError, vectorize_scalar_loops,
            };
            let inputs = std::sync::Arc::clone(&function.contracts);
            vectorize_scalar_loops(
                function,
                inputs.structural.as_ref(),
                LoopPass::PromotedConversions { isa },
                environment.target(),
                &keys,
                environment.constraints(),
            )
            .map_err(|error| match error {
                VectorizationError::MissingConstraint(key) => {
                    StructuralRewriteError::MissingConstraint(key)
                }
                VectorizationError::MalformedLoop => StructuralRewriteError::custody(),
            })?;
        }
        // A probe can establish caller or local facts even in a function
        // that contains no candidate instruction of its own.
        facts.late_x86_rewrites |= contracts.is_some() && has_feature_probe(function);
        Ok(facts)
    };
    let facts = if parallel {
        functions
            .par_iter_mut()
            .enumerate()
            .map_init(contexts, run)
            .collect::<Result<Vec<_>, StructuralRewriteError>>()?
    } else {
        let mut machines = contexts();
        functions
            .iter_mut()
            .enumerate()
            .map(|item| run(&mut machines, item))
            .collect::<Result<Vec<_>, StructuralRewriteError>>()?
    };
    if let Some(contracts) = contracts
        && environment.target().architecture == target::Architecture::X86_64
        && facts.iter().any(|function| function.late_x86_rewrites)
    {
        let late_entries = FunctionMachineContext::entry_features(
            functions,
            Some(contracts),
            &[
                X86TargetFeature::Avx512f,
                X86TargetFeature::Avx512bw,
                X86TargetFeature::Avx2,
                X86TargetFeature::Bmi2,
            ],
        );
        zmm::promote_with_entries(functions, &late_entries, contracts, environment, &keys)?;
        promote_avx_byte_loops_with_entries(
            functions,
            &late_entries,
            Some(contracts),
            environment,
            &keys,
        );
        promote_bmi2_shifts_with_entries(
            functions,
            &late_entries,
            Some(contracts),
            environment,
            &keys,
        );
    }
    insert_module_late_vzeroupper(functions, &facts, contracts, environment, &keys);
    Ok(())
}

/// Visit only blocks where every incoming path establishes the feature.
/// Compute call-site proofs before mutating the selected functions.
fn for_each_proven_x86_block(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    feature: target::X86TargetFeature,
    promote: impl Fn(&mut selected_instructions::SelectedBlock) + Sync,
) {
    let Some(contracts) = contracts else { return };
    if environment.target().architecture != target::Architecture::X86_64 {
        return;
    }
    debug_assert_eq!(functions.len(), entries.len());
    let run = |machines: &mut MachineContexts<'_>,
               (function, &entry): (&mut SelectedFunction, &target::X86FeatureSet)| {
        if is_checked_assembly_function(Some(contracts), function.machine) {
            return;
        }
        let Some(machine) = machines.for_feature(function, entry, feature) else {
            return;
        };
        for index in 0..function.blocks.len() {
            if machine
                .x86_features_at_block(function.blocks[index].id)
                .contains(feature)
            {
                promote(&mut function.blocks[index]);
            }
        }
    };
    if functions.len() > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        functions
            .par_iter_mut()
            .zip(entries.par_iter())
            .map_init(|| MachineContexts::new(contracts, environment), run)
            .for_each(|()| {});
    } else {
        let mut machines = MachineContexts::new(contracts, environment);
        for item in functions.iter_mut().zip(entries.iter()) {
            run(&mut machines, item);
        }
    }
}

/// Upgrade surviving variable 64-bit shifts to 3-operand zero-clobber BMI2
/// `shlx`/`shrx`/`sarx` where BMI2 is proved.
/// Runs after all scalar immediate/strength-reduction passes so constant-count
/// shifts still fold to immediate shifts first.
#[cfg(test)]
fn promote_bmi2_shifts(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[target::X86TargetFeature::Bmi2],
    );
    promote_bmi2_shifts_with_entries(functions, &entries, contracts, environment, keys);
}

fn promote_bmi2_shifts_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    // The x86 add constraint describes the untied GPR use/use/def shape
    // shared with LEA. Flag effects belong to the selected operation.
    let Some(shift_row) = environment.constraint(keys.add_i64) else {
        return;
    };
    use selected_instructions::instructions::Bmi2ShiftDirection as Dir;
    for_each_proven_x86_block(
        functions,
        entries,
        contracts,
        environment,
        target::X86TargetFeature::Bmi2,
        |block| {
            for inst in &mut block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over variable shift kinds in 600+ variant SelectedInstructionKind"
                )]
                let replacement = match inst.kind {
                    SelectedInstructionKind::WrappingShiftLeftI64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::Left,
                        })
                    }
                    SelectedInstructionKind::WrappingShiftRightU64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::RightLogical,
                        })
                    }
                    SelectedInstructionKind::WrappingShiftRightI64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::RightArithmetic,
                        })
                    }
                    SelectedInstructionKind::ExactShiftLeftI64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::Left,
                        obligation,
                        accepted_fact,
                    }),
                    SelectedInstructionKind::ExactShiftRightU64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::RightLogical,
                        obligation,
                        accepted_fact,
                    }),
                    SelectedInstructionKind::ExactShiftRightI64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::RightArithmetic,
                        obligation,
                        accepted_fact,
                    }),
                    _ => None,
                };
                if let Some(new_kind) = replacement {
                    inst.kind = new_kind;
                    inst.constraint = shift_row.key;
                    for op in &mut inst.operands {
                        op.fixed_view = None;
                        op.early_clobber = false;
                        op.tied_to = None;
                    }
                    inst.implicit_uses.clone_from(&shift_row.implicit_uses);
                    inst.implicit_defs.clone_from(&shift_row.implicit_defs);
                    inst.clobbers.clone_from(&shift_row.clobbers);
                }
            }
        },
    );
}

/// Upgrade surviving scalar byte-copy and zero-fill loops where AVX2 is proved.
/// The x86 register catalog also lists YMM forms for SSE-only deployments.
/// Runs only inside `promote_and_simplify`
/// (which is gated on `allows_opportunistic_vector_registers()` and
/// `SelectedPackedVectorPromotion`), keeping `UefiX64`, interrupt handlers,
/// and no-vector builds free of VEX instructions and YMM clobbers.
#[cfg(test)]
fn promote_avx_byte_loops(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[target::X86TargetFeature::Avx2],
    );
    promote_avx_byte_loops_with_entries(functions, &entries, contracts, environment, keys);
}

fn promote_avx_byte_loops_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let (Some(vector_copy_key), Some(vector_zero_key)) =
        (keys.vector_copy_bytes, keys.vector_zero_bytes)
    else {
        return;
    };
    let (Some(vector_copy_row), Some(vector_zero_row)) = (
        environment.constraint(vector_copy_key),
        environment.constraint(vector_zero_key),
    ) else {
        return;
    };
    for_each_proven_x86_block(
        functions,
        entries,
        contracts,
        environment,
        target::X86TargetFeature::Avx2,
        |block| {
            for inst in &mut block.instructions {
                if inst.kind == SelectedInstructionKind::CopyBytes {
                    inst.kind = SelectedInstructionKind::VectorCopyBytes;
                    inst.constraint = vector_copy_key;
                    inst.implicit_uses = vector_copy_row.implicit_uses.clone();
                    inst.implicit_defs = vector_copy_row.implicit_defs.clone();
                    inst.clobbers = vector_copy_row.clobbers.clone();
                } else if inst.kind == SelectedInstructionKind::ZeroBytes {
                    inst.kind = SelectedInstructionKind::VectorZeroBytes;
                    inst.constraint = vector_zero_key;
                    inst.implicit_uses = vector_zero_row.implicit_uses.clone();
                    inst.implicit_defs = vector_zero_row.implicit_defs.clone();
                    inst.clobbers = vector_zero_row.clobbers.clone();
                }
            }
        },
    );
}

#[derive(Clone, Copy)]
struct PackedRegKeys {
    load_128: RegisterConstraintKey,
    store_128: RegisterConstraintKey,
    load_64: RegisterConstraintKey,
    store_64: RegisterConstraintKey,
    load_32: RegisterConstraintKey,
    store_32: RegisterConstraintKey,
    materialize_zero: RegisterConstraintKey,
    from_gpr64_zero_extend: RegisterConstraintKey,
    broadcast_gpr: Option<RegisterConstraintKey>,
    from_gpr64_pair: RegisterConstraintKey,
    add_reg: RegisterConstraintKey,
    sub_reg: RegisterConstraintKey,
    shift_right_reg: RegisterConstraintKey,
    shuffle_reg: RegisterConstraintKey,
    widen_u8x8_reg: RegisterConstraintKey,
    narrow_u8x8_reg: RegisterConstraintKey,
    add_u8x16_reg: RegisterConstraintKey,
    min_i16x8_reg: RegisterConstraintKey,
    cmpgt_i16x8_reg: RegisterConstraintKey,
    bit_and_i16x8_reg: RegisterConstraintKey,
    bit_andnot_i16x8_reg: RegisterConstraintKey,
    abs_i16x8_reg: RegisterConstraintKey,
    add_u32x4_reg: Option<RegisterConstraintKey>,
    udot_u8x16_to_u32x4_reg: Option<RegisterConstraintKey>,
    bit_xor_u64x2_reg: Option<RegisterConstraintKey>,
    clmul_step_u64x2_reg: Option<RegisterConstraintKey>,
    clmul_xor_u64x2_reg: Option<RegisterConstraintKey>,
    add_f32x4_reg: Option<RegisterConstraintKey>,
    sub_f32x4_reg: Option<RegisterConstraintKey>,
    mul_f32x4_reg: Option<RegisterConstraintKey>,
    fma_f32x4_reg: Option<RegisterConstraintKey>,
    mul_add_i16x8_reg: Option<RegisterConstraintKey>,
    bit_select_f32x4_reg: Option<RegisterConstraintKey>,
    abs_diff_i16x8_reg: Option<RegisterConstraintKey>,
    bit_select_i16x8_reg: Option<RegisterConstraintKey>,
    mul_i16x8_reg: Option<RegisterConstraintKey>,
    tbl_u8x16_reg: Option<RegisterConstraintKey>,
    align_right_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    bit_or_u8x16_reg: Option<RegisterConstraintKey>,
    cmpeq_u8x16_reg: Option<RegisterConstraintKey>,
    cmpgt_i8x16_reg: Option<RegisterConstraintKey>,
    bit_and_u8x16_reg: Option<RegisterConstraintKey>,
    shift_left_u32x4_reg: Option<RegisterConstraintKey>,
    shift_right_logical_u32x4_reg: Option<RegisterConstraintKey>,
    bit_and_u32x4_reg: Option<RegisterConstraintKey>,
    bit_andnot_u32x4_reg: Option<RegisterConstraintKey>,
    bit_xor_u32x4_reg: Option<RegisterConstraintKey>,
    bit_or_u32x4_reg: Option<RegisterConstraintKey>,
    sub_u8x16_reg: Option<RegisterConstraintKey>,
    min_u8x16_reg: Option<RegisterConstraintKey>,
    max_u8x16_reg: Option<RegisterConstraintKey>,
    cmpeq_u32x4_reg: Option<RegisterConstraintKey>,
    cmpgt_i32x4_reg: Option<RegisterConstraintKey>,
    div_f32x4_reg: Option<RegisterConstraintKey>,
    add_f64x2_reg: Option<RegisterConstraintKey>,
    sub_f64x2_reg: Option<RegisterConstraintKey>,
    mul_f64x2_reg: Option<RegisterConstraintKey>,
    div_f64x2_reg: Option<RegisterConstraintKey>,
    min_f32x4_reg: Option<RegisterConstraintKey>,
    max_f32x4_reg: Option<RegisterConstraintKey>,
    min_f64x2_reg: Option<RegisterConstraintKey>,
    max_f64x2_reg: Option<RegisterConstraintKey>,
    cmpeq_f32x4_reg: Option<RegisterConstraintKey>,
    cmplt_f32x4_reg: Option<RegisterConstraintKey>,
    cmple_f32x4_reg: Option<RegisterConstraintKey>,
    cmpeq_f64x2_reg: Option<RegisterConstraintKey>,
    cmplt_f64x2_reg: Option<RegisterConstraintKey>,
    cmple_f64x2_reg: Option<RegisterConstraintKey>,
    fma_f64x2_reg: Option<RegisterConstraintKey>,
    table_lookup_2_u8x16_reg: Option<RegisterConstraintKey>,
    abs_i8x16_reg: Option<RegisterConstraintKey>,
    abs_i32x4_reg: Option<RegisterConstraintKey>,
    sqrt_f32x4_reg: Option<RegisterConstraintKey>,
    neg_f32x4_reg: Option<RegisterConstraintKey>,
    sqrt_f64x2_reg: Option<RegisterConstraintKey>,
    convert_i32x4_to_f32x4_reg: Option<RegisterConstraintKey>,
    convert_f32x4_to_i32x4_saturating_reg: Option<RegisterConstraintKey>,
    shift_left_i16x8_reg: Option<RegisterConstraintKey>,
    shift_right_logical_i16x8_reg: Option<RegisterConstraintKey>,
    shift_left_u64x2_reg: Option<RegisterConstraintKey>,
    shift_right_logical_u64x2_reg: Option<RegisterConstraintKey>,
    shift_left_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    shift_right_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    shuffle_u32x4_reg: Option<RegisterConstraintKey>,
    mul_high_i16x8_reg: Option<RegisterConstraintKey>,
    mul_high_round_scale_i16x8_reg: Option<RegisterConstraintKey>,
    add_u64x2_reg: Option<RegisterConstraintKey>,
    sub_u64x2_reg: Option<RegisterConstraintKey>,
    max_i16x8_reg: Option<RegisterConstraintKey>,
    cmpeq_i16x8_reg: Option<RegisterConstraintKey>,
    saturating_add_u8x16_reg: Option<RegisterConstraintKey>,
    saturating_sub_u8x16_reg: Option<RegisterConstraintKey>,
    saturating_add_i8x16_reg: Option<RegisterConstraintKey>,
    saturating_sub_i8x16_reg: Option<RegisterConstraintKey>,
    saturating_add_i16x8_reg: Option<RegisterConstraintKey>,
    saturating_sub_i16x8_reg: Option<RegisterConstraintKey>,
    saturating_add_u16x8_reg: Option<RegisterConstraintKey>,
    saturating_sub_u16x8_reg: Option<RegisterConstraintKey>,
    min_i8x16_reg: Option<RegisterConstraintKey>,
    max_i8x16_reg: Option<RegisterConstraintKey>,
    min_u16x8_reg: Option<RegisterConstraintKey>,
    max_u16x8_reg: Option<RegisterConstraintKey>,
    min_i32x4_reg: Option<RegisterConstraintKey>,
    max_i32x4_reg: Option<RegisterConstraintKey>,
    min_u32x4_reg: Option<RegisterConstraintKey>,
    max_u32x4_reg: Option<RegisterConstraintKey>,
    avg_u8x16_reg: Option<RegisterConstraintKey>,
    avg_u16x8_reg: Option<RegisterConstraintKey>,
    mul_high_u16x8_reg: Option<RegisterConstraintKey>,
    mul_add_words_to_i32x4_reg: Option<RegisterConstraintKey>,
    cmpeq_u64x2_reg: Option<RegisterConstraintKey>,
    cmpgt_i64x2_reg: Option<RegisterConstraintKey>,
    mul_i32x4_reg: Option<RegisterConstraintKey>,
    shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    widen_i16x4_to_i32x4_reg: Option<RegisterConstraintKey>,
    narrow_i32x4_to_i16x4_reg: Option<RegisterConstraintKey>,
    sub_i32x4_reg: Option<RegisterConstraintKey>,
    pack_i32x4_pair_to_i16x8_reg: Option<RegisterConstraintKey>,
    round_pack_i32x4_pair_to_i16x8_reg: Option<RegisterConstraintKey>,
    narrow_pair_i16x8_to_u8x16_reg: Option<RegisterConstraintKey>,
    widen_dup_u8x4_to_i16x8_reg: Option<RegisterConstraintKey>,
    rounding_shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    widen_low_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
    widen_high_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
    copy_128_reg: Option<RegisterConstraintKey>,
    concat_u8x8_reg: Option<RegisterConstraintKey>,
    shuffle_general_i16x8_reg: Option<RegisterConstraintKey>,
    deinterleave3_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    interleave3_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    deinterleave4_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    interleave4_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    interleave4_u8x8_regs_to_mem: Option<RegisterConstraintKey>,
    movemask_u8x16_reg: Option<RegisterConstraintKey>,
    movemask_u32x4_reg: Option<RegisterConstraintKey>,
    movemask_u64x2_reg: Option<RegisterConstraintKey>,
}

impl PackedRegKeys {
    fn from_keys(
        keys: &SelectedConstraintKeys,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        let out = Self {
            load_128: keys.packed_load_128?,
            store_128: keys.packed_store_128?,
            load_64: keys.packed_load_64_zero_extend?,
            store_64: keys.packed_store_64?,
            load_32: keys.packed_load_32_zero_extend?,
            store_32: keys.packed_store_32?,
            materialize_zero: keys.packed_materialize_zero?,
            from_gpr64_zero_extend: keys.packed_from_gpr64_zero_extend?,
            broadcast_gpr: keys.packed_broadcast_gpr,
            from_gpr64_pair: keys.packed_from_gpr64_pair?,
            add_reg: keys.packed_add_i16x8_reg?,
            sub_reg: keys.packed_sub_i16x8_reg?,
            shift_right_reg: keys.packed_shift_right_i16x8_reg?,
            shuffle_reg: keys.packed_shuffle_i16x8_reg?,
            widen_u8x8_reg: keys.packed_widen_u8x8_to_i16x8_reg?,
            narrow_u8x8_reg: keys.packed_narrow_i16x8_to_u8x8_saturating_reg?,
            add_u8x16_reg: keys.packed_add_u8x16_reg?,
            min_i16x8_reg: keys.packed_min_i16x8_reg?,
            cmpgt_i16x8_reg: keys.packed_cmpgt_i16x8_reg?,
            bit_and_i16x8_reg: keys.packed_bit_and_i16x8_reg?,
            bit_andnot_i16x8_reg: keys.packed_bit_andnot_i16x8_reg?,
            abs_i16x8_reg: keys.packed_abs_i16x8_reg?,
            add_u32x4_reg: keys.packed_add_u32x4_reg,
            udot_u8x16_to_u32x4_reg: keys.packed_udot_u8x16_to_u32x4_reg,
            bit_xor_u64x2_reg: keys.packed_bit_xor_u64x2_reg,
            clmul_step_u64x2_reg: keys.packed_clmul_step_u64x2_reg,
            clmul_xor_u64x2_reg: keys.packed_clmul_xor_u64x2_reg,
            add_f32x4_reg: keys.packed_add_f32x4_reg,
            sub_f32x4_reg: keys.packed_sub_f32x4_reg,
            mul_f32x4_reg: keys.packed_mul_f32x4_reg,
            fma_f32x4_reg: keys.packed_fma_f32x4_reg,
            mul_add_i16x8_reg: keys.packed_mul_add_i16x8_reg,
            bit_select_f32x4_reg: keys.packed_bit_select_f32x4_reg,
            abs_diff_i16x8_reg: keys.packed_abs_diff_i16x8_reg,
            bit_select_i16x8_reg: keys.packed_bit_select_i16x8_reg,
            mul_i16x8_reg: keys.packed_mul_i16x8_reg,
            tbl_u8x16_reg: keys.packed_tbl_u8x16_reg,
            align_right_bytes_u8x16_reg: keys.packed_align_right_bytes_u8x16_reg,
            bit_or_u8x16_reg: keys.packed_bit_or_u8x16_reg,
            cmpeq_u8x16_reg: keys.packed_cmpeq_u8x16_reg,
            cmpgt_i8x16_reg: keys.packed_cmpgt_i8x16_reg,
            bit_and_u8x16_reg: keys.packed_bit_and_u8x16_reg,
            shift_left_u32x4_reg: keys.packed_shift_left_u32x4_reg,
            shift_right_logical_u32x4_reg: keys.packed_shift_right_logical_u32x4_reg,
            bit_and_u32x4_reg: keys.packed_bit_and_u32x4_reg,
            bit_andnot_u32x4_reg: keys.packed_bit_andnot_u32x4_reg,
            bit_xor_u32x4_reg: keys.packed_bit_xor_u32x4_reg,
            bit_or_u32x4_reg: keys.packed_bit_or_u32x4_reg,
            sub_u8x16_reg: keys.packed_sub_u8x16_reg,
            min_u8x16_reg: keys.packed_min_u8x16_reg,
            max_u8x16_reg: keys.packed_max_u8x16_reg,
            cmpeq_u32x4_reg: keys.packed_cmpeq_u32x4_reg,
            cmpgt_i32x4_reg: keys.packed_cmpgt_i32x4_reg,
            div_f32x4_reg: keys.packed_div_f32x4_reg,
            add_f64x2_reg: keys.packed_add_f64x2_reg,
            sub_f64x2_reg: keys.packed_sub_f64x2_reg,
            mul_f64x2_reg: keys.packed_mul_f64x2_reg,
            div_f64x2_reg: keys.packed_div_f64x2_reg,
            min_f32x4_reg: keys.packed_min_f32x4_reg,
            max_f32x4_reg: keys.packed_max_f32x4_reg,
            min_f64x2_reg: keys.packed_min_f64x2_reg,
            max_f64x2_reg: keys.packed_max_f64x2_reg,
            cmpeq_f32x4_reg: keys.packed_cmpeq_f32x4_reg,
            cmplt_f32x4_reg: keys.packed_cmplt_f32x4_reg,
            cmple_f32x4_reg: keys.packed_cmple_f32x4_reg,
            cmpeq_f64x2_reg: keys.packed_cmpeq_f64x2_reg,
            cmplt_f64x2_reg: keys.packed_cmplt_f64x2_reg,
            cmple_f64x2_reg: keys.packed_cmple_f64x2_reg,
            fma_f64x2_reg: keys.packed_fma_f64x2_reg,
            table_lookup_2_u8x16_reg: keys.packed_table_lookup_2_u8x16_reg,
            abs_i8x16_reg: keys.packed_abs_i8x16_reg,
            abs_i32x4_reg: keys.packed_abs_i32x4_reg,
            sqrt_f32x4_reg: keys.packed_sqrt_f32x4_reg,
            neg_f32x4_reg: keys.packed_neg_f32x4_reg,
            sqrt_f64x2_reg: keys.packed_sqrt_f64x2_reg,
            convert_i32x4_to_f32x4_reg: keys.packed_convert_i32x4_to_f32x4_reg,
            convert_f32x4_to_i32x4_saturating_reg: keys
                .packed_convert_f32x4_to_i32x4_saturating_reg,
            shift_left_i16x8_reg: keys.packed_shift_left_i16x8_reg,
            shift_right_logical_i16x8_reg: keys.packed_shift_right_logical_i16x8_reg,
            shift_left_u64x2_reg: keys.packed_shift_left_u64x2_reg,
            shift_right_logical_u64x2_reg: keys.packed_shift_right_logical_u64x2_reg,
            shift_left_bytes_u8x16_reg: keys.packed_shift_left_bytes_u8x16_reg,
            shift_right_bytes_u8x16_reg: keys.packed_shift_right_bytes_u8x16_reg,
            shuffle_u32x4_reg: keys.packed_shuffle_u32x4_reg,
            mul_high_i16x8_reg: keys.packed_mul_high_i16x8_reg,
            mul_high_round_scale_i16x8_reg: keys.packed_mul_high_round_scale_i16x8_reg,
            add_u64x2_reg: keys.packed_add_u64x2_reg,
            sub_u64x2_reg: keys.packed_sub_u64x2_reg,
            max_i16x8_reg: keys.packed_max_i16x8_reg,
            cmpeq_i16x8_reg: keys.packed_cmpeq_i16x8_reg,
            saturating_add_u8x16_reg: keys.packed_saturating_add_u8x16_reg,
            saturating_sub_u8x16_reg: keys.packed_saturating_sub_u8x16_reg,
            saturating_add_i8x16_reg: keys.packed_saturating_add_i8x16_reg,
            saturating_sub_i8x16_reg: keys.packed_saturating_sub_i8x16_reg,
            saturating_add_i16x8_reg: keys.packed_saturating_add_i16x8_reg,
            saturating_sub_i16x8_reg: keys.packed_saturating_sub_i16x8_reg,
            saturating_add_u16x8_reg: keys.packed_saturating_add_u16x8_reg,
            saturating_sub_u16x8_reg: keys.packed_saturating_sub_u16x8_reg,
            min_i8x16_reg: keys.packed_min_i8x16_reg,
            max_i8x16_reg: keys.packed_max_i8x16_reg,
            min_u16x8_reg: keys.packed_min_u16x8_reg,
            max_u16x8_reg: keys.packed_max_u16x8_reg,
            min_i32x4_reg: keys.packed_min_i32x4_reg,
            max_i32x4_reg: keys.packed_max_i32x4_reg,
            min_u32x4_reg: keys.packed_min_u32x4_reg,
            max_u32x4_reg: keys.packed_max_u32x4_reg,
            avg_u8x16_reg: keys.packed_avg_u8x16_reg,
            avg_u16x8_reg: keys.packed_avg_u16x8_reg,
            mul_high_u16x8_reg: keys.packed_mul_high_u16x8_reg,
            mul_add_words_to_i32x4_reg: keys.packed_mul_add_words_to_i32x4_reg,
            cmpeq_u64x2_reg: keys.packed_cmpeq_u64x2_reg,
            cmpgt_i64x2_reg: keys.packed_cmpgt_i64x2_reg,
            mul_i32x4_reg: keys.packed_mul_i32x4_reg,
            shift_right_i32x4_reg: keys.packed_shift_right_i32x4_reg,
            widen_i16x4_to_i32x4_reg: keys.packed_widen_i16x4_to_i32x4_reg,
            narrow_i32x4_to_i16x4_reg: keys.packed_narrow_i32x4_to_i16x4_saturating_reg,
            sub_i32x4_reg: keys.packed_sub_i32x4_reg,
            pack_i32x4_pair_to_i16x8_reg: keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg,
            round_pack_i32x4_pair_to_i16x8_reg: keys
                .packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg,
            narrow_pair_i16x8_to_u8x16_reg: keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg,
            widen_dup_u8x4_to_i16x8_reg: keys.packed_widen_dup_u8x4_to_i16x8_reg,
            rounding_shift_right_i32x4_reg: keys.packed_rounding_shift_right_i32x4_reg,
            widen_low_i16x8_to_i32x4_reg: keys.packed_widen_low_i16x8_to_i32x4_reg,
            widen_high_i16x8_to_i32x4_reg: keys.packed_widen_high_i16x8_to_i32x4_reg,
            copy_128_reg: keys.packed_copy_128_reg,
            concat_u8x8_reg: keys.packed_concat_u8x8_reg,
            shuffle_general_i16x8_reg: keys.packed_shuffle_general_i16x8_reg,
            deinterleave3_u8x16_mem_to_regs: keys.packed_deinterleave3_u8x16_mem_to_regs,
            interleave3_u8x16_regs_to_mem: keys.packed_interleave3_u8x16_regs_to_mem,
            deinterleave4_u8x16_mem_to_regs: keys.packed_deinterleave4_u8x16_mem_to_regs,
            interleave4_u8x16_regs_to_mem: keys.packed_interleave4_u8x16_regs_to_mem,
            interleave4_u8x8_regs_to_mem: keys.packed_interleave4_u8x8_regs_to_mem,
            movemask_u8x16_reg: keys.packed_movemask_u8x16_reg,
            movemask_u32x4_reg: keys.packed_movemask_u32x4_reg,
            movemask_u64x2_reg: keys.packed_movemask_u64x2_reg,
        };
        for key in [
            out.load_128,
            out.store_128,
            out.load_64,
            out.store_64,
            out.load_32,
            out.store_32,
            out.materialize_zero,
            out.from_gpr64_zero_extend,
            out.from_gpr64_pair,
            out.add_reg,
            out.sub_reg,
            out.shift_right_reg,
            out.shuffle_reg,
            out.widen_u8x8_reg,
            out.narrow_u8x8_reg,
            out.add_u8x16_reg,
            out.min_i16x8_reg,
            out.cmpgt_i16x8_reg,
            out.bit_and_i16x8_reg,
            out.bit_andnot_i16x8_reg,
            out.abs_i16x8_reg,
        ] {
            environment.constraint(key)?;
        }
        for opt_key in [
            out.broadcast_gpr,
            out.copy_128_reg,
            out.concat_u8x8_reg,
            out.shuffle_general_i16x8_reg,
            out.deinterleave3_u8x16_mem_to_regs,
            out.interleave3_u8x16_regs_to_mem,
            out.deinterleave4_u8x16_mem_to_regs,
            out.interleave4_u8x16_regs_to_mem,
            out.interleave4_u8x8_regs_to_mem,
            out.movemask_u8x16_reg,
            out.movemask_u32x4_reg,
            out.movemask_u64x2_reg,
        ]
        .into_iter()
        .flatten()
        {
            environment.constraint(opt_key)?;
        }
        Some(out)
    }
}

fn constraint_row(
    environment: &ValidatedTargetRegisterEnvironment,
    key: RegisterConstraintKey,
) -> Result<&RegisterInstructionConstraint, StructuralRewriteError> {
    environment
        .constraint(key)
        .ok_or(StructuralRewriteError::MissingConstraint(key))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PtrOrigin {
    Local {
        slot: LocalStorageSlotId,
        offset: u32,
    },
    External {
        base: VirtualRegisterId,
        offset: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SymByte {
    Unknown,
    Const(u8),
    VecLaneByte {
        vreg: VirtualRegisterId,
        byte_index: u8,
    },
    GprByte {
        vreg: VirtualRegisterId,
        byte_index: u8,
    },
    FprByte {
        vreg: VirtualRegisterId,
        byte_index: u8,
    },
}

#[derive(Clone, Copy)]
struct PendingVecWrite {
    offset: u32,
    len: u32,
    vreg: VirtualRegisterId,
    is_gpr: bool,
}

fn match_gpr32_zero_ext_bytes(
    bytes: &[SymByte; 8],
    gpr_bytes: &VregMap<[SymByte; 8]>,
) -> Option<VirtualRegisterId> {
    let src = match_gpr_bytes(&bytes[..4])?;
    let known = gpr_bytes.get(&src)?;
    if known[4..8] == [SymByte::Const(0); 4] {
        Some(src)
    } else {
        None
    }
}

#[derive(Clone, Copy)]
enum ExtStoreSource {
    Zero,
    VecSlice(VirtualRegisterId, u8),
    GprSplat(VirtualRegisterId, u8),
}

#[derive(Clone, Copy)]
struct ExtStoreInfo {
    width: u8,
    base: VirtualRegisterId,
    offset: u32,
    source: ExtStoreSource,
}

#[derive(Clone, Copy)]
struct ExtLoad8Origin {
    base: VirtualRegisterId,
    offset: u32,
    inst_id: SelectedInstructionId,
}

#[derive(Clone, Copy)]
struct FoldedExtLoadGroup {
    old_ids: [Option<SelectedInstructionId>; 4],
    replacement_id: SelectedInstructionId,
}

impl FoldedExtLoadGroup {
    fn from_pair(
        lo_id: SelectedInstructionId,
        hi_id: Option<SelectedInstructionId>,
        replacement_id: SelectedInstructionId,
    ) -> Self {
        Self {
            old_ids: [Some(lo_id), hi_id, None, None],
            replacement_id,
        }
    }

    fn from_quad(ids: [SelectedInstructionId; 4], replacement_id: SelectedInstructionId) -> Self {
        Self {
            old_ids: [Some(ids[0]), Some(ids[1]), Some(ids[2]), Some(ids[3])],
            replacement_id,
        }
    }
}

/// The packed opcode table selects the register or memory form before
/// either slot planning or block rewriting consults target keys.
#[derive(Clone, Copy)]
enum PackedForm {
    Register,
    MovemaskU8x16,
    MovemaskU32x4,
    MovemaskU64x2,
    Concat,
    WidenAdd,
    ShuffleGeneral,
    Deinterleave3U8x16,
    Deinterleave4U8x16,
    Interleave3U8x16,
    Interleave4U8x16,
    Interleave4U8x8,
}

#[derive(Clone, Copy)]
struct PackedOpSpec {
    form: PackedForm,
    in_widths: [u32; 3],
    in_count: usize,
    out_bytes: u32,
}

fn packed_op_spec(kind: &SelectedInstructionKind) -> Option<PackedOpSpec> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted packed-SIMD opcode specification table; non-packed instructions return None.
    match kind {
        SelectedInstructionKind::PackedAddI16x8
        | SelectedInstructionKind::PackedSubI16x8
        | SelectedInstructionKind::PackedShuffleI16x8 { .. }
        | SelectedInstructionKind::PackedAddU8x16
        | SelectedInstructionKind::PackedMinI16x8
        | SelectedInstructionKind::PackedCmpGtI16x8
        | SelectedInstructionKind::PackedBitAndI16x8
        | SelectedInstructionKind::PackedBitAndNotI16x8
        | SelectedInstructionKind::PackedAddU32x4
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4
        | SelectedInstructionKind::PackedBitXorU64x2
        | SelectedInstructionKind::PackedClmulStepU64x2
        | SelectedInstructionKind::PackedAddF32x4
        | SelectedInstructionKind::PackedSubF32x4
        | SelectedInstructionKind::PackedMulF32x4
        | SelectedInstructionKind::PackedAbsDiffI16x8
        | SelectedInstructionKind::PackedMulI16x8
        | SelectedInstructionKind::PackedTblU8x16
        | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedBitOrU8x16
        | SelectedInstructionKind::PackedCmpEqU8x16
        | SelectedInstructionKind::PackedCmpGtI8x16
        | SelectedInstructionKind::PackedBitAndU8x16
        | SelectedInstructionKind::PackedBitAndU32x4
        | SelectedInstructionKind::PackedBitAndNotU32x4
        | SelectedInstructionKind::PackedBitXorU32x4
        | SelectedInstructionKind::PackedBitOrU32x4
        | SelectedInstructionKind::PackedSubU8x16
        | SelectedInstructionKind::PackedMinU8x16
        | SelectedInstructionKind::PackedMaxU8x16
        | SelectedInstructionKind::PackedCmpEqU32x4
        | SelectedInstructionKind::PackedCmpGtI32x4
        | SelectedInstructionKind::PackedDivF32x4
        | SelectedInstructionKind::PackedAddF64x2
        | SelectedInstructionKind::PackedSubF64x2
        | SelectedInstructionKind::PackedMulF64x2
        | SelectedInstructionKind::PackedDivF64x2
        | SelectedInstructionKind::PackedMinF32x4
        | SelectedInstructionKind::PackedMaxF32x4
        | SelectedInstructionKind::PackedMinF64x2
        | SelectedInstructionKind::PackedMaxF64x2
        | SelectedInstructionKind::PackedCmpEqF32x4
        | SelectedInstructionKind::PackedCmpLtF32x4
        | SelectedInstructionKind::PackedCmpLeF32x4
        | SelectedInstructionKind::PackedCmpEqF64x2
        | SelectedInstructionKind::PackedCmpLtF64x2
        | SelectedInstructionKind::PackedCmpLeF64x2
        | SelectedInstructionKind::PackedMulHighI16x8
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
        | SelectedInstructionKind::PackedAddU64x2
        | SelectedInstructionKind::PackedSubU64x2
        | SelectedInstructionKind::PackedMaxI16x8
        | SelectedInstructionKind::PackedCmpEqI16x8
        | SelectedInstructionKind::PackedSaturatingAddU8x16
        | SelectedInstructionKind::PackedSaturatingSubU8x16
        | SelectedInstructionKind::PackedSaturatingAddI8x16
        | SelectedInstructionKind::PackedSaturatingSubI8x16
        | SelectedInstructionKind::PackedSaturatingAddI16x8
        | SelectedInstructionKind::PackedSaturatingSubI16x8
        | SelectedInstructionKind::PackedSaturatingAddU16x8
        | SelectedInstructionKind::PackedSaturatingSubU16x8
        | SelectedInstructionKind::PackedMinI8x16
        | SelectedInstructionKind::PackedMaxI8x16
        | SelectedInstructionKind::PackedMinU16x8
        | SelectedInstructionKind::PackedMaxU16x8
        | SelectedInstructionKind::PackedMinI32x4
        | SelectedInstructionKind::PackedMaxI32x4
        | SelectedInstructionKind::PackedMinU32x4
        | SelectedInstructionKind::PackedMaxU32x4
        | SelectedInstructionKind::PackedAvgU8x16
        | SelectedInstructionKind::PackedAvgU16x8
        | SelectedInstructionKind::PackedMulHighU16x8
        | SelectedInstructionKind::PackedMulAddWordsToI32x4
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
        | SelectedInstructionKind::PackedCmpEqU64x2
        | SelectedInstructionKind::PackedCmpGtI64x2
        | SelectedInstructionKind::PackedMulI32x4
        | SelectedInstructionKind::PackedSubI32x4
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedFmaF32x4
        | SelectedInstructionKind::PackedFmaF64x2
        | SelectedInstructionKind::PackedBitSelectF32x4
        | SelectedInstructionKind::PackedTableLookup2U8x16 => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [16, 16, 16],
            in_count: 3,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
        | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
        | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShuffleU32x4 { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
        | SelectedInstructionKind::PackedAbsI16x8
        | SelectedInstructionKind::PackedAbsI8x16
        | SelectedInstructionKind::PackedAbsI32x4
        | SelectedInstructionKind::PackedSqrtF32x4
        | SelectedInstructionKind::PackedNegF32x4
        | SelectedInstructionKind::PackedSqrtF64x2
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x8ToI16x8
        | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4 => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [8, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x4ToI16x8
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8 => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [4, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 8,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => Some(PackedOpSpec {
            form: PackedForm::Register,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU8x16 => Some(PackedOpSpec {
            form: PackedForm::MovemaskU8x16,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU32x4 => Some(PackedOpSpec {
            form: PackedForm::MovemaskU32x4,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU64x2 => Some(PackedOpSpec {
            form: PackedForm::MovemaskU64x2,
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedConcatU8x8 => Some(PackedOpSpec {
            form: PackedForm::Concat,
            in_widths: [8, 8, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8 => Some(PackedOpSpec {
            form: PackedForm::WidenAdd,
            in_widths: [8, 8, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => Some(PackedOpSpec {
            form: PackedForm::WidenAdd,
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => Some(PackedOpSpec {
            form: PackedForm::ShuffleGeneral,
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedDeinterleave3U8x16 => Some(PackedOpSpec {
            form: PackedForm::Deinterleave3U8x16,
            in_widths: [48, 0, 0],
            in_count: 1,
            out_bytes: 48,
        }),
        SelectedInstructionKind::PackedDeinterleave4U8x16 => Some(PackedOpSpec {
            form: PackedForm::Deinterleave4U8x16,
            in_widths: [64, 0, 0],
            in_count: 1,
            out_bytes: 64,
        }),
        SelectedInstructionKind::PackedInterleave3U8x16 => Some(PackedOpSpec {
            form: PackedForm::Interleave3U8x16,
            in_widths: [48, 0, 0],
            in_count: 1,
            out_bytes: 48,
        }),
        SelectedInstructionKind::PackedInterleave4U8x16 => Some(PackedOpSpec {
            form: PackedForm::Interleave4U8x16,
            in_widths: [64, 0, 0],
            in_count: 1,
            out_bytes: 64,
        }),
        SelectedInstructionKind::PackedInterleave4U8x8 => Some(PackedOpSpec {
            form: PackedForm::Interleave4U8x8,
            in_widths: [32, 0, 0],
            in_count: 1,
            out_bytes: 32,
        }),
        _ => None,
    }
}

fn external_offset_supported(arch: target::Architecture, offset: u64) -> bool {
    match arch {
        target::Architecture::X86_64 => offset <= i32::MAX as u64,
        target::Architecture::Aarch64 => {
            offset <= 255 || (offset.is_multiple_of(8) && offset <= 32760)
        }
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => false,
    }
}

fn packed_mem_offset_supported(arch: target::Architecture, offset: u32, width: u32) -> bool {
    match arch {
        target::Architecture::X86_64 => offset <= i32::MAX as u32,
        target::Architecture::Aarch64 => {
            (offset.is_multiple_of(width) && offset / width <= 4095) || offset <= 255
        }
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => false,
    }
}

#[derive(Clone)]
struct VecBlockParam {
    slot: LocalStorageSlotId,
    offset: u32,
    param_vreg: VirtualRegisterId,
    param_source_value: ValueId,
    parameter_index: usize,
}

fn collect_slot_raw_read_blocks(
    function: &SelectedFunction,
    slot_analysis: &SlotAnalysis,
) -> SlotMap<FlatSet<usize>> {
    let mut raw_read_blocks: SlotMap<FlatSet<usize>> = SlotMap::new();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        if let Some(edge_reads) = slot_analysis.structural_edge_read_slots.get(&b_idx) {
            for &slot in edge_reads {
                raw_read_blocks.entry(slot).or_default().insert(b_idx);
            }
        }
        for inst in &block.instructions {
            if let Some((FrameStorageSlotId::Local(slot), false, ..)) =
                direct_frame_access(&inst.kind)
            {
                raw_read_blocks.entry(slot).or_default().insert(b_idx);
                continue;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                for (pos, op) in inst.operands.iter().enumerate() {
                    if matches!(op.access, RegisterOperandAccess::Def) || pos == spec.in_count {
                        continue;
                    }
                    if let Some(&(_, slot, _)) =
                        slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                    {
                        raw_read_blocks.entry(slot).or_default().insert(b_idx);
                    }
                }
                continue;
            }
            for (pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(_, slot, _)) =
                    slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                else {
                    continue;
                };
                let writes_through =
                    pos == 0 && pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes);
                let derives = pos == 0
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    );
                if !(writes_through || derives) {
                    raw_read_blocks.entry(slot).or_default().insert(b_idx);
                }
            }
        }
    }
    raw_read_blocks
}

use slot_analysis::max_used_value_id;

fn alloc_value_id(next_value_id: &mut u64) -> ValueId {
    let id = ValueId::new(*next_value_id).expect("non-zero ValueId");
    *next_value_id = next_value_id.saturating_add(1);
    id
}

struct DominatorTree {
    tin: Vec<u32>,  // Euler-tour entry timestamp per block; 0 means unreachable.
    tout: Vec<u32>, // Euler-tour exit timestamp; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
}

impl DominatorTree {
    fn compute(
        block_count: usize,
        entry_index: usize,
        rpo: &[usize],
        in_offsets: &[usize],
        in_edges: &[(usize, usize)],
    ) -> Self {
        if block_count == 0 || rpo.is_empty() {
            return Self {
                tin: vec![0; block_count],
                tout: vec![0; block_count],
            };
        }
        if block_count == 1 {
            return Self {
                tin: vec![1],
                tout: vec![2],
            };
        }

        let mut rpo_index = vec![usize::MAX; block_count];
        for (order_pos, &block_index) in rpo.iter().enumerate() {
            rpo_index[block_index] = order_pos;
        }

        let mut idom = vec![usize::MAX; block_count];
        idom[entry_index] = entry_index;
        let intersect = |mut left: usize, mut right: usize, idom: &[usize]| -> usize {
            while left != right {
                while rpo_index[left] > rpo_index[right] {
                    left = idom[left];
                }
                while rpo_index[right] > rpo_index[left] {
                    right = idom[right];
                }
            }
            left
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &block_index in rpo.iter().skip(1) {
                let mut new_idom = usize::MAX;
                for &(pred_index, _) in
                    &in_edges[in_offsets[block_index]..in_offsets[block_index + 1]]
                {
                    if idom[pred_index] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            pred_index
                        } else {
                            intersect(pred_index, new_idom, &idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[block_index] != new_idom {
                    idom[block_index] = new_idom;
                    changed = true;
                }
            }
        }

        let mut child_counts = vec![0usize; block_count];
        let mut total_children = 0usize;
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_index && parent_index != usize::MAX {
                child_counts[parent_index] += 1;
                total_children += 1;
            }
        }
        let mut child_offsets = Vec::with_capacity(block_count + 1);
        let mut child_cursors = Vec::with_capacity(block_count);
        let mut running = 0usize;
        child_offsets.push(0);
        for &count in &child_counts {
            child_cursors.push(running);
            running += count;
            child_offsets.push(running);
        }
        let mut child_targets = vec![0usize; total_children];
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_index && parent_index != usize::MAX {
                let slot = child_cursors[parent_index];
                child_targets[slot] = block_index;
                child_cursors[parent_index] = slot + 1;
            }
        }

        let mut tin = vec![0u32; block_count];
        let mut tout = vec![0u32; block_count];
        let mut timer = 1u32;
        let mut tour_stack: Vec<(usize, usize)> = Vec::with_capacity(rpo.len());
        tin[entry_index] = timer;
        timer += 1;
        tour_stack.push((entry_index, child_offsets[entry_index]));
        while let Some((node, child_cursor)) = tour_stack.pop() {
            let child_end = child_offsets[node + 1];
            if child_cursor < child_end {
                tour_stack.push((node, child_cursor + 1));
                let child = child_targets[child_cursor];
                tin[child] = timer;
                timer += 1;
                tour_stack.push((child, child_offsets[child]));
            } else {
                tout[node] = timer;
                timer += 1;
            }
        }

        Self { tin, tout }
    }

    #[inline]
    fn dominates(&self, dominator: usize, block: usize) -> bool {
        let dom_in = self.tin[dominator];
        let block_in = self.tin[block];
        dom_in != 0
            && block_in != 0
            && dom_in <= block_in
            && self.tout[block] <= self.tout[dominator]
    }
}

fn compute_in_call_cycle_scc(
    block_count: usize,
    succ_offsets: &[usize],
    succ_edges: &[(usize, usize)],
    has_call: &[bool],
) -> Vec<bool> {
    let mut in_call_cycle = vec![false; block_count];
    let mut disc = vec![0u32; block_count];
    let mut low = vec![0u32; block_count];
    let mut on_stack = vec![false; block_count];
    let mut next_disc = 1u32;
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut scc_members: Vec<usize> = Vec::new();

    for start_node in 0..block_count {
        if disc[start_node] != 0 {
            continue;
        }
        disc[start_node] = next_disc;
        low[start_node] = next_disc;
        next_disc += 1;
        tarjan_stack.push(start_node);
        on_stack[start_node] = true;
        dfs_stack.push((start_node, succ_offsets[start_node]));

        while let Some((node_ref, edge_cursor)) = dfs_stack.last_mut() {
            let node = *node_ref;
            if *edge_cursor < succ_offsets[node + 1] {
                let target = succ_edges[*edge_cursor].1;
                *edge_cursor += 1;
                if disc[target] == 0 {
                    disc[target] = next_disc;
                    low[target] = next_disc;
                    next_disc += 1;
                    tarjan_stack.push(target);
                    on_stack[target] = true;
                    dfs_stack.push((target, succ_offsets[target]));
                } else if on_stack[target] {
                    low[node] = low[node].min(disc[target]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    low[parent] = low[parent].min(low[node]);
                }
                if low[node] == disc[node] {
                    scc_members.clear();
                    let mut scc_has_call = false;
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        scc_has_call |= has_call[member];
                        scc_members.push(member);
                        if member == node {
                            break;
                        }
                    }
                    if scc_has_call {
                        let has_cycle = scc_members.len() > 1
                            || succ_edges[succ_offsets[node]..succ_offsets[node + 1]]
                                .iter()
                                .any(|&(_, target)| target == node);
                        if has_cycle {
                            for &member in &scc_members {
                                in_call_cycle[member] = true;
                            }
                        }
                    }
                }
            }
        }
    }
    in_call_cycle
}

// Both arms of a conditional transfer need their arguments before the
// branch. Reserve half of the vector bank per destination. Scalar floats
// and packed values of all widths compete for the same physical units.
struct VectorParameterBudget {
    per_block: u16, // Max promoted vector/float `BlockParameter`s per block (half the vector bank).
    block_count: usize, // Function block count used to lazily size `used` on first reservation.
    used: Vec<u16>, // Reserved parameter count per block index; empty until first reservation.
}

impl VectorParameterBudget {
    #[cfg(test)]
    fn for_fixture(
        function: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Self {
        Self::new(
            &FunctionMachineContext::baseline(function, environment),
            function.blocks.len(),
        )
    }

    fn new(machine: &FunctionMachineContext, block_count: usize) -> Self {
        // Mixed scalar and packed edge copies cannot all use EVEX encodings.
        let capacity = machine.baseline_vector_capacity();
        let per_block = capacity / 2;
        Self {
            per_block,
            block_count,
            used: Vec::new(),
        }
    }

    fn reserve(&mut self, block: usize) -> bool {
        if self.used.is_empty() {
            self.used.resize(self.block_count, 0);
        }
        if self.used[block] >= self.per_block {
            return false;
        }
        self.used[block] += 1;
        true
    }
}

struct CfgInfo {
    succ_offsets: Vec<usize>, // CSR row offsets into `succ_edges` indexed by block index.
    succ_edges: Vec<(usize, usize)>, // `(edge_ordinal, successor_block_index)` pairs per block.
    in_offsets: Vec<usize>,   // CSR row offsets into `in_edges` indexed by block index.
    in_edges: Vec<(usize, usize)>, // `(predecessor_block_index, edge_ordinal)` pairs per block.
    rpo: Vec<usize>,          // Reachable block indices in reverse postorder from entry.
    reachable: Vec<bool>,     // Reachability bit per block index.
    dom: DominatorTree,       // O(1) dominance queries over reachable blocks.
    in_call_cycle: Vec<bool>, // True for blocks in an SCC cycle containing a call (blocks vector param promotion).
}

impl CfgInfo {
    #[inline]
    fn succs(&self, block_index: usize) -> &[(usize, usize)] {
        &self.succ_edges[self.succ_offsets[block_index]..self.succ_offsets[block_index + 1]]
    }

    #[inline]
    fn incoming_edges(&self, block_index: usize) -> &[(usize, usize)] {
        &self.in_edges[self.in_offsets[block_index]..self.in_offsets[block_index + 1]]
    }
}

struct ChunkBitset {
    words_per_row: usize, // `u64` words per block row; 0 when no chunks are tracked.
    bits: Vec<u64>,       // Flat `[block_index * words_per_row + word]` live-in bit matrix.
}

impl ChunkBitset {
    fn empty() -> Self {
        Self {
            words_per_row: 0,
            bits: Vec::new(),
        }
    }

    #[inline]
    fn contains(&self, block_index: usize, chunk_index: usize) -> bool {
        if self.words_per_row == 0 {
            return false;
        }
        let word = chunk_index >> 6;
        let bit = 1u64 << (chunk_index & 63);
        (self.bits[block_index * self.words_per_row + word] & bit) != 0
    }
}

fn analyze_cfg(
    function: &SelectedFunction,
    blocks_promotion: fn(&SelectedInstructionKind) -> bool,
) -> CfgInfo {
    let n = function.blocks.len();
    let mut id_to_idx = selected_instructions::scratch::StampMap::new();
    for (i, b) in function.blocks.iter().enumerate() {
        id_to_idx.insert(b.id.0, i);
    }
    let entry_idx = id_to_idx.get(function.entry_block.0).copied().unwrap_or(0);

    // Build flat CSR successor and incoming-edge graphs (4 Vecs total).
    let mut succ_offsets = Vec::with_capacity(n + 1);
    let mut succ_edges = Vec::with_capacity(n.saturating_mul(2));
    let mut in_counts = vec![0usize; n];
    for block in &function.blocks {
        succ_offsets.push(succ_edges.len());
        for (edge_ord, edge) in terminator_successors(&block.terminator)
            .into_iter()
            .enumerate()
        {
            if let Some(&s_idx) = id_to_idx.get(edge.block.0) {
                succ_edges.push((edge_ord, s_idx));
                in_counts[s_idx] += 1;
            }
        }
    }
    succ_offsets.push(succ_edges.len());

    let mut in_offsets = Vec::with_capacity(n + 1);
    let mut in_cursor = 0usize;
    for &count in &in_counts {
        in_offsets.push(in_cursor);
        in_cursor += count;
    }
    in_offsets.push(in_cursor);

    let mut in_edges = vec![(0usize, 0usize); in_cursor];
    let mut write_cursors = in_offsets[..n].to_vec();
    for b_idx in 0..n {
        for &(edge_ord, s_idx) in &succ_edges[succ_offsets[b_idx]..succ_offsets[b_idx + 1]] {
            let slot = write_cursors[s_idx];
            in_edges[slot] = (b_idx, edge_ord);
            write_cursors[s_idx] = slot + 1;
        }
    }

    // Iterative DFS postorder from entry_idx -> reverse for RPO.
    let mut reachable = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    if n > 0 {
        let mut stack: Vec<(usize, usize)> = vec![(entry_idx, 0)];
        reachable[entry_idx] = true;
        while let Some((u, next_child)) = stack.last_mut() {
            let u_idx = *u;
            let u_succs = &succ_edges[succ_offsets[u_idx]..succ_offsets[u_idx + 1]];
            if *next_child < u_succs.len() {
                let s_idx = u_succs[*next_child].1;
                *next_child += 1;
                if !reachable[s_idx] {
                    reachable[s_idx] = true;
                    stack.push((s_idx, 0));
                }
            } else {
                stack.pop();
                postorder.push(u_idx);
            }
        }
    }
    postorder.reverse();
    let rpo = postorder;

    // O(B)-space immediate dominators + Euler tour for O(1) `dominates` queries.
    let dom = DominatorTree::compute(n, entry_idx, &rpo, &in_offsets, &in_edges);

    let mut has_call = vec![false; n];
    let mut any_call = false;
    for (block_index, block) in function.blocks.iter().enumerate() {
        let block_has_call = block
            .instructions
            .iter()
            .any(|instruction| blocks_promotion(&instruction.kind))
            || matches!(
                block.terminator,
                SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
            );
        if block_has_call {
            has_call[block_index] = true;
            any_call = true;
        }
    }
    let in_call_cycle = if any_call {
        compute_in_call_cycle_scc(n, &succ_offsets, &succ_edges, &has_call)
    } else {
        vec![false; n]
    };

    CfgInfo {
        succ_offsets,
        succ_edges,
        in_offsets,
        in_edges,
        rpo,
        reachable,
        dom,
        in_call_cycle,
    }
}

fn compute_chunk_liveness(
    function: &SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    slot_analysis: &SlotAnalysis,
    packed_keys: &PackedRegKeys,
    cfg: &CfgInfo,
) -> (Vec<(LocalStorageSlotId, u32)>, ChunkBitset) {
    let mut touched: FlatSet<(LocalStorageSlotId, u32)> = FlatSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::PackedLoad128 { byte_offset }
            | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
            | SelectedInstructionKind::PackedStore128 { byte_offset }
            | SelectedInstructionKind::PackedStore64 { byte_offset }
            | SelectedInstructionKind::PackedStore32 { byte_offset } = inst.kind
            {
                let w = pointer_access(&inst.kind)
                    .expect("packed load/store has pointer_access")
                    .2 as u32;
                if let Some(op) = inst.operands.first()
                    && let Some(&(_, slot, base_off)) =
                        slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                {
                    let off = base_off.saturating_add(byte_offset);
                    let size = slot_sizes.get(&slot).copied().unwrap_or(0);
                    let mut c_off = (off / 16) * 16;
                    while c_off < off.saturating_add(w) && (c_off as usize) + 16 <= size {
                        touched.insert((slot, c_off));
                        c_off += 16;
                    }
                }
                continue;
            }
            let Some(spec) = packed_op_spec(&inst.kind) else {
                continue;
            };
            if spec.form.resolve(packed_keys).is_none() {
                continue;
            }
            for op_pos in 0..=spec.in_count {
                let Some(op) = inst.operands.get(op_pos) else {
                    continue;
                };
                let Some(&(_, slot, off)) =
                    slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                else {
                    continue;
                };
                let w = if op_pos < spec.in_count {
                    spec.in_widths[op_pos]
                } else {
                    spec.out_bytes
                };
                let size = slot_sizes.get(&slot).copied().unwrap_or(0);
                let mut c_off = (off / 16) * 16;
                while c_off < off.saturating_add(w) && (c_off as usize) + 16 <= size {
                    touched.insert((slot, c_off));
                    c_off += 16;
                }
            }
        }
    }
    let chunks: Vec<(LocalStorageSlotId, u32)> = touched.into_iter().collect();
    let m = chunks.len();
    let n = function.blocks.len();
    if m == 0 || n == 0 {
        return (chunks, ChunkBitset::empty());
    }
    let mut slot_chunk_indices: SlotMap<Vec<usize>> = SlotMap::new();
    for (ci, &(slot, _)) in chunks.iter().enumerate() {
        slot_chunk_indices.entry(slot).or_default().push(ci);
    }

    let words_per_row = m.div_ceil(64);
    let total_words = n * words_per_row;
    let mut chunk_use_bits = vec![0u64; total_words];
    let mut chunk_kill_bits = vec![0u64; total_words];
    let set_chunk_bit = |bits: &mut [u64], b_idx: usize, ci: usize| {
        bits[b_idx * words_per_row + (ci >> 6)] |= 1u64 << (ci & 63);
    };
    let overlap_mask = |c_off: u32, off: u32, len: u32| -> u16 {
        let c_end = c_off + 16;
        let end = off.saturating_add(len);
        let lo = c_off.max(off);
        let hi = c_end.min(end);
        if lo >= hi {
            return 0;
        }
        let width = hi - lo;
        (((1u32 << width) - 1) as u16) << (lo - c_off)
    };

    let mut written_mask = vec![0u16; m];
    for (b_idx, block) in function.blocks.iter().enumerate() {
        written_mask.fill(0);
        for inst in &block.instructions {
            if let Some((FrameStorageSlotId::Local(s), writes, byte_offset, width)) =
                direct_frame_access(&inst.kind)
            {
                if let Some(indices) = slot_chunk_indices.get(&s) {
                    for &ci in indices {
                        let mask = overlap_mask(chunks[ci].1, byte_offset, width as u32);
                        if mask != 0 {
                            if writes {
                                written_mask[ci] |= mask;
                                if written_mask[ci] == 0xFFFF {
                                    set_chunk_bit(&mut chunk_kill_bits, b_idx, ci);
                                }
                            } else if (mask & !written_mask[ci]) != 0 {
                                set_chunk_bit(&mut chunk_use_bits, b_idx, ci);
                            }
                        }
                    }
                }
                continue;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(op0) = inst.operands.first()
                    && let Some(&(_, s, off)) =
                        slot_analysis.ptr_to_slot_global.get(&op0.virtual_register)
                    && let Some(indices) = slot_chunk_indices.get(&s)
                {
                    let total_off = off.saturating_add(byte_offset);
                    for &ci in indices {
                        let mask = overlap_mask(chunks[ci].1, total_off, width as u32);
                        if mask != 0 {
                            if writes {
                                written_mask[ci] |= mask;
                                if written_mask[ci] == 0xFFFF {
                                    set_chunk_bit(&mut chunk_kill_bits, b_idx, ci);
                                }
                            } else if (mask & !written_mask[ci]) != 0 {
                                set_chunk_bit(&mut chunk_use_bits, b_idx, ci);
                            }
                        }
                    }
                }
                continue;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                    if let Some(op) = inst.operands.get(i)
                        && let Some(&(_, s, off)) =
                            slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                        && let Some(indices) = slot_chunk_indices.get(&s)
                    {
                        for &ci in indices {
                            let mask = overlap_mask(chunks[ci].1, off, width);
                            if (mask & !written_mask[ci]) != 0 {
                                set_chunk_bit(&mut chunk_use_bits, b_idx, ci);
                            }
                        }
                    }
                }
                if let Some(op) = inst.operands.get(spec.in_count)
                    && let Some(&(_, s, off)) =
                        slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                    && let Some(indices) = slot_chunk_indices.get(&s)
                {
                    for &ci in indices {
                        let mask = overlap_mask(chunks[ci].1, off, spec.out_bytes);
                        if mask != 0 {
                            written_mask[ci] |= mask;
                            if written_mask[ci] == 0xFFFF {
                                set_chunk_bit(&mut chunk_kill_bits, b_idx, ci);
                            }
                        }
                    }
                }
                continue;
            }
            if !matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
            ) {
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&(_, s, _)) =
                            slot_analysis.ptr_to_slot_global.get(&op.virtual_register)
                        && let Some(indices) = slot_chunk_indices.get(&s)
                    {
                        for &ci in indices {
                            if written_mask[ci] != 0xFFFF {
                                set_chunk_bit(&mut chunk_use_bits, b_idx, ci);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut edge_read_bits = vec![0u64; total_words];
    for &b_idx in &cfg.rpo {
        if let Some(read_slots) = slot_analysis.structural_edge_read_slots.get(&b_idx) {
            for s in read_slots {
                if let Some(indices) = slot_chunk_indices.get(s) {
                    for &ci in indices {
                        set_chunk_bit(&mut edge_read_bits, b_idx, ci);
                    }
                }
            }
        }
    }

    let live_in_bits = solve_packed_chunk_liveness_worklist(
        n,
        words_per_row,
        cfg,
        &edge_read_bits,
        &chunk_use_bits,
        &chunk_kill_bits,
    );

    (
        chunks,
        ChunkBitset {
            words_per_row,
            bits: live_in_bits,
        },
    )
}

fn solve_packed_chunk_liveness_worklist(
    block_count: usize,
    words_per_row: usize,
    cfg: &CfgInfo,
    edge_read_bits: &[u64],
    chunk_use_bits: &[u64],
    chunk_kill_bits: &[u64],
) -> Vec<u64> {
    let mut live_in_bits = vec![0u64; block_count * words_per_row];
    if block_count == 0 || words_per_row == 0 {
        return live_in_bits;
    }
    let mut out_row = vec![0u64; words_per_row];
    // Seed reachable blocks in RPO order so LIFO pops visit reverse-RPO first (1 pass on DAGs).
    let mut worklist: Vec<usize> = cfg.rpo.clone();
    let mut in_worklist = vec![false; block_count];
    for &block_index in &cfg.rpo {
        in_worklist[block_index] = true;
    }
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let row_base = block_index * words_per_row;
        out_row.copy_from_slice(&edge_read_bits[row_base..row_base + words_per_row]);
        for &(_, succ_block) in cfg.succs(block_index) {
            let succ_base = succ_block * words_per_row;
            for word_index in 0..words_per_row {
                out_row[word_index] |= live_in_bits[succ_base + word_index];
            }
        }
        let mut live_in_changed = false;
        for word_index in 0..words_per_row {
            let next_in = chunk_use_bits[row_base + word_index]
                | (out_row[word_index] & !chunk_kill_bits[row_base + word_index]);
            if next_in != live_in_bits[row_base + word_index] {
                live_in_bits[row_base + word_index] = next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &(pred_block, _) in cfg.incoming_edges(block_index) {
                if cfg.reachable[pred_block] && !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
    live_in_bits
}

fn ensure_edge_arg_source_value(
    arg_vreg: VirtualRegisterId,
    added_vregs: &mut [VirtualRegister],
    existing_vregs: &mut [VirtualRegister],
    next_value_id: &mut u64,
) -> Option<ValueId> {
    for r in added_vregs.iter_mut().chain(existing_vregs.iter_mut()) {
        if r.id != arg_vreg {
            continue;
        }
        return match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. } => Some(source_value),
            VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
                let sv = alloc_value_id(next_value_id);
                r.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: sv,
                };
                Some(sv)
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        };
    }
    None
}

enum PromotionMode<'a> {
    Baseline(Option<&'a selected_instructions::SelectedProgramContracts>),
    Explicit(
        Option<crate::aegraph::EntryRanges<'a>>,
        Option<(
            &'a selected_instructions::SelectedProgramContracts,
            &'a mut FunctionMachineContext,
        )>,
    ),
}

fn promote_function(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    gpr64_class: RegisterClassId,
    mode: PromotionMode<'_>,
) -> Result<(), StructuralRewriteError> {
    if function.blocks.is_empty() {
        return Ok(());
    }
    let mut baseline;
    let (proved_value_ranges, fold_rotates, publication, machine) = match mode {
        PromotionMode::Explicit(ranges, Some((program, machine))) => {
            (ranges, true, Some(program.publication()), machine)
        }
        PromotionMode::Baseline(Some(program)) => {
            let Some(context) = FunctionMachineContext::new(function, program, environment) else {
                return Ok(());
            };
            baseline = context;
            (None, false, Some(program.publication()), &mut baseline)
        }
        PromotionMode::Baseline(None) => {
            baseline = FunctionMachineContext::baseline(function, environment);
            (None, false, None, &mut baseline)
        }
        PromotionMode::Explicit(ranges, None) => {
            baseline = FunctionMachineContext::baseline(function, environment);
            (ranges, true, None, &mut baseline)
        }
    };
    let has_foreign_call = function.blocks.iter().any(|b| {
        b.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            )
        })
    });
    let has_packed_op = function_has_packed_op(function);
    if has_foreign_call && !has_packed_op {
        // Skip slot and vector rewrites, but keep independent scalar regions
        // eligible. The graph treats foreign argument homes, call operations
        // and result transport as barriers.
        if crate::aegraph::optimize_function_aegraph_with_model(
            function,
            environment,
            keys,
            gpr64_class,
            proved_value_ranges,
            &crate::aegraph::dp_extract::TargetCostModel::for_target(environment.target()),
            machine,
        ) {
            prune_dead_metadata(function);
            renumber_function(function);
        }
        return Ok(());
    }

    let original_parameters = proved_value_ranges
        .and_then(crate::aegraph::EntryRanges::selected)
        .filter(|ranges| !ranges.register_ranges.is_empty())
        .map(|_| std::sync::Arc::clone(&function.contracts));
    let mut multi_def_vregs_pre = collect_multi_def_vregs(function);
    cleanup::fold_scalar_immediates(function, environment, keys, |v| {
        multi_def_vregs_pre.contains(&v)
    });
    if cleanup::fold_boolean_branches(function, environment, |v| multi_def_vregs_pre.contains(&v)) {
        cleanup::fold_scalar_immediates(function, environment, keys, |v| {
            multi_def_vregs_pre.contains(&v)
        });
    }
    if cleanup::fold_constant_branches(
        function,
        environment,
        keys,
        |v| multi_def_vregs_pre.contains(&v),
        true,
    ) {
        let copy_i64_row = environment
            .constraint(keys.copy_i64)
            .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
        let copy_128 = packed_keys.copy_128_reg.and_then(|key| {
            environment
                .constraint(key)
                .map(|row| (key, row, vec128_class))
        });
        let copy_256 = keys.packed_copy_256_reg.and_then(|key| {
            environment
                .constraint(key)
                .and_then(|row| row.operands.first().map(|op| (key, row, op.class)))
        });
        let copy_512 = keys.packed_copy_512_reg.and_then(|key| {
            environment.constraint(key).and_then(|row| {
                row.operands
                    .first()
                    .map(|operand| (key, row, operand.class))
            })
        });
        let edge_copy_rows = crate::selected_rewrites::call_inlining::EdgeCopyRows {
            copy_i64_row,
            copy_i64_class: gpr64_class,
            copy_128,
            copy_256,
            copy_512,
        };
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
        crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
        crate::selected_rewrites::call_inlining::fold_edge_transfer_chains(
            function,
            &edge_copy_rows,
        )?;
        crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
        crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
        multi_def_vregs_pre = collect_multi_def_vregs(function);
    }
    let slot_sizes: SlotMap<usize> = function
        .local_storage_slots
        .iter()
        .map(|slot| (slot.id, slot.byte_size as usize))
        .collect();
    let pre_slot_analysis = analyze_non_escaping_slots(function, &slot_sizes, &multi_def_vregs_pre);
    let pre_dce_changed = dce_and_copy_prop(
        function,
        &slot_sizes,
        &pre_slot_analysis.non_escaping_slots,
        &pre_slot_analysis.structural_edge_read_slots,
        |v| multi_def_vregs_pre.contains(&v),
        |_| false,
    );

    let (mut multi_def_vregs, mut slot_analysis) = if pre_dce_changed {
        let multi = collect_multi_def_vregs(function);
        let slots = analyze_non_escaping_slots(function, &slot_sizes, &multi);
        (multi, slots)
    } else {
        (multi_def_vregs_pre, pre_slot_analysis)
    };
    let coalesced_16byte = external_coalescing::coalesce_16byte_vector_copies(
        function,
        environment,
        packed_keys,
        keys.packed_load_256.zip(keys.packed_store_256),
        vec128_class,
        |slot| slot_sizes.get(&slot).copied(),
        |slot| slot_analysis.non_escaping_slots.contains(&slot),
        |vreg| multi_def_vregs.contains(&vreg),
    )?;
    if coalesced_16byte {
        multi_def_vregs = collect_multi_def_vregs(function);
        slot_analysis = analyze_non_escaping_slots(function, &slot_sizes, &multi_def_vregs);
    }
    let raw_read_blocks = collect_slot_raw_read_blocks(function, &slot_analysis);

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_value_id = max_used_value_id(function).saturating_add(1).max(1);

    let cfg = analyze_cfg(function, is_call_like_inst);
    let n = function.blocks.len();
    let entry_idx = function.block_index(function.entry_block).unwrap_or(0);

    let mut settled_blocks: FlatSet<usize> = FlatSet::new();
    for settlement in &function.boundary_settlements {
        if let Some(b_idx) = function.block_index(settlement.block) {
            settled_blocks.insert(b_idx);
        }
    }
    let mut obligation_read_insts = InstSet::new();
    let mut obligation_mem_insts = InstSet::new();
    let mut obligation_mem_ids: Vec<SelectedInstructionId> = Vec::new();
    for access in &function.memory_accesses {
        if licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction);
        }
        if external_coalescing::is_obligation_memory_role(&access.role)
            && !obligation_mem_insts.contains(&access.instruction)
        {
            obligation_mem_insts.insert(access.instruction);
            obligation_mem_ids.push(access.instruction);
        }
    }
    let flag_units = environment
        .physical()
        .model()
        .view_named("condition_flags")
        .map_or(&[][..], |view| view.units.as_slice());
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        !flag_units.is_empty() && units.iter().any(|u| flag_units.contains(u))
    };
    let frame_address_clobbers_flags = !flag_units.is_empty()
        && keys
            .frame_address
            .and_then(|key| environment.constraint(key))
            .is_some_and(|row| touches_flags(&row.implicit_defs) || touches_flags(&row.clobbers));
    let alu_clobbers_flags = !flag_units.is_empty()
        && [
            keys.multiply_i64,
            keys.extend_integer_word,
            keys.subtract_i64,
        ]
        .into_iter()
        .filter_map(|key| environment.constraint(key))
        .any(|row| touches_flags(&row.implicit_defs) || touches_flags(&row.clobbers));
    let flags_live_on_entry =
        if !flag_units.is_empty() && (frame_address_clobbers_flags || alu_clobbers_flags) {
            strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units)
        } else {
            vec![false; n]
        };
    let skip_block_promotion = |b_idx: usize| -> bool {
        settled_blocks.contains(&b_idx)
            || ((frame_address_clobbers_flags || alu_clobbers_flags) && flags_live_on_entry[b_idx])
    };

    // Unique-predecessor unconditional `Jump` chains forward their symbolic/pending
    // state directly across blocks without needing `BlockParameter`s (including
    // `Operation` blocks produced by call inlining).
    const NO_INDEX: u32 = u32::MAX;
    let mut linear_forward_target: Vec<u32> = vec![NO_INDEX; n];
    let mut has_linear_pred = vec![false; n];
    for p in 0..n {
        if !cfg.reachable[p] || skip_block_promotion(p) {
            continue;
        }
        if matches!(
            function.blocks[p].terminator,
            SelectedTerminator::Jump { .. }
        ) && cfg.succs(p).len() == 1
        {
            let s = cfg.succs(p)[0].1;
            let edge = &terminator_successors(&function.blocks[p].terminator)[0];
            let structural_ok = edge.structural_case.is_none()
                && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                    || edge.structural_bindings.iter().all(|sb| {
                        matches!(
                            sb.transport,
                            selected_instructions::SelectedStructuralTransport::Unused
                        )
                    }));
            if cfg.reachable[s]
                && s != entry_idx
                && s != p
                && !skip_block_promotion(s)
                && cfg.incoming_edges(s).len() == 1
                && structural_ok
                && let Ok(s_u32) = u32::try_from(s)
                && s_u32 != NO_INDEX
            {
                linear_forward_target[p] = s_u32;
                has_linear_pred[s] = true;
            }
        }
    }

    let (chunks, chunk_live_in) = if n == 0 || (n == 1 && cfg.succs(0).is_empty()) {
        (Vec::new(), ChunkBitset::empty())
    } else {
        compute_chunk_liveness(function, &slot_sizes, &slot_analysis, packed_keys, &cfg)
    };

    let mut parameter_budget = VectorParameterBudget::new(machine, n);
    let mut new_vregs = Vec::new();
    let mut block_vec_param_offsets: Vec<usize> = Vec::new();
    let mut block_vec_params: Vec<VecBlockParam> = Vec::new();
    if !chunks.is_empty() && packed_keys.copy_128_reg.is_some() {
        block_vec_param_offsets.reserve(n + 1);
        if parameter_budget.per_block > 0 {
            let mut max_existing_param_by_block: Vec<u32> = vec![NO_INDEX; n];
            for r in &function.virtual_registers {
                if let VirtualRegisterOrigin::BlockParameter {
                    block,
                    parameter_index,
                    ..
                } = r.origin
                    && let Some(b_pos) = function.block_index(block)
                {
                    let param_u32 = u32::try_from(parameter_index).unwrap_or(NO_INDEX - 1);
                    let slot_max = &mut max_existing_param_by_block[b_pos];
                    *slot_max = if *slot_max == NO_INDEX {
                        param_u32
                    } else {
                        (*slot_max).max(param_u32)
                    };
                }
            }

            block_vec_param_offsets.push(0);
            for b in 0..n {
                if !cfg.reachable[b]
                    || b == entry_idx
                    || skip_block_promotion(b)
                    || has_linear_pred[b]
                    || cfg.incoming_edges(b).is_empty()
                    || cfg.in_call_cycle[b]
                {
                    block_vec_param_offsets.push(block_vec_params.len());
                    continue;
                }
                if !matches!(function.blocks[b].origin, SelectedBlockOrigin::Source(_)) {
                    block_vec_param_offsets.push(block_vec_params.len());
                    continue;
                }
                let source_block = function.blocks[b].source_block();
                let mut base_len: Option<usize> = None;
                let mut edges_ok = true;
                for &(p, edge_ord) in cfg.incoming_edges(b) {
                    if skip_block_promotion(p) {
                        edges_ok = false;
                        break;
                    }
                    let succs = terminator_successors(&function.blocks[p].terminator);
                    let Some(edge) = succs.get(edge_ord) else {
                        edges_ok = false;
                        break;
                    };
                    let structural_ok = edge.structural_case.is_none()
                        && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                            || edge.structural_bindings.iter().all(|sb| {
                                matches!(
                                    sb.transport,
                                    selected_instructions::SelectedStructuralTransport::Unused
                                )
                            }));
                    if !cfg.reachable[p]
                        || edge.psi_edge.is_none()
                        || matches!(edge.role, SelectedSuccessorRole::CaseDispatchContinuation)
                        || !structural_ok
                    {
                        edges_ok = false;
                        break;
                    }
                    if let Some(prev_len) = base_len {
                        if prev_len != edge.bindings.len() {
                            edges_ok = false;
                            break;
                        }
                    } else {
                        base_len = Some(edge.bindings.len());
                    }
                }
                let Some(base_len) = base_len.filter(|_| edges_ok) else {
                    block_vec_param_offsets.push(block_vec_params.len());
                    continue;
                };
                let max_slot = max_existing_param_by_block[b];
                let existing_params_ok = max_slot == NO_INDEX || (max_slot as usize) < base_len;
                if !existing_params_ok {
                    block_vec_param_offsets.push(block_vec_params.len());
                    continue;
                }

                let written_on_entry = slot_analysis.structural_edge_written_slots.get(&b);
                let mut param_idx = base_len;
                for (ci, &(slot, offset)) in chunks.iter().enumerate() {
                    if !chunk_live_in.contains(b, ci)
                        || written_on_entry.is_some_and(|set| set.contains(&slot))
                    {
                        continue;
                    }
                    if !parameter_budget.reserve(b) {
                        break;
                    }
                    let param_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id = next_vreg_id.saturating_add(1);
                    let param_source_value = alloc_value_id(&mut next_value_id);
                    let position =
                        u32::try_from(param_idx).map_err(|_| StructuralRewriteError::custody())?;
                    new_vregs.push(VirtualRegister {
                        id: param_vreg,
                        scalar_type: packed_vector_scalar_type(),
                        class: vec128_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            source_value: param_source_value,
                            block: function.blocks[b].id,
                            parameter_index: param_idx,
                        },
                        definition_site: Some(ValueDefinitionSite::BlockParameter {
                            block: source_block,
                            position,
                        }),
                        entry_fixed_view: None,
                    });
                    block_vec_params.push(VecBlockParam {
                        slot,
                        offset,
                        param_vreg,
                        param_source_value,
                        parameter_index: param_idx,
                    });
                    param_idx += 1;
                }
                block_vec_param_offsets.push(block_vec_params.len());
            }
            if block_vec_params.is_empty() {
                block_vec_param_offsets.clear();
            }
        }
    }

    let vec_params_for_block = |b_idx: usize| -> &[VecBlockParam] {
        if block_vec_params.is_empty() {
            &[]
        } else {
            &block_vec_params[block_vec_param_offsets[b_idx]..block_vec_param_offsets[b_idx + 1]]
        }
    };

    let mut mem_remap: InstMap<Vec<(bool, SelectedInstructionId)>> = InstMap::new();
    let mut mem_delete: InstSet = InstSet::new();
    let mut folded_ext_load_groups: Vec<FoldedExtLoadGroup> = Vec::new();
    let mut forwarded_state: Vec<Option<SavedBlockCtxState>> = Vec::with_capacity(n);
    forwarded_state.resize_with(n, || None);

    let mut vreg_use_blocks: selected_instructions::scratch::StampMap<usize> =
        selected_instructions::scratch::StampMap::with_capacity(function.virtual_registers.len());
    let mut any_use_vregs: VregSet = VregSet::new();
    let mut non_low8_use_vregs: VregSet = VregSet::new();
    let mut record_vreg_use = |vreg: VirtualRegisterId, b_idx: usize| {
        any_use_vregs.insert(vreg);
        if let Some(prev) = vreg_use_blocks.get_mut(vreg.0) {
            if *prev != b_idx {
                *prev = usize::MAX;
            }
        } else {
            vreg_use_blocks.insert(vreg.0, b_idx);
        }
    };
    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            for (operand_index, op) in inst.operands.iter().enumerate() {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    record_vreg_use(op.virtual_register, b_idx);
                    let reads_low8_only = matches!(
                        (&inst.kind, operand_index),
                        (
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
                                | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
                                | SelectedInstructionKind::PackedToGpr64,
                            0,
                        ) | (SelectedInstructionKind::PackedStore64 { .. }, 1)
                    );
                    if !reads_low8_only {
                        non_low8_use_vregs.insert(op.virtual_register);
                    }
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                record_vreg_use(op.virtual_register, b_idx);
                non_low8_use_vregs.insert(op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) {
                    record_vreg_use(reg, b_idx);
                    non_low8_use_vregs.insert(reg);
                }
            });
        }
    }
    let mut low8_only_vregs = VregSet::new();
    for used_vreg in any_use_vregs {
        if !non_low8_use_vregs.contains(&used_vreg) && !multi_def_vregs.contains(&used_vreg) {
            low8_only_vregs.insert(used_vreg);
        }
    }

    let mut param_place_info: VregMap<ParamPlaceInfo> = VregMap::new();
    if let Some(structural) = function.structural.as_ref() {
        let mut borrowed_view_types: Vec<semantic_vocabulary::StructuralTypeId> = Vec::new();
        for type_decl in &structural.structural_types {
            if matches!(
                type_decl.shape,
                terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                ) | terminal_psi::StructuralTypeShape::ElementView {
                    access: Some(_),
                    ..
                }
            ) {
                borrowed_view_types.push(type_decl.id);
            }
        }
        if !borrowed_view_types.is_sorted() {
            borrowed_view_types.sort_unstable();
        }
        borrowed_view_types.dedup();
        let mut place_info_by_place: FlatMap<semantic_vocabulary::PlaceId, ParamPlaceInfo> =
            FlatMap::new();
        for param in &structural.parameters {
            if borrowed_view_types
                .binary_search(&param.semantic.structural_type)
                .is_err()
            {
                place_info_by_place.insert(
                    param.semantic.place,
                    ParamPlaceInfo {
                        scope: ParamDisjointScope::Function,
                        place: param.semantic.place,
                        is_exclusive: matches!(
                            param.semantic.access,
                            terminal_psi::StructuralAccess::MutableBorrow
                                | terminal_psi::StructuralAccess::Owned
                        ),
                    },
                );
            }
        }
        for &(block_id, ref block_params) in &function.structural_block_parameters {
            for param in block_params.iter() {
                if borrowed_view_types
                    .binary_search(&param.structural_type)
                    .is_err()
                {
                    place_info_by_place.insert(
                        param.place,
                        ParamPlaceInfo {
                            scope: ParamDisjointScope::Block(block_id),
                            place: param.place,
                            is_exclusive: matches!(
                                param.access,
                                terminal_psi::StructuralAccess::MutableBorrow
                                    | terminal_psi::StructuralAccess::Owned
                            ),
                        },
                    );
                }
            }
        }
        for reg in &function.virtual_registers {
            if !multi_def_vregs.contains(&reg.id)
                && let VirtualRegisterOrigin::StructuralParameter { place, .. } = reg.origin
                && let Some(&info) = place_info_by_place.get(&place)
            {
                param_place_info.insert(reg.id, info);
            }
        }
        // Also recognize direct pointer loads from `StructuralParameter` /
        // `StructuralBlockParameter` frame slots (`AbiTransport { place, byte_offset: 0 }`).
        for block in &function.blocks {
            for inst in &block.instructions {
                if let SelectedInstructionKind::Load64Frame {
                    slot:
                        FrameStorageSlotId::Local(
                            LocalStorageSlotId::StructuralParameter { place }
                            | LocalStorageSlotId::StructuralBlockParameter { place, .. },
                        ),
                    byte_offset: 0,
                } = inst.kind
                    && let Some(dst_op) = inst.operands.first()
                    && !multi_def_vregs.contains(&dst_op.virtual_register)
                    && let Some(&info) = place_info_by_place.get(&place)
                {
                    param_place_info.insert(dst_op.virtual_register, info);
                }
            }
        }
        // Also recognize `FrameAddress(Local(StructuralParameter | StructuralBlockParameter), 0)`
        // + `Load64 { byte_offset: 0 }` and `AbiTransport { place, byte_offset: 0 }` vregs
        // whose origin place is a known non-view structural parameter.
        for reg in &function.virtual_registers {
            if !multi_def_vregs.contains(&reg.id)
                && !param_place_info.contains_key(&reg.id)
                && let VirtualRegisterOrigin::AbiTransport {
                    place,
                    byte_offset: 0,
                    ..
                } = reg.origin
                && let Some(&info) = place_info_by_place.get(&place)
            {
                param_place_info.insert(reg.id, info);
            }
        }
    }

    let mut rehomed_origins: Vec<(
        VirtualRegisterId,
        SelectedInstructionId,
        SelectedInstructionId,
        u16,
    )> = Vec::new();
    let mut def_info: selected_instructions::scratch::StampMap<(usize, bool)> =
        selected_instructions::scratch::StampMap::new();
    let mut last_use: selected_instructions::scratch::StampMap<usize> =
        selected_instructions::scratch::StampMap::new();
    let mut fixed_view_vregs = selected_instructions::scratch::StampSet::new();
    let mut fixed_view_vregs_initialized = false;
    let mut block_param_set = selected_instructions::scratch::StampSet::new();
    let mut used_arg_chunk: selected_instructions::scratch::StampMap<(LocalStorageSlotId, u32)> =
        selected_instructions::scratch::StampMap::new();
    let mut resolved_edge_spans: Vec<(usize, usize, usize)> = Vec::new();
    let mut resolved_edge_pairs: Vec<(usize, VirtualRegisterId)> = Vec::new();
    // All fresh blocks see the same unknown bytes until their first write.
    let unknown_bytes = vec![
        SymByte::Unknown;
        slot_analysis
            .non_escaping_slots
            .iter()
            .map(|slot| slot_sizes[slot])
            .max()
            .unwrap_or_default()
    ];
    for &block_idx in &cfg.rpo {
        if skip_block_promotion(block_idx) {
            continue;
        }
        let mut ctx = BlockCtx::new(
            environment,
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
            block_idx,
            &slot_analysis.non_escaping_slots,
            &slot_sizes,
            &unknown_bytes,
            &raw_read_blocks,
            &slot_analysis.structural_edge_read_slots,
            &multi_def_vregs,
            &low8_only_vregs,
            &param_place_info,
            &vreg_use_blocks,
            &obligation_read_insts,
            block_state::FlagClobberPolicy {
                flag_units,
                frame_address_clobbers_flags,
                alu_clobbers_flags,
            },
            &mut next_inst_id,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut folded_ext_load_groups,
            &mut mem_remap,
            &mut mem_delete,
            &mut rehomed_origins,
        );

        if let Some(saved) = forwarded_state[block_idx].take() {
            ctx.restore_state(saved);
        } else {
            for (vreg, &(def_b, slot, offset)) in slot_analysis.ptr_to_slot_global.iter() {
                if def_b != block_idx && cfg.dom.dominates(def_b, block_idx) {
                    ctx.ptr_origin
                        .insert(vreg, PtrOrigin::Local { slot, offset });
                }
            }
            for vp in vec_params_for_block(block_idx) {
                if let Some(bytes) = ctx.slot_bytes.get_mut(&vp.slot) {
                    for i in 0..16usize {
                        bytes[(vp.offset as usize) + i] = SymByte::VecLaneByte {
                            vreg: vp.param_vreg,
                            byte_index: i as u8,
                        };
                    }
                    ctx.pending_vec_writes
                        .entry(vp.slot)
                        .or_default()
                        .push(PendingVecWrite {
                            offset: vp.offset,
                            len: 16,
                            vreg: vp.param_vreg,
                            is_gpr: false,
                        });
                }
            }
        }

        let block = &function.blocks[block_idx];
        let term_inst_pre = terminator_instruction(&block.terminator);
        let flags_live_at_term = touches_flags(&term_inst_pre.implicit_uses)
            || cfg
                .succs(block_idx)
                .iter()
                .any(|&(_, succ_idx)| flags_live_on_entry[succ_idx]);
        let mut out = ctx.promote_block_body(
            block,
            flags_live_at_term,
            machine.x86_features_at_block(block.id),
        )?;

        let target_slot = linear_forward_target[block_idx];
        if target_slot == NO_INDEX {
            let mut epilogue: Vec<SelectedInstruction> = Vec::new();
            // 1. Resolve incoming `VECTOR128` BlockParameter arguments for every promoted successor,
            //    reusing per `(slot, offset)` so multi-edge terminators share one resolved value.
            resolved_edge_spans.clear();
            resolved_edge_pairs.clear();
            if !block_vec_params.is_empty() {
                let mut resolved_chunks: FlatMap<(LocalStorageSlotId, u32), VirtualRegisterId> =
                    FlatMap::new();
                for &(edge_ord, succ_idx) in cfg.succs(block_idx) {
                    let param_start = block_vec_param_offsets[succ_idx];
                    let param_end = block_vec_param_offsets[succ_idx + 1];
                    if param_start == param_end {
                        continue;
                    }
                    let pair_start = resolved_edge_pairs.len();
                    for (offset, vp) in block_vec_params[param_start..param_end].iter().enumerate()
                    {
                        let arg_vreg = if let Some(&existing_vreg) =
                            resolved_chunks.get(&(vp.slot, vp.offset))
                        {
                            existing_vreg
                        } else {
                            let (_, resolved) = ctx.resolve_packed_local_slice(
                                &mut epilogue,
                                vp.slot,
                                vp.offset,
                                16,
                                false,
                                None,
                            )?;
                            resolved_chunks.insert((vp.slot, vp.offset), resolved);
                            resolved
                        };
                        resolved_edge_pairs.push((param_start + offset, arg_vreg));
                    }
                    resolved_edge_spans.push((edge_ord, pair_start, resolved_edge_pairs.len()));
                }
            }

            // 2. Flush only pending writes that may be observed in memory by an unpromoted successor
            //    or `structural_bindings` edge read.
            let pending_slots: Vec<LocalStorageSlotId> = ctx.pending_vec_writes.keys().collect();
            for slot in pending_slots {
                if slot_analysis
                    .structural_edge_read_slots
                    .get(&block_idx)
                    .is_some_and(|set| set.contains(&slot))
                {
                    let size = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                    ctx.flush_pending_overlap(&mut epilogue, slot, 0, size, false)?;
                    continue;
                }
                let entries = ctx
                    .pending_vec_writes
                    .get(&slot)
                    .cloned()
                    .unwrap_or_default();
                for entry in entries {
                    let mut needs_flush = false;
                    let mut c_off = (entry.offset / 16) * 16;
                    let entry_end = entry.offset.saturating_add(entry.len);
                    while c_off < entry_end {
                        if let Ok(ci) = chunks.binary_search(&(slot, c_off)) {
                            for &(_, succ_idx) in cfg.succs(block_idx) {
                                if chunk_live_in.contains(succ_idx, ci)
                                    && !vec_params_for_block(succ_idx)
                                        .iter()
                                        .any(|vp| vp.slot == slot && vp.offset == c_off)
                                {
                                    needs_flush = true;
                                    break;
                                }
                            }
                        } else if !cfg.succs(block_idx).is_empty() {
                            needs_flush = true;
                        }
                        if needs_flush {
                            break;
                        }
                        c_off += 16;
                    }
                    if needs_flush {
                        ctx.flush_pending_overlap(
                            &mut epilogue,
                            slot,
                            entry.offset,
                            entry.len,
                            false,
                        )?;
                    }
                }
            }
            ctx.pending_vec_writes.clear();

            // Place block-end resolution and deferred-store flushes before any
            // flag-defining instruction feeding the block terminator (or a
            // successor with live entry flags) so neither `FrameAddress`/frame
            // accesses nor subsequent register-allocator spill reloads fall
            // inside a live condition-flag span.
            if !epilogue.is_empty() {
                let term_inst = terminator_instruction(&block.terminator);
                let flag_def_idx = if !flags_live_at_term {
                    if term_inst.implicit_uses.is_empty() {
                        None
                    } else {
                        out.iter().rposition(|inst| {
                            inst.implicit_defs
                                .iter()
                                .any(|u| term_inst.implicit_uses.contains(u))
                                && !inst
                                    .implicit_uses
                                    .iter()
                                    .any(|u| term_inst.implicit_uses.contains(u))
                        })
                    }
                } else {
                    out.iter().rposition(|inst| {
                        (touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers))
                            && !touches_flags(&inst.implicit_uses)
                    })
                };
                let can_splice_before_flags = flag_def_idx.is_some_and(|idx| {
                    let epilogue_writes_mem = epilogue.iter().any(|inst| {
                        matches!(
                            inst.kind.effect().memory,
                            selected_instructions::MemoryEffect::Write
                                | selected_instructions::MemoryEffect::CallOrBarrier
                        )
                    });
                    let epilogue_reads_mem = epilogue.iter().any(|inst| {
                        matches!(
                            inst.kind.effect().memory,
                            selected_instructions::MemoryEffect::Read
                                | selected_instructions::MemoryEffect::CallOrBarrier
                        )
                    });
                    let mem_conflict = out[idx..].iter().any(|tail| {
                        let tail_mem = tail.kind.effect().memory;
                        match tail_mem {
                            selected_instructions::MemoryEffect::None => false,
                            selected_instructions::MemoryEffect::Read => epilogue_writes_mem,
                            selected_instructions::MemoryEffect::Write
                            | selected_instructions::MemoryEffect::CallOrBarrier => {
                                epilogue_writes_mem || epilogue_reads_mem
                            }
                        }
                    });
                    let reg_conflict = epilogue.iter().any(|inst| {
                        inst.operands.iter().any(|op| {
                            op.access != RegisterOperandAccess::Def
                                && out[idx..].iter().any(|tail| {
                                    tail.operands.iter().any(|tail_op| {
                                        tail_op.access != RegisterOperandAccess::Use
                                            && tail_op.virtual_register == op.virtual_register
                                    })
                                })
                        })
                    });
                    !mem_conflict && !reg_conflict
                });
                if let (Some(idx), true) = (flag_def_idx, can_splice_before_flags) {
                    out.splice(idx..idx, epilogue);
                } else if let Some(idx) = flag_def_idx
                    && frame_address_clobbers_flags
                {
                    let mut hoisted_frame_addrs = Vec::new();
                    let mut remaining = Vec::with_capacity(epilogue.len());
                    for inst in epilogue {
                        if matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
                            && inst
                                .operands
                                .iter()
                                .all(|op| op.access == RegisterOperandAccess::Def)
                        {
                            hoisted_frame_addrs.push(inst);
                        } else {
                            remaining.push(inst);
                        }
                    }
                    if !hoisted_frame_addrs.is_empty() {
                        out.splice(idx..idx, hoisted_frame_addrs);
                    }
                    out.extend(remaining);
                } else {
                    out.extend(epilogue);
                }
            }

            // 3. Attach edge bindings, inserting `PackedCopy128Reg` when `early_clobber` or
            //    `SameHomeComponents` interference could arise.
            if !resolved_edge_spans.is_empty() {
                def_info.clear();
                last_use.clear();
                if !fixed_view_vregs_initialized {
                    for r in &function.virtual_registers {
                        if r.entry_fixed_view.is_some() {
                            fixed_view_vregs.insert(r.id.0);
                        }
                    }
                    for inst in function.blocks.iter().flat_map(block_instructions) {
                        for op in &inst.operands {
                            if op.fixed_view.is_some() {
                                fixed_view_vregs.insert(op.virtual_register.0);
                            }
                        }
                    }
                    fixed_view_vregs_initialized = true;
                }
                for (inst_idx, inst) in out.iter().enumerate() {
                    for op in &inst.operands {
                        if op.fixed_view.is_some() {
                            fixed_view_vregs.insert(op.virtual_register.0);
                        }
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            def_info.insert(op.virtual_register.0, (inst_idx, op.early_clobber));
                        }
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            last_use.insert(op.virtual_register.0, inst_idx);
                        }
                    }
                }
                let copy_key = packed_keys.copy_128_reg;
                let current_block_params = vec_params_for_block(block_idx);
                block_param_set.clear();
                for p in current_block_params {
                    block_param_set.insert(p.param_vreg.0);
                }

                // Group successor parameter vregs by `(slot, offset)` across all outgoing edges
                // so a multi-successor block emits at most one `PackedCopy128Reg` per chunk.
                // Emitting separate copies per edge would make both copies live at the terminator
                // and interfere whenever the two successors later merge into the same home.
                let mut chunk_succ_params: FlatMap<
                    (LocalStorageSlotId, u32),
                    Vec<VirtualRegisterId>,
                > = FlatMap::new();
                for &(_, pair_start, pair_end) in &resolved_edge_spans {
                    for &(vp_index, _) in &resolved_edge_pairs[pair_start..pair_end] {
                        let vp = &block_vec_params[vp_index];
                        chunk_succ_params
                            .entry((vp.slot, vp.offset))
                            .or_default()
                            .push(vp.param_vreg);
                    }
                }
                let mut chunk_final_arg: FlatMap<(LocalStorageSlotId, u32), VirtualRegisterId> =
                    FlatMap::new();
                used_arg_chunk.clear();

                for &(edge_ord, pair_start, pair_end) in &resolved_edge_spans {
                    let mut final_bindings = Vec::with_capacity(pair_end - pair_start);
                    for &(vp_index, raw_arg_vreg) in &resolved_edge_pairs[pair_start..pair_end] {
                        let vp = &block_vec_params[vp_index];
                        let chunk_key = (vp.slot, vp.offset);
                        let arg_vreg = if let Some(&chosen) = chunk_final_arg.get(&chunk_key) {
                            chosen
                        } else {
                            let matching_param_in_b = current_block_params
                                .iter()
                                .find(|p| p.slot == vp.slot && p.offset == vp.offset)
                                .map(|p| p.param_vreg);
                            let dup_other_chunk = used_arg_chunk
                                .get(raw_arg_vreg.0)
                                .is_some_and(|&owner| owner != chunk_key);
                            let is_param_mismatch = block_param_set.contains(raw_arg_vreg.0)
                                && Some(raw_arg_vreg) != matching_param_in_b;
                            let succ_params = chunk_succ_params
                                .get(&chunk_key)
                                .map(Vec::as_slice)
                                .unwrap_or(&[]);
                            let is_ec_or_interferes =
                                if let Some(&(def_idx, is_ec)) = def_info.get(raw_arg_vreg.0) {
                                    is_ec
                                        || succ_params.iter().any(|p| {
                                            last_use.get(p.0).is_some_and(|&u| u > def_idx)
                                        })
                                        || matching_param_in_b.is_some_and(|p| {
                                            last_use.get(p.0).is_some_and(|&u| u > def_idx)
                                        })
                                } else {
                                    Some(raw_arg_vreg) != matching_param_in_b
                                        && succ_params.iter().any(|&p| raw_arg_vreg != p)
                                };
                            let unsupported_origin = ctx
                                .added_vregs
                                .iter()
                                .chain(function.virtual_registers.iter())
                                .find(|r| r.id == raw_arg_vreg)
                                .is_some_and(|r| {
                                    !matches!(
                                        r.origin,
                                        VirtualRegisterOrigin::EntryParameter { .. }
                                            | VirtualRegisterOrigin::BlockParameter { .. }
                                            | VirtualRegisterOrigin::InstructionResult { .. }
                                            | VirtualRegisterOrigin::InstructionScratch { .. }
                                    )
                                });
                            let chosen = if dup_other_chunk
                                || is_param_mismatch
                                || is_ec_or_interferes
                                || unsupported_origin
                                || fixed_view_vregs.contains(raw_arg_vreg.0)
                            {
                                let ck = copy_key.ok_or_else(StructuralRewriteError::custody)?;
                                let (_, copied) = ctx.emit_def_inst(
                                    &mut out,
                                    SelectedInstructionKind::PackedCopy128Reg,
                                    ck,
                                    &[raw_arg_vreg],
                                    true,
                                    SelectedInstructionProvenance::default(),
                                )?;
                                copied
                            } else {
                                used_arg_chunk.insert(raw_arg_vreg.0, chunk_key);
                                raw_arg_vreg
                            };
                            chunk_final_arg.insert(chunk_key, chosen);
                            chosen
                        };
                        let arg_sv = ensure_edge_arg_source_value(
                            arg_vreg,
                            ctx.added_vregs,
                            &mut function.virtual_registers,
                            &mut next_value_id,
                        )
                        .ok_or_else(StructuralRewriteError::custody)?;
                        final_bindings.push((vp, arg_vreg, arg_sv));
                    }
                    let succ_edge = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[block_idx].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                    .ok_or_else(StructuralRewriteError::custody)?;
                    for (vp, arg_vreg, arg_sv) in final_bindings {
                        debug_assert_eq!(succ_edge.bindings.len(), vp.parameter_index);
                        succ_edge.bindings.push(SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: arg_sv,
                                parameter: vp.param_source_value,
                                scalar_type: packed_vector_scalar_type(),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: arg_vreg,
                                parameter: vp.param_vreg,
                            },
                        });
                    }
                }
            }
        }

        // Both coalescers query remapped obligations. Avoid scanning the
        // function's obligation list when neither can rewrite this block.
        if !ctx.ext_store_info.is_empty()
            || out.iter().any(|instruction| {
                external_coalescing::packed_copy_destination(&instruction.kind).is_some()
            })
        {
            let mut remapped_obligation_mem = InstSet::new();
            for &orig in &obligation_mem_ids {
                if let Some(targets) = ctx.mem_remap.get(&orig) {
                    for &(_, new_id) in targets {
                        remapped_obligation_mem.insert(new_id);
                    }
                }
            }
            let is_obligation_mem = |id: SelectedInstructionId| -> bool {
                !obligation_mem_ids.is_empty()
                    && (obligation_mem_insts.contains(&id) || remapped_obligation_mem.contains(&id))
            };
            coalesce_external_stores(
                &mut out,
                |id| (!is_obligation_mem(id)).then(|| ctx.ext_store_info.get(&id).copied())?,
                environment,
                packed_keys,
                vec128_class,
                |slot| slot_analysis.non_escaping_slots.contains(&slot),
                ctx.ptr_origin.iter().map(|(v, &orig)| (v, orig)),
                |vreg| multi_def_vregs.contains(&vreg),
                ctx.next_inst_id,
                ctx.next_vreg_id,
                ctx.added_vregs,
                |deleted, old_last, coalesced_id| {
                    ctx.mem_delete.extend(deleted.iter().copied());
                    let mut updated_existing = false;
                    for targets in ctx.mem_remap.values_mut() {
                        for (target_is_read, id) in targets.iter_mut() {
                            if !*target_is_read && *id == old_last {
                                *id = coalesced_id;
                                updated_existing = true;
                            }
                        }
                    }
                    if !updated_existing {
                        ctx.mem_remap
                            .entry(old_last)
                            .or_default()
                            .push((false, coalesced_id));
                    }
                },
            )?;
            coalesce_packed_dest_copies(
                &mut out,
                block_idx,
                &function.blocks,
                |vreg| multi_def_vregs.contains(&vreg),
                is_obligation_mem,
                |old_id, packed_id, rewrite_chain| {
                    if rewrite_chain {
                        for targets in ctx.mem_remap.values_mut() {
                            for (is_read, target_id) in targets.iter_mut() {
                                if !*is_read && *target_id == old_id {
                                    *target_id = packed_id;
                                }
                            }
                        }
                    }
                    ctx.mem_remap
                        .entry(old_id)
                        .or_default()
                        .push((false, packed_id));
                },
                |old_id| {
                    ctx.mem_delete.insert(old_id);
                },
            );
        }
        if target_slot != NO_INDEX {
            forwarded_state[target_slot as usize] = Some(ctx.into_forwarded_state());
        }
        function.blocks[block_idx].instructions = out;
    }

    function.virtual_registers.extend(new_vregs);
    block_state::rehome_promoted_origins(&mut function.virtual_registers, rehomed_origins);

    let scalar_floats_ran = scalar_float_promotion::promote_scalar_floats(
        function,
        environment,
        keys,
        packed_keys,
        vec128_class,
        |slot| slot_analysis.non_escaping_slots.contains(&slot),
        |vreg| multi_def_vregs.contains(&vreg),
        &mut next_inst_id,
        &mut next_vreg_id,
        &mut next_value_id,
        &mut parameter_budget,
        &mut folded_ext_load_groups,
    );

    let (wide8_ran, wide_non_escaping, wide_edge_reads) =
        vec256_promotion::promote_wide_vectors::<8>(
            function,
            environment,
            keys,
            &slot_sizes,
            &multi_def_vregs,
            &mut next_inst_id,
            &mut next_vreg_id,
            &mut next_value_id,
            &mut parameter_budget,
            &mut mem_delete,
        )?;
    let (wide4_ran, vec256_non_escaping, vec256_edge_reads) =
        vec256_promotion::promote_wide_vectors::<4>(
            function,
            environment,
            keys,
            &slot_sizes,
            &multi_def_vregs,
            &mut next_inst_id,
            &mut next_vreg_id,
            &mut next_value_id,
            &mut parameter_budget,
            &mut mem_delete,
        )?;

    let mut all_non_escaping = slot_analysis.non_escaping_slots.clone();
    all_non_escaping.extend(vec256_non_escaping);
    all_non_escaping.extend(wide_non_escaping);
    let split_forwarded_slots = cleanup::forward_split_store32_to_load64(
        function,
        environment,
        keys,
        packed_keys,
        vec128_class,
        gpr64_class,
        |v| multi_def_vregs.contains(&v),
        &mut next_inst_id,
        &mut next_vreg_id,
        |id| {
            mem_delete.insert(id);
        },
    );
    let split_forwarded_any = !split_forwarded_slots.is_empty();
    all_non_escaping.extend(split_forwarded_slots);
    let mut all_edge_reads = slot_analysis.structural_edge_read_slots.clone();
    for (b_idx, slot) in vec256_edge_reads.into_iter().chain(wide_edge_reads) {
        all_edge_reads.entry(b_idx).or_default().insert(slot);
    }

    let mut folded_ext_load_ids = InstSet::new();
    folded_ext_load_ids.extend(
        folded_ext_load_groups
            .iter()
            .flat_map(|g| g.old_ids.into_iter().flatten()),
    );

    // Fixpoint CopyI64/PackedCopy256Reg alias propagation, pure DCE, and cross-block dead local-store elision.
    // Skip when nothing since the pre-promotion DCE could have changed the function or its non-escaping slot sets.
    let needs_post_promotion_dce = has_packed_op
        || !slot_analysis.non_escaping_slots.is_empty()
        || coalesced_16byte
        || scalar_floats_ran
        || wide8_ran
        || wide4_ran
        || split_forwarded_any
        || !mem_remap.is_empty()
        || !mem_delete.is_empty()
        || !folded_ext_load_groups.is_empty();
    if needs_post_promotion_dce {
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &all_non_escaping,
            &all_edge_reads,
            |v| multi_def_vregs.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
    }

    // Hoist loop-invariant constants, bit-transfers, and immutable vector/scalar loads
    // out of call-free natural loops.
    machine.refresh(function);
    if licm::hoist_with_machine(
        machine,
        function,
        environment,
        vec128_class,
        |slot| slot_sizes.get(&slot).copied().unwrap_or(0),
        |vreg| multi_def_vregs.contains(&vreg),
    ) {
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &all_non_escaping,
            &all_edge_reads,
            |v| multi_def_vregs.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
    }

    // Fuse packed register operations after eliminating dead local stores,
    // so promoted definitions have accurate single-use counts.
    if cleanup::fuse_packed_reg_ops(function, environment, packed_keys, |v| {
        multi_def_vregs.contains(&v)
    }) {
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &all_non_escaping,
            &all_edge_reads,
            |v| multi_def_vregs.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
    }

    let post_multi_def = collect_multi_def_vregs(function);
    cleanup::split_x86_tbl_u8x16(
        function,
        environment,
        keys,
        publication,
        vec128_class,
        |v| post_multi_def.contains(&v),
        (
            &mut next_inst_id,
            &mut next_vreg_id,
            &mut folded_ext_load_ids,
        ),
    );
    cleanup::elide_x86_mul_high_round_scale_clamp(function, environment, keys, publication, |v| {
        post_multi_def.contains(&v)
    });
    cleanup::fold_scalar_immediates(function, environment, keys, |v| post_multi_def.contains(&v));
    cleanup::fold_boolean_branches(function, environment, |v| post_multi_def.contains(&v));
    cleanup::fold_constant_branches(
        function,
        environment,
        keys,
        |v| post_multi_def.contains(&v),
        true,
    );
    dce_and_copy_prop(
        function,
        &slot_sizes,
        &all_non_escaping,
        &all_edge_reads,
        |v| post_multi_def.contains(&v),
        |id| folded_ext_load_ids.contains(&id),
    );
    if fuse_movemask_bitwise_ops(
        function,
        environment,
        packed_keys,
        vec128_class,
        &post_multi_def,
    ) {
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &all_non_escaping,
            &all_edge_reads,
            |v| post_multi_def.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
    }

    // Map any deleted external Load64 halves onto their replacement PackedLoad* instruction.
    if !folded_ext_load_groups.is_empty() {
        let mut surviving_insts = InstSet::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                surviving_insts.insert(inst.id);
            }
            surviving_insts.insert(terminator_instruction(&block.terminator).id);
        }
        let mut remapped_replacements = InstSet::new();
        for group in &folded_ext_load_groups {
            if !surviving_insts.contains(&group.replacement_id) {
                continue;
            }
            for old_id in group.old_ids.into_iter().flatten() {
                if surviving_insts.contains(&old_id)
                    || mem_remap.contains_key(&old_id)
                    || mem_delete.contains(&old_id)
                {
                    continue;
                }
                if remapped_replacements.insert(group.replacement_id) {
                    mem_remap
                        .entry(old_id)
                        .or_default()
                        .push((true, group.replacement_id));
                } else {
                    mem_delete.insert(old_id);
                }
            }
        }
    }

    // Reconcile memory_accesses after rewrites/deletions before contraction/renumbering.
    reconcile_memory_accesses_with(
        function,
        |id| mem_remap.get(&id).map(Vec::as_slice),
        |id| mem_delete.contains(&id),
    );
    prune_dead_metadata(function);
    renumber_function(function);

    // Contract empty EdgeTransfer/Jump blocks left by vector promotion and merge
    // single-predecessor jump chains, then run one final boolean/DCE cleanup.
    let copy_i64_row = environment
        .constraint(keys.copy_i64)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
    let copy_128 = packed_keys.copy_128_reg.and_then(|key| {
        environment
            .constraint(key)
            .map(|row| (key, row, vec128_class))
    });
    let copy_256 = keys.packed_copy_256_reg.and_then(|key| {
        environment
            .constraint(key)
            .and_then(|row| row.operands.first().map(|op| (key, row, op.class)))
    });
    let copy_512 = keys.packed_copy_512_reg.and_then(|key| {
        environment.constraint(key).and_then(|row| {
            row.operands
                .first()
                .map(|operand| (key, row, operand.class))
        })
    });
    let edge_copy_rows = crate::selected_rewrites::call_inlining::EdgeCopyRows {
        copy_i64_row,
        copy_i64_class: gpr64_class,
        copy_128,
        copy_256,
        copy_512,
    };
    let blocks_before = function.blocks.len();
    let threaded = crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
    crate::selected_rewrites::call_inlining::fold_edge_transfer_chains(function, &edge_copy_rows)?;
    crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
    let threaded_after =
        crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
    if threaded || threaded_after || function.blocks.len() != blocks_before {
        let post_contract_multi_def = collect_multi_def_vregs(function);
        cleanup::fold_scalar_immediates(function, environment, keys, |v| {
            post_contract_multi_def.contains(&v)
        });
        cleanup::fold_boolean_branches(function, environment, |v| {
            post_contract_multi_def.contains(&v)
        });
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &all_non_escaping,
            &all_edge_reads,
            |v| post_contract_multi_def.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
        cleanup::fold_scalar_immediates(function, environment, keys, |v| {
            post_contract_multi_def.contains(&v)
        });
        if cleanup::fold_boolean_branches(function, environment, |v| {
            post_contract_multi_def.contains(&v)
        }) | cleanup::fold_constant_branches(
            function,
            environment,
            keys,
            |v| post_contract_multi_def.contains(&v),
            true,
        ) {
            dce_and_copy_prop(
                function,
                &slot_sizes,
                &all_non_escaping,
                &all_edge_reads,
                |v| post_contract_multi_def.contains(&v),
                |id| folded_ext_load_ids.contains(&id),
            );
        }
        crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
        crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    } else {
        let post_contract_multi_def = collect_multi_def_vregs(function);
        if cleanup::fold_constant_branches(
            function,
            environment,
            keys,
            |v| post_contract_multi_def.contains(&v),
            true,
        ) {
            dce_and_copy_prop(
                function,
                &slot_sizes,
                &all_non_escaping,
                &all_edge_reads,
                |v| post_contract_multi_def.contains(&v),
                |id| folded_ext_load_ids.contains(&id),
            );
            crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
            crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
        }
    }

    // Fully unroll tiny constant-bound counted loops (`N = 2..8`) before
    // if-conversion and addressing-mode folding so constant induction indices
    // expose immediate-offset loads/stores and load/store pairing.
    if loop_unroll::unroll_tiny_constant_loops(function, environment, keys, gpr64_class) {
        let post_unroll_multi_def = collect_multi_def_vregs(function);
        let post_unroll_slots =
            analyze_non_escaping_slots(function, &slot_sizes, &post_unroll_multi_def);
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &post_unroll_slots.non_escaping_slots,
            &post_unroll_slots.structural_edge_read_slots,
            |v| post_unroll_multi_def.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // If-convert simple side-effect-free scalar diamonds/triangles to `SelectI64`
    // (AArch64 `csel`), collapsing chains up to 6 levels deep, then fold
    // `cset`/`SelectI64` + `cmp #0/#1` + `csel` flag reuse and `ccmp` chains
    // across fused blocks.
    let mut if_converted_any = false;
    for _ in 0..6 {
        if !if_convert::if_convert_diamonds_with_publication(
            function,
            environment,
            keys,
            gpr64_class,
            publication,
        ) {
            break;
        }
        if_converted_any = true;
        prune_dead_metadata(function);
        crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
        crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
    }
    if if_convert::fold_select_flag_reuse(function, environment, keys) {
        if_converted_any = true;
    }
    if ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
        if_converted_any = true;
        if_convert::fold_select_flag_reuse(function, environment, keys);
    }
    if if_converted_any {
        let post_if_multi_def = collect_multi_def_vregs(function);
        let post_if_slots = analyze_non_escaping_slots(function, &slot_sizes, &post_if_multi_def);
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &post_if_slots.non_escaping_slots,
            &post_if_slots.structural_edge_read_slots,
            |v| post_if_multi_def.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // Fold FrameAddress, AddressOffset, and scaled-index address arithmetic
    // directly into target Load/Store addressing modes, then fuse single-use
    // x86-64 Load64/Load8 into memory-operand compare/add forms, then DCE the
    // dead address producers.
    let post_addr_multi_def = collect_multi_def_vregs(function);
    let folded_addr = address_mode_fold::fold_load_store_addressing_modes(
        function,
        environment,
        keys,
        gpr64_class,
        |v| post_addr_multi_def.contains(&v),
    ) | address_cse::split_aarch64_large_address_offsets(function, environment);
    let mut post_addr_mem_remap: InstMap<Vec<(bool, SelectedInstructionId)>> = InstMap::new();
    let post_mem_multi_def = collect_multi_def_vregs(function);
    let folded_mem_alu = address_mode_fold::fold_x86_scalar_memory_alu_operands(
        function,
        environment,
        keys,
        |v| post_mem_multi_def.contains(&v),
        |load_id, consumer_id| {
            post_addr_mem_remap.insert(load_id, vec![(true, consumer_id)]);
        },
    );
    let remapped = original_parameters
        .as_deref()
        .and_then(|before| proved_value_ranges?.remap_parameters(before, function));
    // Diamond conversion changes the CFG and invalidates block proofs.
    machine.refresh(function);
    let model = crate::aegraph::dp_extract::TargetCostModel::for_target(environment.target());
    let strength_reduced =
        crate::aegraph::optimize_function_aegraph_with_model(
            function,
            environment,
            keys,
            gpr64_class,
            proved_value_ranges
                .and_then(|ranges| ranges.with_remapped_parameters(remapped.as_ref())),
            &model,
            machine,
        ) | strength_reduce::strength_reduce_constant_multiplies(
            function,
            environment,
            keys,
            gpr64_class,
        ) | strength_reduce::fuse_shifted_alu_and_adds(function, environment, keys, gpr64_class)
            | strength_reduce::fold_range_checks(function, environment, keys, gpr64_class);
    let cse_addr = address_cse::cse_same_block_address_offsets_and_immediates(function);
    let mut post_fold = folded_addr | folded_mem_alu | strength_reduced | cse_addr;
    if cse_addr || strength_reduced {
        let post_cse_multi_def = collect_multi_def_vregs(function);
        post_fold |= address_mode_fold::fold_load_store_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            |v| post_cse_multi_def.contains(&v),
        );
    }
    for (old_id, entry) in
        cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, keys)
    {
        post_addr_mem_remap.entry(old_id).or_default().push(entry);
        post_fold = true;
    }
    let pre_ext_multi_def = collect_multi_def_vregs(function);
    let elided_ext = cleanup_passes::fold_known_widths(
        function,
        environment,
        keys,
        |v| pre_ext_multi_def.contains(&v),
        proved_value_ranges,
        fold_rotates,
    );
    post_fold |= elided_ext;
    if post_fold {
        let post_fold_multi_def = if elided_ext {
            collect_multi_def_vregs(function)
        } else {
            pre_ext_multi_def
        };
        let empty_non_escaping = FlatSet::new();
        let empty_edge_reads = FlatMap::new();
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &empty_non_escaping,
            &empty_edge_reads,
            |v| post_fold_multi_def.contains(&v),
            |id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(
            function,
            |id| post_addr_mem_remap.get(&id).map(Vec::as_slice),
            |_| false,
        );
        prune_dead_metadata(function);
        if folded_addr {
            let mut post_addr_if_converted = false;
            for _ in 0..6 {
                if !if_convert::if_convert_diamonds_with_publication(
                    function,
                    environment,
                    keys,
                    gpr64_class,
                    publication,
                ) {
                    break;
                }
                post_addr_if_converted = true;
                prune_dead_metadata(function);
                crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
                crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
            }
            if post_addr_if_converted {
                if_convert::fold_select_flag_reuse(function, environment, keys);
                if ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
                    if_convert::fold_select_flag_reuse(function, environment, keys);
                }
                let post_if_multi_def = collect_multi_def_vregs(function);
                let post_if_slots =
                    analyze_non_escaping_slots(function, &slot_sizes, &post_if_multi_def);
                dce_and_copy_prop(
                    function,
                    &slot_sizes,
                    &post_if_slots.non_escaping_slots,
                    &post_if_slots.structural_edge_read_slots,
                    |v| post_if_multi_def.contains(&v),
                    |id| folded_ext_load_ids.contains(&id),
                );
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
            }
        }
        renumber_function(function);
    }

    // Pair adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into `ldp`/`stp`.
    if byte_store_fusion::fuse(function, environment, keys)
        | pair_memory::pair_aarch64_loads_and_stores(function, environment, keys)
    {
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // Fuse trailing `CompareI64Zero` / `CompareI64Immediate(0)` + `b.eq`/`b.ne`
    // pairs exposed by inlining, immediate folding, and boolean branch folding
    // into single-instruction AArch64 `cbz`/`cbnz`.
    if cleanup::fuse_compare_zero_branches(function, environment, keys) {
        renumber_function(function);
    }
    Ok(())
}

pub(crate) fn fold_constant_branches_in_function(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    preserve_calls: bool,
) -> bool {
    let keys = environment.selected_keys();
    let multi_def = collect_multi_def_vregs(function);
    cleanup::fold_constant_branches(
        function,
        environment,
        &keys,
        |v| multi_def.contains(&v),
        preserve_calls,
    )
}

fn run_baseline_dce(function: &mut SelectedFunction) {
    let slot_sizes: SlotMap<usize> = function
        .local_storage_slots
        .iter()
        .map(|s| (s.id, s.byte_size as usize))
        .collect();
    let empty_non_escaping = FlatSet::new();
    let empty_edge_reads = FlatMap::new();
    let post_multi_def = collect_multi_def_vregs(function);
    cleanup::dce_and_copy_prop_with_policy(
        function,
        &slot_sizes,
        &empty_non_escaping,
        &empty_edge_reads,
        |v| post_multi_def.contains(&v),
        |_| false,
        false,
    );
}

pub(crate) fn normalize_baseline_addressing(
    program: &mut selected_instructions::SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &optimization_core::OptimizationSelections,
) -> Result<(), StructuralRewriteError> {
    if !selections.contains(optimization_core::Optimization::SelectedScalarCleanup) {
        return Ok(());
    }
    if !matches!(
        environment.physical().model().architecture,
        target::Architecture::X86_64 | target::Architecture::Aarch64
    ) {
        return Ok(());
    }
    // When SelectedPackedVectorPromotion is selected, keep canonical
    // FrameAddress + Load/Store forms intact for SelectedAcyclicCallInlining,
    // local-slot scalar replacement, vector promotion, and dead local-store
    // elimination; promote_function folds addressing modes at the end of the
    // pass after all slot-level rewrites finish.
    if selections.contains(optimization_core::Optimization::SelectedPackedVectorPromotion) {
        return Ok(());
    }
    let keys = environment.selected_keys();
    let Some(gpr64_class) = environment
        .constraint(keys.materialize_i64)
        .and_then(|row| row.operands.first())
        .map(|op| op.class)
    else {
        return Ok(());
    };
    let normalize_scalar = selections.as_slice().iter().all(|rule| {
        matches!(
            rule,
            optimization_core::Optimization::SelectedScalarCleanup
                | optimization_core::Optimization::SelectedReductionReassociation
                | optimization_core::Optimization::SelectedPressureAwareScheduling
                | optimization_core::Optimization::AdvancedSpillRecovery
                | optimization_core::Optimization::RematerializationAlternatives
                | optimization_core::Optimization::SimultaneousObstructionCoverage
                | optimization_core::Optimization::SelectedBoundedExactExtraction
                | optimization_core::Optimization::SelectedPlacementRevisiting
                | optimization_core::Optimization::SelectedExtendedSearchBudget
                | optimization_core::Optimization::SelectedRegionLookback
        )
    });
    let allow_address_offset_fold =
        !selections.contains(optimization_core::Optimization::SelectedAddressOffsetFold);
    let contracts = std::sync::Arc::clone(&program.plan.contracts);
    let mut functions: Vec<SelectedFunction> = program.plan.functions.iter().cloned().collect();
    let mut any_changed = false;
    for function in &mut functions {
        if is_checked_assembly_function(Some(&contracts), function.machine) {
            continue;
        }
        let proved_value_ranges =
            crate::aegraph::EntryRanges::for_machine(&contracts, function.machine);
        let mut changed = false;
        let multi_def = collect_multi_def_vregs(function);
        if address_mode_fold::fold_load_store_addressing_modes_with_policy(
            function,
            environment,
            &keys,
            gpr64_class,
            |v| multi_def.contains(&v),
            allow_address_offset_fold,
        ) {
            changed = true;
        }
        if allow_address_offset_fold
            && address_cse::split_aarch64_large_address_offsets(function, environment)
        {
            changed = true;
        }
        let mut mem_remap: InstMap<Vec<(bool, SelectedInstructionId)>> = InstMap::new();
        let post_addr_multi_def = collect_multi_def_vregs(function);
        if address_mode_fold::fold_x86_scalar_memory_alu_operands(
            function,
            environment,
            &keys,
            |v| post_addr_multi_def.contains(&v),
            |load_id, consumer_id| {
                mem_remap.insert(load_id, vec![(true, consumer_id)]);
            },
        ) {
            changed = true;
        }
        for (old_id, entry) in
            cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, &keys)
        {
            mem_remap.entry(old_id).or_default().push(entry);
            changed = true;
        }
        if changed {
            any_changed = true;
            run_baseline_dce(function);
            reconcile_memory_accesses_with(
                function,
                |id| mem_remap.get(&id).map(Vec::as_slice),
                |_| false,
            );
            prune_dead_metadata(function);
            renumber_function(function);
        }
        if normalize_scalar {
            let mut if_converted = false;
            for _ in 0..4 {
                // Both addressing cleanup and an earlier conversion can
                // invalidate the selector's register and block numbers.
                let ranges = proved_value_ranges
                    .filter(|_| !changed && !if_converted)
                    .and_then(crate::aegraph::EntryRanges::selected);
                if !if_convert::if_convert_diamonds_with_evidence(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                    ranges,
                    // The baseline addressing path carries no publication facts.
                    None,
                ) {
                    break;
                }
                if_converted = true;
                prune_dead_metadata(function);
                crate::selected_rewrites::call_inlining::thread_trivial_jump_blocks(function);
                crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(function);
            }
            if if_converted {
                if_convert::fold_select_flag_reuse(function, environment, &keys);
                if ccmp::fold_select_chains_to_ccmp(function, environment, &keys) {
                    if_convert::fold_select_flag_reuse(function, environment, &keys);
                }
                run_baseline_dce(function);
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
                cleanup::fuse_compare_zero_branches(function, environment, &keys);
                renumber_function(function);
                any_changed = true;
            }
            if loop_unroll::unroll_tiny_constant_loops(function, environment, &keys, gpr64_class) {
                run_baseline_dce(function);
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
                renumber_function(function);
                any_changed = true;
            }
            let strength_reduced =
                strength_reduce::strength_reduce_constant_multiplies(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                ) | strength_reduce::fuse_shifted_alu_and_adds(
                    function,
                    environment,
                    &keys,
                    gpr64_class,
                ) | strength_reduce::fold_range_checks(function, environment, &keys, gpr64_class);
            if strength_reduced {
                run_baseline_dce(function);
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
                renumber_function(function);
                any_changed = true;
            }
            if address_cse::cse_same_block_address_offsets_and_immediates(function) {
                prune_dead_metadata(function);
                renumber_function(function);
                any_changed = true;
            }
            let ext_multi_def = collect_multi_def_vregs(function);
            if licm::hoist_scalar_bits(function, environment, |register| {
                ext_multi_def.contains(&register)
            }) {
                renumber_function(function);
                any_changed = true;
            }
            if cleanup::eliminate_redundant_extensions(
                function,
                environment,
                &keys,
                |v| ext_multi_def.contains(&v),
                proved_value_ranges,
            ) {
                run_baseline_dce(function);
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
                renumber_function(function);
                any_changed = true;
            }
        }
        if byte_store_fusion::fuse(function, environment, &keys)
            | pair_memory::pair_aarch64_loads_and_stores(function, environment, &keys)
        {
            prune_dead_metadata(function);
            renumber_function(function);
            any_changed = true;
        }
    }
    if !any_changed {
        return Ok(());
    }
    program.plan = std::sync::Arc::new(crate::rewritten_plan(&program.plan, functions));
    Ok(())
}

fn needs_vzeroupper_before_inst(kind: &SelectedInstructionKind) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        // Internal direct Omega-to-Omega calls stay in VEX-encoded code; indirect
        // Callable calls and foreign/hosted boundaries require upper YMM zeroing.
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine().is_none(),
        SelectedInstructionKind::NormalizedForeignCall { .. }
        | SelectedInstructionKind::HostedWriteByteI32 { .. } => true,
        _ => false,
    }
}

fn direct_call_target(kind: &SelectedInstructionKind) -> Option<semantic_vocabulary::MachineId> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match *kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine(),
        _ => None,
    }
}

fn is_indirect_callable_call(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::CallAggregate {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::InvokeNoNormal {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        } | SelectedInstructionKind::TailCall {
            target: selected_instructions::SelectedCallTarget::Callable { .. }
        }
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UpperYmmState {
    Clean,
    Dirty,
    Mixed,
}

impl UpperYmmState {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Clean, Self::Clean) => Self::Clean,
            (Self::Dirty, Self::Dirty) => Self::Dirty,
            _ => Self::Mixed,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum VZeroUpperVerificationError {
    VZeroUpperOnNonAvxPath {
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
        avx_proven: bool,
    },
    DirtyUpperYmmAtCallBoundary {
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
    },
    DirtyUpperYmmAtReturn {
        block: SelectedBlockId,
    },
}

fn terminator_successor_blocks(terminator: &SelectedTerminator) -> [Option<SelectedBlockId>; 2] {
    match terminator {
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor.block), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero.block), Some(when_zero.block)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero.block), Some(when_nonzero.block)],
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => [Some(when_less.block), Some(when_not_less.block)],
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => [Some(when_not_less.block), Some(when_less.block)],
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => [Some(when_less_or_equal.block), Some(when_greater.block)],
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => [Some(when_greater.block), Some(when_less_or_equal.block)],
    }
}

fn terminator_successors_mut(
    terminator: &mut SelectedTerminator,
) -> [Option<&mut selected_instructions::SelectedSuccessor>; 2] {
    match terminator {
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => [None, None],
        SelectedTerminator::Jump { successor, .. } => [Some(successor), None],
        SelectedTerminator::ConditionalBranch {
            when_nonzero,
            when_zero,
            ..
        } => [Some(when_nonzero), Some(when_zero)],
        SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } => [Some(when_zero), Some(when_nonzero)],
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } => [Some(when_less), Some(when_not_less)],
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => [Some(when_not_less), Some(when_less)],
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal,
            when_greater,
            ..
        } => [Some(when_less_or_equal), Some(when_greater)],
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => [Some(when_greater), Some(when_less_or_equal)],
    }
}

fn build_vec256_vreg_table(
    function: &SelectedFunction,
    vec256_class: RegisterClassId,
) -> Vec<bool> {
    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|vr| vr.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut table = vec![false; max_vreg];
    for vr in &function.virtual_registers {
        if vr.class == vec256_class {
            table[vr.id.0 as usize] = true;
        }
    }
    table
}

// Low ZMMs alias YMMs. Account for wide code even before physical allocation.
fn wide_vector_operation(kind: SelectedInstructionKind) -> bool {
    use SelectedInstructionKind as Kind;
    matches!(
        kind,
        Kind::VectorZeroBytes
            | Kind::VectorCopyBytes
            | Kind::StreamingCopy
            | Kind::PackedLoad512 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStoreInteger512 { .. }
            | Kind::PackedCopy512Reg
            | Kind::Vpternlogd512 { .. }
            | Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedInsertHigh256Of512Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedAddF32x16
            | Kind::PackedMulF32x16
            | Kind::PackedFmaF32x16
            | Kind::PackedUsdotAddU8I8x64ToI32x16
    )
}

fn instruction_dirties_upper_ymm(
    inst: &SelectedInstruction,
    vec256_vregs: &[bool],
    direct_callee_dirty: &dyn Fn(semantic_vocabulary::MachineId) -> bool,
) -> bool {
    if wide_vector_operation(inst.kind) {
        return true;
    }
    if inst.operands.iter().any(|operand| {
        vec256_vregs
            .get(operand.virtual_register.0 as usize)
            .copied()
            .unwrap_or(false)
    }) {
        return true;
    }
    if let Some(target_machine) = direct_call_target(&inst.kind) {
        return direct_callee_dirty(target_machine);
    }
    false
}

fn build_block_index_map(function: &SelectedFunction) -> Vec<Option<usize>> {
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut map = vec![None; max_block_id];
    for (block_index, block) in function.blocks.iter().enumerate() {
        map[block.id.0 as usize] = Some(block_index);
    }
    map
}

fn compute_upper_ymm_states(
    function: &SelectedFunction,
    entry_state: UpperYmmState,
    vec256_vregs: &[bool],
    direct_callee_dirty: &dyn Fn(semantic_vocabulary::MachineId) -> bool,
) -> (Vec<Option<UpperYmmState>>, Vec<Option<UpperYmmState>>) {
    let block_count = function.blocks.len();
    let block_index_by_id = build_block_index_map(function);
    let mut in_state = vec![None; block_count];
    let mut out_state = vec![None; block_count];
    let Some(entry_index) = block_index_by_id
        .get(function.entry_block.0 as usize)
        .copied()
        .flatten()
    else {
        return (in_state, out_state);
    };
    in_state[entry_index] = Some(entry_state);

    let mut changed = true;
    while changed {
        changed = false;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let Some(mut state) = in_state[block_index] else {
                continue;
            };
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper {
                    state = UpperYmmState::Clean;
                } else if instruction_dirties_upper_ymm(inst, vec256_vregs, direct_callee_dirty) {
                    state = UpperYmmState::Dirty;
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            if instruction_dirties_upper_ymm(term_inst, vec256_vregs, direct_callee_dirty) {
                state = UpperYmmState::Dirty;
            }
            if out_state[block_index] != Some(state) {
                out_state[block_index] = Some(state);
            }
            for successor_block in terminator_successor_blocks(&block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(successor_index) = block_index_by_id
                    .get(successor_block.0 as usize)
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let merged = match in_state[successor_index] {
                    None => state,
                    Some(previous) => previous.join(state),
                };
                if in_state[successor_index] != Some(merged) {
                    in_state[successor_index] = Some(merged);
                    changed = true;
                }
            }
        }
    }
    (in_state, out_state)
}

/// Verifies path-sensitive upper-YMM safety across every reachable CFG path:
/// 1. `VZeroUpper` never executes on a path where AVX/YMM has not already been
///    proven executed (preventing SIGILL on non-AVX paths of multiversioned
///    functions).
/// 2. No foreign/indirect/hosted call boundary or (when `emit_before_return`
///    is true) `Return` terminator is reachable with dirty upper YMM registers.
pub(crate) fn verify_path_sensitive_vzeroupper(
    function: &SelectedFunction,
    entry_state: UpperYmmState,
    vec256_class: RegisterClassId,
    emit_before_return: bool,
    direct_callee_dirty: &dyn Fn(semantic_vocabulary::MachineId) -> bool,
    call_needs_vzeroupper: &dyn Fn(&SelectedInstructionKind) -> bool,
) -> Result<(), VZeroUpperVerificationError> {
    let vec256_vregs = build_vec256_vreg_table(function, vec256_class);
    let block_count = function.blocks.len();
    let block_index_by_id = build_block_index_map(function);
    let Some(entry_index) = block_index_by_id
        .get(function.entry_block.0 as usize)
        .copied()
        .flatten()
    else {
        return Ok(());
    };

    // Track two independent path-sensitive facts per block:
    // - `avx_proven_in` (must-analysis: true iff every path reaching the block
    //   has executed an AVX-256 instruction, so `vzeroupper` cannot SIGILL).
    // - `dirty_in` (may-analysis: true iff some path reaching the block may
    //   still have dirty upper YMM halves).
    let mut avx_proven_in: Vec<Option<bool>> = vec![None; block_count];
    let mut dirty_in: Vec<Option<bool>> = vec![None; block_count];
    avx_proven_in[entry_index] = Some(entry_state == UpperYmmState::Dirty);
    dirty_in[entry_index] = Some(entry_state != UpperYmmState::Clean);

    let mut changed = true;
    while changed {
        changed = false;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let (Some(mut avx_proven), Some(mut dirty)) =
                (avx_proven_in[block_index], dirty_in[block_index])
            else {
                continue;
            };
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper {
                    dirty = false;
                } else if instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty) {
                    avx_proven = true;
                    dirty = true;
                }
            }
            let term_inst = terminator_instruction(&block.terminator);
            if instruction_dirties_upper_ymm(term_inst, &vec256_vregs, direct_callee_dirty) {
                avx_proven = true;
                dirty = true;
            }
            for successor_block in terminator_successor_blocks(&block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(successor_index) = block_index_by_id
                    .get(successor_block.0 as usize)
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let next_avx = match avx_proven_in[successor_index] {
                    None => avx_proven,
                    Some(previous) => previous && avx_proven,
                };
                let next_dirty = match dirty_in[successor_index] {
                    None => dirty,
                    Some(previous) => previous || dirty,
                };
                if avx_proven_in[successor_index] != Some(next_avx) {
                    avx_proven_in[successor_index] = Some(next_avx);
                    changed = true;
                }
                if dirty_in[successor_index] != Some(next_dirty) {
                    dirty_in[successor_index] = Some(next_dirty);
                    changed = true;
                }
            }
        }
    }

    for (block_index, block) in function.blocks.iter().enumerate() {
        let (Some(mut avx_proven), Some(mut dirty)) =
            (avx_proven_in[block_index], dirty_in[block_index])
        else {
            continue;
        };
        for inst in &block.instructions {
            if inst.kind == SelectedInstructionKind::VZeroUpper {
                if !avx_proven {
                    return Err(VZeroUpperVerificationError::VZeroUpperOnNonAvxPath {
                        block: block.id,
                        instruction: inst.id,
                        avx_proven,
                    });
                }
                dirty = false;
            } else if call_needs_vzeroupper(&inst.kind) {
                if dirty {
                    return Err(VZeroUpperVerificationError::DirtyUpperYmmAtCallBoundary {
                        block: block.id,
                        instruction: inst.id,
                    });
                }
            } else if instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty) {
                avx_proven = true;
                dirty = true;
            }
        }
        if emit_before_return
            && matches!(block.terminator, SelectedTerminator::Return { .. })
            && dirty
        {
            return Err(VZeroUpperVerificationError::DirtyUpperYmmAtReturn { block: block.id });
        }
    }
    Ok(())
}

fn insert_module_late_vzeroupper(
    functions: &mut [SelectedFunction],
    facts: &[PromotionFacts],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return;
    }
    let Some(vzeroupper_key) = keys.vzeroupper else {
        return;
    };
    let Some(vzeroupper_row) = environment.constraint(vzeroupper_key) else {
        return;
    };
    let Some(vec256_class) = keys
        .packed_copy_256_reg
        .and_then(|key| environment.constraint(key))
        .and_then(|row| row.operands.first())
        .map(|op| op.class)
    else {
        return;
    };

    let n = functions.len();
    if n == 0 {
        return;
    }

    // 1. Check first whether any function directly dirties upper YMM halves
    //    (via a VECTOR256 vreg or bulk vector byte op) before building any
    //    call graph or machine lookup index.
    let directly_dirty = |function: &SelectedFunction| {
        function
            .virtual_registers
            .iter()
            .any(|register| register.class == vec256_class)
            || function
                .instructions()
                .any(|instruction| wide_vector_operation(instruction.kind))
    };
    let mut may_dirty_ymm: Vec<bool> = if n > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        functions.par_iter().map(directly_dirty).collect()
    } else {
        functions.iter().map(directly_dirty).collect()
    };
    if !may_dirty_ymm.contains(&true) {
        return;
    }

    // Zero-alloc lookup when `functions` is already sorted by `MachineId`.
    let sorted_machines = (!functions.is_sorted_by_key(|func| func.machine)).then(|| {
        let mut index: Vec<(semantic_vocabulary::MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(func_index, func)| (func.machine, func_index))
            .collect();
        index.sort_unstable_by_key(|&(machine, _)| machine);
        index
    });
    let machine_ids: Vec<semantic_vocabulary::MachineId> =
        functions.iter().map(|func| func.machine).collect();
    let lookup_machine = |machine: semantic_vocabulary::MachineId| -> Option<usize> {
        if let Some(index) = sorted_machines.as_deref() {
            index
                .binary_search_by_key(&machine, |&(id, _)| id)
                .ok()
                .map(|pos| index[pos].1)
        } else {
            machine_ids.binary_search(&machine).ok()
        }
    };

    // Flat CSR call graphs (4 Vecs instead of 2*n heap Vecs), extracted in parallel.
    let extract_edges = |func: &SelectedFunction| {
        let mut direct = Vec::new();
        let mut tail = Vec::new();
        let mut indirect = false;
        for block in &func.blocks {
            for inst in &block.instructions {
                if let Some(m) = direct_call_target(&inst.kind)
                    && let Some(callee_idx) = lookup_machine(m)
                {
                    direct.push(callee_idx);
                } else if is_indirect_callable_call(&inst.kind) {
                    indirect = true;
                }
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(m) = direct_call_target(&term.kind)
                && let Some(callee_idx) = lookup_machine(m)
            {
                direct.push(callee_idx);
                if matches!(term.kind, SelectedInstructionKind::TailCall { .. }) {
                    tail.push(callee_idx);
                }
            } else if is_indirect_callable_call(&term.kind) {
                indirect = true;
            }
        }
        (direct, tail, indirect)
    };
    let per_func_edges: Vec<(Vec<usize>, Vec<usize>, bool)> =
        if n > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            functions.par_iter().map(extract_edges).collect()
        } else {
            functions.iter().map(extract_edges).collect()
        };
    let total_direct: usize = per_func_edges.iter().map(|(d, _, _)| d.len()).sum();
    let total_tail: usize = per_func_edges.iter().map(|(_, t, _)| t.len()).sum();
    let mut direct_callee_offsets = Vec::with_capacity(n + 1);
    let mut direct_callee_targets: Vec<usize> = Vec::with_capacity(total_direct);
    let mut tail_callee_offsets = Vec::with_capacity(n + 1);
    let mut tail_callee_targets: Vec<usize> = Vec::with_capacity(total_tail);
    for (i, (direct, tail, indirect)) in per_func_edges.into_iter().enumerate() {
        direct_callee_offsets.push(direct_callee_targets.len());
        tail_callee_offsets.push(tail_callee_targets.len());
        direct_callee_targets.extend(direct);
        tail_callee_targets.extend(tail);
        if indirect {
            may_dirty_ymm[i] = true;
        }
    }
    direct_callee_offsets.push(direct_callee_targets.len());
    tail_callee_offsets.push(tail_callee_targets.len());

    if !direct_callee_targets.is_empty() {
        propagate_dirty_ymm_backward_bfs(
            n,
            &direct_callee_offsets,
            &direct_callee_targets,
            &mut may_dirty_ymm,
        );
    }

    // 2. Compute which functions can return directly to foreign / non-Omega code
    //    (program entry, exported shared-library roots, C callbacks, hardware/asm
    //    entries, and any function tail-called from them). When `contracts` or its
    //    execution roots are absent (standalone unit tests), assume all functions
    //    may return to foreign code.
    debug_assert_eq!(functions.len(), facts.len());
    let mut returns_to_foreign = vec![false; n];
    if let Some(contracts) = contracts
        && let Some(execution) = contracts.execution()
    {
        let mut has_internal_caller = vec![false; n];
        for &callee_idx in &direct_callee_targets {
            has_internal_caller[callee_idx] = true;
        }
        let roots = &execution.callable_invocations().roots;
        for (i, func) in functions.iter().enumerate() {
            let is_root = roots.binary_search(&func.machine).is_ok()
                || func.machine == execution.roots().entry
                || !has_internal_caller[i];
            let is_asm_entry = contracts.function_abi(func.machine).is_some_and(|abi| {
                abi.assembly_hardware_entry.is_some() || abi.assembly_return.is_some()
            });
            let win64_entry = facts[i].external_win64;
            if is_root || is_asm_entry || win64_entry {
                returns_to_foreign[i] = true;
            }
        }
        if !tail_callee_targets.is_empty() {
            propagate_foreign_returns_forward_bfs(
                n,
                &tail_callee_offsets,
                &tail_callee_targets,
                &mut returns_to_foreign,
            );
        }
    } else {
        returns_to_foreign.fill(true);
    }

    // 3. Emit VZeroUpper path-sensitively only on AVX-dirty paths at actual
    //    foreign ABI boundaries, at internal calls to callees that may execute
    //    legacy non-VEX SSE (or transitively enter foreign/legacy code without
    //    an AVX-proven entry), and on dirty predecessor edges entering mixed
    //    merge blocks so non-AVX paths never execute VZeroUpper.
    //
    //    Functions whose entry is AVX-proven emit VEX `vmovups` for Win64
    //    `xmm6..xmm15` prologues/epilogues and have all blocks promoted to
    //    VEX-128 by `x86_vex_promote`, so internal calls between AVX-proven
    //    functions require zero `vzeroupper`s on call or return.
    let entry_avx_proven = selected_instruction_analyses::compute_x86_entry_avx_proven(
        functions,
        contracts,
        Some(vec256_class),
    );
    let mut all_callers_avx_proven = vec![true; n];
    for caller_idx in 0..n {
        if !entry_avx_proven[caller_idx] {
            let start = direct_callee_offsets[caller_idx];
            let end = direct_callee_offsets[caller_idx + 1];
            for &callee_idx in &direct_callee_targets[start..end] {
                all_callers_avx_proven[callee_idx] = false;
            }
        }
    }
    let emit_before_return: Vec<bool> = (0..n)
        .map(|i| returns_to_foreign[i] || !entry_avx_proven[i] || !all_callers_avx_proven[i])
        .collect();

    let gpr_class = environment
        .constraint(keys.copy_i64)
        .and_then(|row| row.operands.first())
        .map(|op| op.class);
    // A non-AVX-proven callee requires Clean upper YMM on entry if it touches
    // non-GPR registers (legacy SSE body or Win64 `movups` prologue/epilogue)
    // or if it (transitively) calls foreign/indirect/legacy-SSE code, because a
    // non-AVX-proven function cannot safely emit `vzeroupper` on its own entry.
    // An AVX-proven callee never requires Clean entry from its caller: its own
    // prologue/body/epilogue is 100% VEX, and if it may enter Dirty it will
    // clean before any foreign/indirect/legacy-SSE call it makes.
    let mut callee_requires_clean_entry: Vec<bool> = (0..n)
        .map(|i| {
            if entry_avx_proven[i] {
                return false;
            }
            let touches_non_gpr = functions[i]
                .virtual_registers
                .iter()
                .any(|vr| gpr_class.is_none_or(|gpr| vr.class != gpr));
            // A Win64 caller of a private machine saves XMM6..15 even
            // when its own body has no vector values. Without an AVX entry
            // proof those prologue stores are legacy SSE instructions.
            let saves_xmm_for_call = facts[i].external_win64
                && functions[i].calls.iter().any(|site| {
                    site.call.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
                });
            if touches_non_gpr || saves_xmm_for_call {
                return true;
            }
            functions[i]
                .instructions()
                .any(|inst| needs_vzeroupper_before_inst(&inst.kind))
        })
        .collect();
    if !direct_callee_targets.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for caller_idx in 0..n {
                if entry_avx_proven[caller_idx] || callee_requires_clean_entry[caller_idx] {
                    continue;
                }
                let start = direct_callee_offsets[caller_idx];
                let end = direct_callee_offsets[caller_idx + 1];
                if direct_callee_targets[start..end]
                    .iter()
                    .any(|&callee_idx| callee_requires_clean_entry[callee_idx])
                {
                    callee_requires_clean_entry[caller_idx] = true;
                    changed = true;
                }
            }
        }
    }

    // Track AVX-proven callees that may be entered with Dirty upper YMM because
    // a Dirty caller skipped VZeroUpper before calling them. Such callees run
    // with `UpperYmmState::Dirty` at entry so any foreign/indirect/legacy-SSE
    // call inside them is cleaned before crossing the boundary.
    let mut may_enter_dirty = vec![false; n];
    if !direct_callee_targets.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for caller_idx in 0..n {
                if !may_dirty_ymm[caller_idx] && !may_enter_dirty[caller_idx] {
                    continue;
                }
                let start = direct_callee_offsets[caller_idx];
                let end = direct_callee_offsets[caller_idx + 1];
                for &callee_idx in &direct_callee_targets[start..end] {
                    if entry_avx_proven[callee_idx]
                        && !callee_requires_clean_entry[callee_idx]
                        && !may_enter_dirty[callee_idx]
                    {
                        may_enter_dirty[callee_idx] = true;
                        changed = true;
                    }
                }
            }
        }
    }

    let direct_callee_dirty = |machine: semantic_vocabulary::MachineId| -> bool {
        lookup_machine(machine)
            .is_some_and(|callee_idx| may_dirty_ymm[callee_idx] && !emit_before_return[callee_idx])
    };
    let call_needs_vzeroupper = |kind: &SelectedInstructionKind| -> bool {
        if needs_vzeroupper_before_inst(kind) {
            return true;
        }
        if let Some(machine) = direct_call_target(kind)
            && let Some(callee_idx) = lookup_machine(machine)
        {
            return callee_requires_clean_entry[callee_idx];
        }
        false
    };
    // All interprocedural facts are frozen. Each worker mutates only
    // its own function, including any edge splits and renumbering.
    let emit = |(index, function): (usize, &mut SelectedFunction)| {
        if !may_dirty_ymm[index] && !may_enter_dirty[index] {
            return;
        }
        let entry_state = if may_enter_dirty[index] {
            UpperYmmState::Dirty
        } else {
            UpperYmmState::Clean
        };
        if insert_late_vzeroupper(
            function,
            entry_state,
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            keys.jump,
            emit_before_return[index],
            &direct_callee_dirty,
            &call_needs_vzeroupper,
        ) {
            renumber_function(function);
        }
        debug_assert_eq!(
            verify_path_sensitive_vzeroupper(
                function,
                entry_state,
                vec256_class,
                emit_before_return[index],
                &direct_callee_dirty,
                &call_needs_vzeroupper,
            ),
            Ok(()),
            "path-sensitive VZeroUpper invariant violated in function {:?}",
            function.machine
        );
    };
    if n > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        functions.par_iter_mut().enumerate().for_each(emit);
    } else {
        functions.iter_mut().enumerate().for_each(emit);
    }
}

#[allow(clippy::too_many_arguments)]
fn insert_late_vzeroupper(
    function: &mut SelectedFunction,
    entry_state: UpperYmmState,
    vec256_class: RegisterClassId,
    vzeroupper_key: RegisterConstraintKey,
    vzeroupper_row: &RegisterInstructionConstraint,
    jump_key: RegisterConstraintKey,
    emit_before_return: bool,
    direct_callee_dirty: &dyn Fn(semantic_vocabulary::MachineId) -> bool,
    call_needs_vzeroupper: &dyn Fn(&SelectedInstructionKind) -> bool,
) -> bool {
    let vec256_vregs = build_vec256_vreg_table(function, vec256_class);
    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let make_vzeroupper = |id: &mut u32| {
        let inst = SelectedInstruction {
            id: SelectedInstructionId(*id),
            kind: SelectedInstructionKind::VZeroUpper,
            constraint: vzeroupper_key,
            operands: Vec::new(),
            implicit_uses: vzeroupper_row.implicit_uses.clone(),
            implicit_defs: vzeroupper_row.implicit_defs.clone(),
            clobbers: vzeroupper_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };
        *id = id.saturating_add(1);
        inst
    };
    let make_jump = |id: &mut u32| {
        let inst = SelectedInstruction {
            id: SelectedInstructionId(*id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };
        *id = id.saturating_add(1);
        inst
    };

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut inserted = false;

    // Phase 1: Resolve mixed merges that can reach a foreign call or Return
    // without first re-dirtying or cleaning upper YMM, by emitting VZeroUpper
    // on every Dirty predecessor edge entering such a Mixed merge block so
    // Clean paths never execute VZeroUpper and hot AVX loops never clean on
    // their backedges.
    let max_rounds = function.blocks.len().saturating_add(1);
    for _ in 0..max_rounds {
        let (in_state, out_state) =
            compute_upper_ymm_states(function, entry_state, &vec256_vregs, direct_callee_dirty);
        let block_index_by_id = build_block_index_map(function);
        let block_count = function.blocks.len();
        let mut transparent = vec![false; block_count];
        let mut needs_clean_entry = vec![false; block_count];
        for (block_index, block) in function.blocks.iter().enumerate() {
            let mut opaque = false;
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper
                    || instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty)
                {
                    opaque = true;
                    break;
                }
                if call_needs_vzeroupper(&inst.kind) {
                    needs_clean_entry[block_index] = true;
                    opaque = true;
                    break;
                }
            }
            if !opaque {
                if emit_before_return
                    && matches!(block.terminator, SelectedTerminator::Return { .. })
                {
                    needs_clean_entry[block_index] = true;
                } else {
                    transparent[block_index] = true;
                }
            }
        }
        let mut backward_changed = true;
        while backward_changed {
            backward_changed = false;
            for (block_index, block) in function.blocks.iter().enumerate() {
                if !transparent[block_index] || needs_clean_entry[block_index] {
                    continue;
                }
                let reaches_boundary = terminator_successor_blocks(&block.terminator)
                    .into_iter()
                    .flatten()
                    .any(|succ_id| {
                        block_index_by_id
                            .get(succ_id.0 as usize)
                            .copied()
                            .flatten()
                            .is_some_and(|succ_index| needs_clean_entry[succ_index])
                    });
                if reaches_boundary {
                    needs_clean_entry[block_index] = true;
                    backward_changed = true;
                }
            }
        }
        let mut dirty_edges_to_mixed: Vec<(usize, SelectedBlockId)> = Vec::new();
        for (pred_index, pred_block) in function.blocks.iter().enumerate() {
            if out_state[pred_index] != Some(UpperYmmState::Dirty) {
                continue;
            }
            for succ_id in terminator_successor_blocks(&pred_block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(succ_index) = block_index_by_id.get(succ_id.0 as usize).copied().flatten()
                else {
                    continue;
                };
                if in_state[succ_index] == Some(UpperYmmState::Mixed)
                    && needs_clean_entry[succ_index]
                {
                    dirty_edges_to_mixed.push((pred_index, succ_id));
                }
            }
        }
        if dirty_edges_to_mixed.is_empty() {
            break;
        }
        let mut new_blocks: Vec<SelectedBlock> = Vec::new();
        for (pred_index, succ_id) in dirty_edges_to_mixed {
            let succ_is_source = block_index_by_id
                .get(succ_id.0 as usize)
                .copied()
                .flatten()
                .is_some_and(|succ_index| {
                    matches!(
                        function.blocks[succ_index].origin,
                        SelectedBlockOrigin::Source(_)
                    )
                });
            let pred_block = &mut function.blocks[pred_index];
            let mut needs_pred_exit_clean =
                matches!(pred_block.terminator, SelectedTerminator::Jump { .. });
            if !needs_pred_exit_clean {
                for successor in terminator_successors_mut(&mut pred_block.terminator)
                    .into_iter()
                    .flatten()
                {
                    if successor.block != succ_id {
                        continue;
                    }
                    let can_split_edge_transfer = succ_is_source
                        && successor.role == SelectedSuccessorRole::Semantic
                        && successor.psi_edge.is_some()
                        && successor.bindings.is_empty()
                        && successor.structural_bindings.is_empty()
                        && successor.structural_case.is_none()
                        && successor.work.is_empty();
                    if !can_split_edge_transfer {
                        needs_pred_exit_clean = true;
                        break;
                    }
                    let psi_edge = successor.psi_edge.expect("checked above");
                    let tramp_id = SelectedBlockId(next_block_id);
                    next_block_id = next_block_id.saturating_add(1);
                    let mut continuation = successor.clone();
                    continuation.role = SelectedSuccessorRole::EdgeTransferContinuation;
                    successor.block = tramp_id;
                    new_blocks.push(SelectedBlock {
                        id: tramp_id,
                        origin: SelectedBlockOrigin::EdgeTransfer {
                            edge: psi_edge,
                            target: successor.source_target,
                        },
                        instructions: vec![make_vzeroupper(&mut next_inst_id)],
                        terminator: SelectedTerminator::Jump {
                            instruction: make_jump(&mut next_inst_id),
                            successor: continuation,
                        },
                    });
                    inserted = true;
                }
            }
            if needs_pred_exit_clean
                && pred_block.instructions.last().map(|prev| prev.kind)
                    != Some(SelectedInstructionKind::VZeroUpper)
            {
                let old_len = pred_block.instructions.len();
                pred_block
                    .instructions
                    .push(make_vzeroupper(&mut next_inst_id));
                if has_settlements && settled_blocks.contains(pred_block.id.0) {
                    let mut pos_map: Vec<u32> = (0..old_len).map(|i| i as u32).collect();
                    pos_map.push((old_len + 1) as u32);
                    settlement_remaps.push((pred_block.id, pos_map));
                }
                inserted = true;
            }
        }
        if !new_blocks.is_empty() {
            function.blocks.extend(new_blocks);
        }
    }

    // Phase 2: Emit VZeroUpper before foreign/indirect/hosted calls and
    // foreign-returning Returns strictly when upper YMM is Dirty at that site.
    let (in_state, _) =
        compute_upper_ymm_states(function, entry_state, &vec256_vregs, direct_callee_dirty);
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        let Some(mut state) = in_state[block_index] else {
            continue;
        };
        let track_settlement = has_settlements && settled_blocks.contains(block.id.0);
        let old_len = block.instructions.len();
        let mut pos_map = if track_settlement {
            vec![0u32; old_len + 1]
        } else {
            Vec::new()
        };
        let mut out = Vec::with_capacity(old_len + 2);
        let mut block_inserted = false;
        for (old_idx, inst) in block.instructions.drain(..).enumerate() {
            if inst.kind == SelectedInstructionKind::VZeroUpper {
                state = UpperYmmState::Clean;
            } else if call_needs_vzeroupper(&inst.kind) {
                if state == UpperYmmState::Dirty {
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::NormalizedForeignCall { .. }
                    ) && let Some(save_index) =
                        out.iter().rposition(|prev: &SelectedInstruction| {
                            matches!(
                                prev.kind,
                                SelectedInstructionKind::SaveFloatingControl {
                                    slot: LocalStorageSlotId::Boundary { operation },
                                } if inst.provenance.operations.contains(&operation)
                            )
                        })
                    {
                        let already_zeroed = save_index > 0
                            && out[save_index - 1].kind == SelectedInstructionKind::VZeroUpper;
                        if !already_zeroed {
                            out.insert(save_index, make_vzeroupper(&mut next_inst_id));
                            if track_settlement {
                                let threshold = save_index as u32;
                                for p in &mut pos_map[..old_idx] {
                                    if *p >= threshold {
                                        *p += 1;
                                    }
                                }
                            }
                            inserted = true;
                            block_inserted = true;
                        }
                    } else if out.last().map(|prev: &SelectedInstruction| prev.kind)
                        != Some(SelectedInstructionKind::VZeroUpper)
                    {
                        out.push(make_vzeroupper(&mut next_inst_id));
                        inserted = true;
                        block_inserted = true;
                    }
                    // For foreign/indirect calls entered from a Dirty (AVX-proven)
                    // path, conservatively keep `state = Dirty`; for internal direct
                    // calls that clean before returning, upper YMM is now Clean.
                    if !needs_vzeroupper_before_inst(&inst.kind) {
                        state = UpperYmmState::Clean;
                    }
                }
            } else if instruction_dirties_upper_ymm(&inst, &vec256_vregs, direct_callee_dirty) {
                state = UpperYmmState::Dirty;
            }
            if track_settlement {
                pos_map[old_idx] = out.len() as u32;
            }
            out.push(inst);
        }
        if emit_before_return
            && matches!(block.terminator, SelectedTerminator::Return { .. })
            && state == UpperYmmState::Dirty
            && out.last().map(|prev| prev.kind) != Some(SelectedInstructionKind::VZeroUpper)
        {
            out.push(make_vzeroupper(&mut next_inst_id));
            inserted = true;
            block_inserted = true;
        }
        if track_settlement && block_inserted {
            pos_map[old_len] = out.len() as u32;
            settlement_remaps.push((block.id, pos_map));
        }
        block.instructions = out;
    }
    if !settlement_remaps.is_empty() {
        for settlement in &mut function.boundary_settlements {
            if let Some((_, pos_map)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&new_idx) = pos_map.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = new_idx;
            }
        }
    }
    inserted
}

/// Fuses single-use `BitwiseOrI64`/`BitwiseAndI64` of two `PackedMovemaskU8x16Reg`
/// results into a single vector bitwise op followed by one `PackedMovemaskU8x16Reg`.
/// `movemask(a) | movemask(b) == movemask(a | b)` and `&` hold lane-by-lane on bit 7.
fn fuse_movemask_bitwise_ops(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    multi_def_vregs: &VregSet,
) -> bool {
    let Some(mm_key) = packed_keys.movemask_u8x16_reg else {
        return false;
    };
    let Some(mm_row) = environment.constraint(mm_key) else {
        return false;
    };
    let or_pair = packed_keys
        .bit_or_u8x16_reg
        .and_then(|k| environment.constraint(k).map(|r| (k, r)));
    let and_pair = packed_keys
        .bit_and_u8x16_reg
        .and_then(|k| environment.constraint(k).map(|r| (k, r)));
    if or_pair.is_none() && and_pair.is_none() {
        return false;
    }
    if !function
        .instructions()
        .any(|inst| inst.kind == SelectedInstructionKind::PackedMovemaskU8x16Reg)
    {
        return false;
    }

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .map_or(0, |m| m + 1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .map_or(0, |m| m + 1);

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let flag_units = environment
        .constraint(environment.selected_keys().compare_i64_immediate)
        .map(|row| row.implicit_defs.as_slice())
        .filter(|units| !units.is_empty());
    let flags_live_on_entry = flag_units
        .map(|units| strength_reduce::compute_flags_live_on_entry(&function.blocks, units));
    let mut any_changed = false;
    let mut use_counts = selected_instructions::scratch::StampMap::new();
    let mut mm_defs: selected_instructions::scratch::StampMap<(VirtualRegisterId, Vec<usize>)> =
        selected_instructions::scratch::StampMap::new();
    let mut deleted = selected_instructions::scratch::StampSet::new();
    loop {
        cleanup::collect_vreg_use_counts_into(function, &mut use_counts);
        let origin_index =
            selected_instructions::compaction::OriginInstructionIndex::from_function(function);
        let mut iter_changed = false;
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();
        for block in &mut function.blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            // Maps a single-use GPR holding a movemask value to
            // `(source_vec, indices_to_delete_if_fused)`.
            mm_defs.clear();
            let mut fused_at: FlatMap<
                usize,
                (
                    Vec<usize>,
                    SelectedInstructionKind,
                    RegisterConstraintKey,
                    &RegisterInstructionConstraint,
                    VirtualRegisterId,
                    VirtualRegisterId,
                    VirtualRegisterId,
                ),
            > = FlatMap::new();
            deleted.clear();

            for (i_idx, inst) in block.instructions.iter().enumerate() {
                if inst.operands.iter().any(|o| o.fixed_view.is_some())
                    || inst.provenance.has_any_obligations()
                    || !inst.implicit_uses.is_empty()
                {
                    continue;
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted movemask-fusion peephole match; unmatched instructions are left unchanged.
                match inst.kind {
                    SelectedInstructionKind::PackedMovemaskU8x16Reg
                        if inst.operands.len() == 2
                            && inst.implicit_defs.is_empty()
                            && inst.operands.iter().all(|o| o.tied_to.is_none()) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&src)
                            && !multi_def_vregs.contains(&dst)
                            && use_counts.get(dst.0).copied() == Some(1)
                            && !origin_index.has_other(inst.id, dst)
                        {
                            mm_defs.insert(dst.0, (src, vec![i_idx]));
                        }
                    }
                    SelectedInstructionKind::CopyI64 | SelectedInstructionKind::ZeroExtendU32
                        if inst.operands.len() == 2
                            && inst.implicit_defs.is_empty()
                            && inst.operands.iter().all(|o| o.tied_to.is_none()) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst)
                            && use_counts.get(dst.0).copied() == Some(1)
                            && !origin_index.has_other(inst.id, dst)
                            && let Some((vec_src, chain)) = mm_defs.get(src.0)
                        {
                            let vec_src = *vec_src;
                            let mut next_chain = chain.clone();
                            next_chain.push(i_idx);
                            mm_defs.insert(dst.0, (vec_src, next_chain));
                        }
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3 =>
                    {
                        let vec_op = if inst.kind == SelectedInstructionKind::BitwiseOrI64 {
                            or_pair
                                .map(|(k, r)| (SelectedInstructionKind::PackedBitOrU8x16Reg, k, r))
                        } else {
                            and_pair
                                .map(|(k, r)| (SelectedInstructionKind::PackedBitAndU8x16Reg, k, r))
                        };
                        let Some((vec_kind, vec_key, vec_row)) = vec_op else {
                            continue;
                        };
                        if !inst.implicit_defs.is_empty() {
                            let Some(units) = flag_units else {
                                continue;
                            };
                            let Some(live_on_entry) = flags_live_on_entry.as_deref() else {
                                continue;
                            };
                            if inst.implicit_defs.iter().any(|u| !units.contains(u)) {
                                continue;
                            }
                            let touches_flags = |list: &[register_model::RegisterUnitId]| {
                                list.iter().any(|u| units.contains(u))
                            };
                            let mut flags_dead = false;
                            let mut flags_read = false;
                            for after in &block.instructions[i_idx + 1..] {
                                if touches_flags(&after.implicit_uses) {
                                    flags_read = true;
                                    break;
                                }
                                if touches_flags(&after.implicit_defs)
                                    || touches_flags(&after.clobbers)
                                {
                                    flags_dead = true;
                                    break;
                                }
                            }
                            if flags_read {
                                continue;
                            }
                            if !flags_dead {
                                let term = terminator_instruction(&block.terminator);
                                if touches_flags(&term.implicit_uses)
                                    || (!touches_flags(&term.implicit_defs)
                                        && !touches_flags(&term.clobbers)
                                        && !strength_reduce::flags_dead_into_successors(
                                            &block.terminator,
                                            live_on_entry,
                                        ))
                                {
                                    continue;
                                }
                            }
                        }
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if lhs == rhs {
                            continue;
                        }
                        if let (Some((va, chain_a)), Some((vb, chain_b))) =
                            (mm_defs.get(lhs.0), mm_defs.get(rhs.0))
                            && chain_a.iter().all(|&idx| !deleted.contains(idx as u32))
                            && chain_b.iter().all(|&idx| !deleted.contains(idx as u32))
                        {
                            let mut prov_ok = true;
                            let mut merged_prov = inst.provenance.clone();
                            for &idx in chain_a.iter().chain(chain_b.iter()) {
                                let src_prov = &block.instructions[idx].provenance;
                                if !src_prov.work.is_empty()
                                    && (idx + 1..i_idx).any(|k| {
                                        !chain_a.contains(&k)
                                            && !chain_b.contains(&k)
                                            && (block.instructions[k]
                                                .provenance
                                                .has_any_obligations()
                                                || block.instructions[k].kind.is_call_or_barrier()
                                                || block.instructions[k].kind.effect().may_trap)
                                    })
                                {
                                    prov_ok = false;
                                    break;
                                }
                                cleanup::merge_provenance_into(&mut merged_prov, src_prov.clone());
                            }
                            if !prov_ok || !merged_prov.work_settles_only_claimed_sites() {
                                continue;
                            }
                            let mut merged_del = Vec::with_capacity(chain_a.len() + chain_b.len());
                            for &idx in chain_a.iter().chain(chain_b.iter()) {
                                deleted.insert(idx as u32);
                                merged_del.push(idx);
                            }
                            fused_at.insert(
                                i_idx,
                                (merged_del, vec_kind, vec_key, vec_row, *va, *vb, dst),
                            );
                        }
                    }
                    _ => {}
                }
            }

            if fused_at.is_empty() {
                continue;
            }
            iter_changed = true;
            any_changed = true;
            let orig = std::mem::take(&mut block.instructions);
            let mut rebuilt = Vec::with_capacity(orig.len());
            let mut deleted_provs: Vec<(usize, SelectedInstructionProvenance)> = Vec::new();
            for (i_idx, inst) in orig.into_iter().enumerate() {
                if deleted.contains(i_idx as u32) {
                    deleted_provs.push((i_idx, inst.provenance));
                    continue;
                }
                if let Some((del_idxs, vec_kind, vec_key, vec_row, va, vb, dst)) =
                    fused_at.get(&i_idx)
                {
                    let comb_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let comb_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    added_vregs.push(VirtualRegister {
                        id: comb_vreg,
                        scalar_type: packed_vector_scalar_type(),
                        class: vec128_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: comb_id,
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    rebuilt.push(SelectedInstruction {
                        id: comb_id,
                        kind: *vec_kind,
                        constraint: *vec_key,
                        operands: make_operands(vec_row, &[*va, *vb, comb_vreg]),
                        implicit_uses: vec_row.implicit_uses.clone(),
                        implicit_defs: vec_row.implicit_defs.clone(),
                        clobbers: vec_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    let mut merged_prov = inst.provenance;
                    for &d_idx in del_idxs {
                        if let Ok(pos) = deleted_provs.binary_search_by_key(&d_idx, |&(idx, _)| idx)
                        {
                            cleanup::merge_provenance_into(
                                &mut merged_prov,
                                deleted_provs[pos].1.clone(),
                            );
                        }
                    }
                    rebuilt.push(SelectedInstruction {
                        id: inst.id,
                        kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                        constraint: mm_key,
                        operands: make_operands(mm_row, &[comb_vreg, *dst]),
                        implicit_uses: mm_row.implicit_uses.clone(),
                        implicit_defs: mm_row.implicit_defs.clone(),
                        clobbers: mm_row.clobbers.clone(),
                        provenance: merged_prov,
                    });
                } else {
                    rebuilt.push(inst);
                }
            }
            block.instructions = rebuilt;
        }
        function.virtual_registers.extend(added_vregs);
        if !iter_changed {
            break;
        }
    }
    any_changed
}

#[path = "vectors/aarch64_bitops_pack.rs"]
mod aarch64_bitops_pack;
#[path = "addressing/address_cse.rs"]
mod address_cse;
#[path = "addressing/address_mode_fold.rs"]
mod address_mode_fold;
mod block_promotion;
mod block_state;
#[path = "addressing/byte_store_fusion.rs"]
mod byte_store_fusion;
#[path = "control_flow/ccmp.rs"]
mod ccmp;
#[path = "cleanup/cleanup.rs"]
pub(crate) mod cleanup;
#[path = "cleanup/cleanup_passes.rs"]
mod cleanup_passes;
#[path = "scalar/encoded_scalar_specialization.rs"]
mod encoded_scalar_specialization;
#[path = "cleanup/external_coalescing.rs"]
mod external_coalescing;
#[path = "control_flow/flag_reuse.rs"]
mod flag_reuse;
#[path = "control_flow/if_convert.rs"]
mod if_convert;
#[path = "cleanup/licm.rs"]
mod licm;
#[path = "control_flow/literal_speculation.rs"]
mod literal_speculation;
#[path = "control_flow/loop_unroll.rs"]
mod loop_unroll;
#[path = "vectors/packed_inst_promotion.rs"]
mod packed_inst_promotion;
#[path = "addressing/pair_memory.rs"]
mod pair_memory;
mod x86_forms;
pub(crate) use x86_forms::{select_x86_forms, select_x86_forms_in_place};
#[path = "scalar/scalar_float_promotion.rs"]
mod scalar_float_promotion;
#[path = "scalar/scalar_immediates.rs"]
mod scalar_immediates;
mod slot_analysis;
#[path = "scalar/strength_reduce/strength_reduce.rs"]
mod strength_reduce;
#[path = "vectors/vec256_promotion.rs"]
mod vec256_promotion;
#[path = "vectors/zmm.rs"]
mod zmm;

use block_promotion::is_call_like_inst;
use block_state::{
    BlockCtx, FlatMap, FlatSet, InstMap, InstSet, ParamDisjointScope, ParamPlaceInfo,
    SavedBlockCtxState, SlotMap, VregMap, VregSet,
};
use cleanup::{
    const_bytes_u64, dce_and_copy_prop, extract_const_pair, integer_value_to_u64,
    is_pure_provenance, make_operands, match_gpr_bytes, match_vec_half_bytes, match_vec_lanes,
    reconcile_memory_accesses_with,
};
use external_coalescing::{
    coalesce_external_stores, coalesce_packed_dest_copies, collect_block_local_ptrs,
    direct_frame_access, pointer_access, register_op_purity,
};
use slot_analysis::{SlotAnalysis, analyze_non_escaping_slots, collect_multi_def_vregs};

#[cfg(test)]
mod tests;

/// O(F + E) backward BFS over reversed CSR direct-call edges: marks every
/// transitive caller of any YMM-dirty function.
fn propagate_dirty_ymm_backward_bfs(
    function_count: usize,
    direct_callee_offsets: &[usize],
    direct_callee_targets: &[usize],
    may_dirty_ymm: &mut [bool],
) {
    let mut caller_offsets = vec![0usize; function_count + 1];
    for &callee in direct_callee_targets {
        caller_offsets[callee + 1] += 1;
    }
    for fn_index in 0..function_count {
        caller_offsets[fn_index + 1] += caller_offsets[fn_index];
    }
    let mut caller_targets = vec![0usize; direct_callee_targets.len()];
    let mut write_cursors = caller_offsets[..function_count].to_vec();
    for caller in 0..function_count {
        for &callee in
            &direct_callee_targets[direct_callee_offsets[caller]..direct_callee_offsets[caller + 1]]
        {
            let pos = write_cursors[callee];
            caller_targets[pos] = caller;
            write_cursors[callee] = pos + 1;
        }
    }

    let mut worklist: Vec<usize> = (0..function_count)
        .filter(|&fn_index| may_dirty_ymm[fn_index])
        .collect();
    while let Some(dirty_callee) = worklist.pop() {
        for &caller in
            &caller_targets[caller_offsets[dirty_callee]..caller_offsets[dirty_callee + 1]]
        {
            if !may_dirty_ymm[caller] {
                may_dirty_ymm[caller] = true;
                worklist.push(caller);
            }
        }
    }
}

/// O(F + E) forward BFS over CSR tail-call edges: marks every function
/// transitively tail-called from a foreign-returning root.
fn propagate_foreign_returns_forward_bfs(
    function_count: usize,
    tail_callee_offsets: &[usize],
    tail_callee_targets: &[usize],
    returns_to_foreign: &mut [bool],
) {
    let mut worklist: Vec<usize> = (0..function_count)
        .filter(|&fn_index| returns_to_foreign[fn_index])
        .collect();
    while let Some(caller) = worklist.pop() {
        for &callee in
            &tail_callee_targets[tail_callee_offsets[caller]..tail_callee_offsets[caller + 1]]
        {
            if !returns_to_foreign[callee] {
                returns_to_foreign[callee] = true;
                worklist.push(callee);
            }
        }
    }
}

#[cfg(test)]
mod cfg_analysis_tests {
    use super::{
        CfgInfo, DominatorTree, compute_in_call_cycle_scc, propagate_dirty_ymm_backward_bfs,
        propagate_foreign_returns_forward_bfs, solve_packed_chunk_liveness_worklist,
    };

    #[test]
    fn tarjan_scc_call_cycle_and_euler_dominator_tree_handle_loops_self_loops_and_unreachable() {
        // 0 -> 1, 0 -> 2
        // 1 -> 3 (call in acyclic diamond: NOT in call cycle)
        // 2 -> 3
        // 3 -> 4
        // 4 -> 5, 5 -> 4 (2-block call cycle where 5 has call)
        // 6 -> 6 (unreachable self-loop call block: IN call cycle)
        // 7 (unreachable isolated call block: NOT in call cycle)
        let n = 8;
        let edges_by_node: [&[usize]; 8] = [&[1, 2], &[3], &[3], &[4], &[5], &[4], &[6], &[]];
        let mut succ_offsets = Vec::with_capacity(n + 1);
        let mut succ_edges = Vec::new();
        let mut in_counts = vec![0usize; n];
        for succs in edges_by_node {
            succ_offsets.push(succ_edges.len());
            for (ord, &target) in succs.iter().enumerate() {
                succ_edges.push((ord, target));
                in_counts[target] += 1;
            }
        }
        succ_offsets.push(succ_edges.len());

        let mut in_offsets = vec![0usize; n + 1];
        for i in 0..n {
            in_offsets[i + 1] = in_offsets[i] + in_counts[i];
        }
        let mut in_edges = vec![(0usize, 0usize); succ_edges.len()];
        let mut cursors = in_offsets[..n].to_vec();
        for u in 0..n {
            for &(ord, v) in &succ_edges[succ_offsets[u]..succ_offsets[u + 1]] {
                in_edges[cursors[v]] = (u, ord);
                cursors[v] += 1;
            }
        }

        let has_call = [false, true, false, false, false, true, true, true];
        let in_call_cycle = compute_in_call_cycle_scc(n, &succ_offsets, &succ_edges, &has_call);
        assert_eq!(
            in_call_cycle,
            vec![false, false, false, false, true, true, true, false]
        );

        let rpo = vec![0, 1, 2, 3, 4, 5];
        let dom = DominatorTree::compute(n, 0, &rpo, &in_offsets, &in_edges);
        assert!(dom.dominates(0, 3));
        assert!(dom.dominates(0, 5));
        assert!(dom.dominates(3, 5));
        assert!(dom.dominates(4, 5));
        assert!(!dom.dominates(1, 3));
        assert!(!dom.dominates(2, 3));
        assert!(!dom.dominates(5, 4));
        assert!(!dom.dominates(0, 6));
        assert!(!dom.dominates(6, 6));
    }

    #[test]
    fn interprocedural_ymm_and_tail_return_bfs_match_reachability() {
        // Call graph: 0 -> 1 -> 2 <-> 3; 4 -> 5 (clean island).
        // Function 3 directly dirties YMM => {0, 1, 2, 3} dirty, {4, 5} clean.
        let direct_offsets = [0, 1, 2, 3, 4, 5, 5];
        let direct_targets = [1, 2, 3, 2, 5];
        let mut may_dirty = [false, false, false, true, false, false];
        propagate_dirty_ymm_backward_bfs(6, &direct_offsets, &direct_targets, &mut may_dirty);
        assert_eq!(may_dirty, [true, true, true, true, false, false]);

        // Tail-call graph: 0 -tail-> 1 -tail-> 2 <-> 3; 4 -tail-> 5.
        // Function 0 returns to foreign => {0, 1, 2, 3} return to foreign, {4, 5} stay internal.
        let mut returns_to_foreign = [true, false, false, false, false, false];
        propagate_foreign_returns_forward_bfs(
            6,
            &direct_offsets,
            &direct_targets,
            &mut returns_to_foreign,
        );
        assert_eq!(returns_to_foreign, [true, true, true, true, false, false]);
    }

    #[test]
    fn packed_chunk_liveness_worklist_propagates_across_loop_and_kills() {
        // Reachable blocks: 0 -> 1, 1 -> {2, 3}, 2 -> 1 (loop backedge), 3 -> {}
        // Unreachable block 4 -> 1 (must stay 0).
        let cfg = CfgInfo {
            succ_offsets: vec![0, 1, 3, 4, 4, 5],
            succ_edges: vec![(0, 1), (0, 2), (1, 3), (0, 1), (0, 1)],
            in_offsets: vec![0, 0, 3, 4, 5, 5],
            in_edges: vec![(0, 0), (2, 0), (4, 0), (1, 0), (1, 1)],
            rpo: vec![0, 1, 2, 3],
            reachable: vec![true, true, true, true, false],
            dom: DominatorTree {
                tin: vec![0, 1, 2, 4, u32::MAX],
                tout: vec![6, 5, 3, 5, 0],
            },
            in_call_cycle: vec![false; 5],
        };
        let edge_read_bits = [0u64, 0, 0b100, 0, 0];
        let chunk_use_bits = [0u64, 0, 0b11, 0b1000, 0b10000];
        let chunk_kill_bits = [0u64, 0b10, 0, 0, 0];
        let live_in = solve_packed_chunk_liveness_worklist(
            5,
            1,
            &cfg,
            &edge_read_bits,
            &chunk_use_bits,
            &chunk_kill_bits,
        );
        assert_eq!(live_in, vec![0b1101, 0b1101, 0b1111, 0b1000, 0]);
    }

    #[test]
    fn insert_late_vzeroupper_shifts_boundary_settlements() {
        use super::*;
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let vzeroupper_key = keys.vzeroupper.expect("x86_64 vzeroupper constraint");
        let vzeroupper_row = env.constraint(vzeroupper_key).expect("vzeroupper row");
        let op_id = semantic_vocabulary::OperationId::new(7).unwrap();
        let make_settlement = |block: SelectedBlockId, instruction_index: u32| {
            selected_instructions::SelectedBoundarySettlement {
                block,
                instruction_index,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
            }
        };

        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![
                    make_settlement(SelectedBlockId(0), 1),
                    make_settlement(SelectedBlockId(0), 2),
                    make_settlement(SelectedBlockId(1), 0),
                ],
                structural_block_parameters: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::SaveFloatingControl {
                                slot: LocalStorageSlotId::Boundary { operation: op_id },
                            },
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::NormalizedForeignCall {
                                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                                ordinal: 0,
                            },
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: {
                                let mut prov = SelectedInstructionProvenance::default();
                                prov.operations.push(op_id);
                                prov
                            },
                        },
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: selected_instructions::SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(2).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(4),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: selected_instructions::SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(3).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(5),
                            kind: SelectedInstructionKind::BranchIfNonZeroI64,
                            constraint: keys.jump,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_nonzero: selected_instructions::SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                            block: SelectedBlockId(0),
                            source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                        when_zero: selected_instructions::SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
            ]
            .into(),
        };
        func.entry_block = SelectedBlockId(2);
        let vec256_class = keys
            .packed_copy_256_reg
            .and_then(|key| env.constraint(key))
            .and_then(|row| row.operands.first())
            .map(|op| op.class)
            .expect("x86_64 vec256 register class");

        assert!(insert_late_vzeroupper(
            &mut func,
            UpperYmmState::Dirty,
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            keys.jump,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ));
        assert_eq!(
            verify_path_sensitive_vzeroupper(
                &func,
                UpperYmmState::Dirty,
                vec256_class,
                true,
                &|_| false,
                &needs_vzeroupper_before_inst,
            ),
            Ok(())
        );
        assert_eq!(func.blocks[0].instructions.len(), 4);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::VZeroUpper
        );
        assert_eq!(
            func.blocks[0].instructions[2].id,
            SelectedInstructionId(2),
            "NormalizedForeignCall should shift from index 1 to index 2"
        );
        assert_eq!(
            func.blocks[0].instructions[3].kind,
            SelectedInstructionKind::VZeroUpper
        );
        assert_eq!(func.boundary_settlements[0].instruction_index, 2);
        assert_eq!(func.boundary_settlements[1].instruction_index, 4);
        assert_eq!(func.blocks[1].instructions.len(), 1);
        assert_eq!(func.boundary_settlements[2].instruction_index, 1);
    }

    #[test]
    fn path_sensitive_vzeroupper_never_runs_on_non_avx_paths_and_splits_mixed_merges() {
        use super::*;
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let vzeroupper_key = keys.vzeroupper.expect("x86_64 vzeroupper constraint");
        let vzeroupper_row = env.constraint(vzeroupper_key).expect("vzeroupper row");
        let vec256_class = keys
            .packed_copy_256_reg
            .and_then(|key| env.constraint(key))
            .and_then(|row| row.operands.first())
            .map(|op| op.class)
            .expect("x86_64 vec256 register class");
        let zero_key = keys.zero_bytes.expect("x86_64 zero_bytes");

        let make_succ = |block_id: u32, edge_id: u64, target_id: u64| {
            selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(semantic_vocabulary::EdgeId::new(edge_id).unwrap()),
                block: SelectedBlockId(block_id),
                source_target: semantic_vocabulary::BlockId::new(target_id).unwrap(),
                bindings: vec![],
                structural_bindings: vec![],
                structural_case: None,
                work: vec![],
            }
        };
        let make_inst = |id: u32, kind: SelectedInstructionKind, constraint| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        };
        let make_return = |id: u32, edge_id: u64| SelectedTerminator::Return {
            instruction: make_inst(id, SelectedInstructionKind::ReturnUnit, keys.return_unit),
            psi_return_edge: semantic_vocabulary::EdgeId::new(edge_id).unwrap(),
        };
        let make_jump_term =
            |id: u32, block_id: u32, edge_id: u64, target_id: u64| SelectedTerminator::Jump {
                instruction: make_inst(id, SelectedInstructionKind::Jump, keys.jump),
                successor: make_succ(block_id, edge_id, target_id),
            };
        let make_branch_term = |id: u32, t_blk: u32, t_edge: u64, f_blk: u32, f_edge: u64| {
            SelectedTerminator::ConditionalBranch {
                instruction: make_inst(id, SelectedInstructionKind::BranchIfNonZeroI64, keys.jump),
                when_nonzero: make_succ(t_blk, t_edge, u64::from(t_blk) + 1),
                when_zero: make_succ(f_blk, f_edge, u64::from(f_blk) + 1),
            }
        };
        let base_contracts = || {
            std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![],
            })
        };

        // Case 1: Multiversioned function with shared merge return block:
        //   entry(0) -> avx_block(1, VectorZeroBytes, Jump(3))
        //            -> sse_block(2, clean, Jump(3))
        //   merge(3, Return)
        // Expected: VZeroUpper inserted at end of avx_block(1); ZERO VZeroUpper
        // in sse_block(2) or merge(3).
        let mut shared_merge = SelectedFunction {
            contracts: base_contracts(),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_branch_term(1, 1, 1, 2, 2),
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(2).unwrap(),
                    ),
                    instructions: vec![make_inst(
                        2,
                        SelectedInstructionKind::VectorZeroBytes,
                        zero_key,
                    )],
                    terminator: make_jump_term(3, 3, 3, 4),
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(3).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_jump_term(4, 3, 4, 4),
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(4).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_return(5, 5),
                },
            ]
            .into(),
        };
        // A ZMM-only path has no YMM virtual register to trigger cleanup.
        let mut zmm_merge = shared_merge.clone();
        zmm_merge.blocks[1].instructions[0] = make_inst(
            2,
            SelectedInstructionKind::PackedLoadInteger512 { lane_bytes: 1 },
            keys.packed_load_512.unwrap(),
        );
        insert_module_late_vzeroupper(
            std::slice::from_mut(&mut zmm_merge),
            &[PromotionFacts::default()],
            None,
            &env,
            &keys,
        );
        assert_eq!(
            zmm_merge.blocks[1].instructions.last().unwrap().kind,
            SelectedInstructionKind::VZeroUpper
        );
        assert!(zmm_merge.blocks[2].instructions.is_empty());
        assert!(zmm_merge.blocks[3].instructions.is_empty());

        assert!(insert_late_vzeroupper(
            &mut shared_merge,
            UpperYmmState::Clean,
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            keys.jump,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ));
        assert_eq!(
            verify_path_sensitive_vzeroupper(
                &shared_merge,
                UpperYmmState::Clean,
                vec256_class,
                true,
                &|_| false,
                &needs_vzeroupper_before_inst,
            ),
            Ok(())
        );
        assert_eq!(
            shared_merge.blocks[1].instructions.last().map(|i| i.kind),
            Some(SelectedInstructionKind::VZeroUpper),
            "AVX branch must clean upper YMM before joining shared merge"
        );
        assert!(
            shared_merge.blocks[2].instructions.is_empty(),
            "non-AVX branch must not emit VZeroUpper"
        );
        assert!(
            shared_merge.blocks[3].instructions.is_empty(),
            "shared merge reachable from non-AVX branch must not emit VZeroUpper"
        );

        // Case 2: Critical edge from AVX loop back to itself or to shared merge:
        //   entry(0) -> avx_loop(1, VectorZeroBytes, Branch(1, 3))
        //            -> sse_block(2, clean, Jump(3))
        //   merge(3, Return)
        // Expected: avx_loop(1) stays free of VZeroUpper; edge 1->3 is split
        // with a trampoline block(4) holding VZeroUpper -> Jump(3).
        let mut critical_edge = SelectedFunction {
            contracts: base_contracts(),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_branch_term(1, 1, 1, 2, 2),
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(2).unwrap(),
                    ),
                    instructions: vec![make_inst(
                        2,
                        SelectedInstructionKind::VectorZeroBytes,
                        zero_key,
                    )],
                    terminator: make_branch_term(3, 1, 3, 3, 4),
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(3).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_jump_term(4, 3, 5, 4),
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(4).unwrap(),
                    ),
                    instructions: vec![],
                    terminator: make_return(5, 6),
                },
            ]
            .into(),
        };
        assert!(insert_late_vzeroupper(
            &mut critical_edge,
            UpperYmmState::Clean,
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            keys.jump,
            true,
            &|_| false,
            &needs_vzeroupper_before_inst,
        ));
        assert_eq!(
            verify_path_sensitive_vzeroupper(
                &critical_edge,
                UpperYmmState::Clean,
                vec256_class,
                true,
                &|_| false,
                &needs_vzeroupper_before_inst,
            ),
            Ok(())
        );
        assert!(
            !critical_edge.blocks[1]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
            "AVX loop body must not contain VZeroUpper"
        );
        assert_eq!(critical_edge.blocks.len(), 5, "critical edge must be split");
        assert_eq!(
            critical_edge.blocks[4].instructions.len(),
            1,
            "trampoline must hold VZeroUpper"
        );
        assert_eq!(
            critical_edge.blocks[4].instructions[0].kind,
            SelectedInstructionKind::VZeroUpper
        );
        assert!(critical_edge.blocks[2].instructions.is_empty());
        assert!(critical_edge.blocks[3].instructions.is_empty());

        // Case 3: Negative verifier checks.
        // 3a. Placing VZeroUpper in the shared merge block (reachable from Clean
        //     sse_block) must be rejected as VZeroUpperOnNonAvxPath.
        let mut bad_merge = shared_merge.clone();
        bad_merge.blocks[1].instructions.pop();
        bad_merge.blocks[3].instructions.push(make_inst(
            99,
            SelectedInstructionKind::VZeroUpper,
            vzeroupper_key,
        ));
        assert!(matches!(
            verify_path_sensitive_vzeroupper(
                &bad_merge,
                UpperYmmState::Clean,
                vec256_class,
                true,
                &|_| false,
                &needs_vzeroupper_before_inst,
            ),
            Err(VZeroUpperVerificationError::VZeroUpperOnNonAvxPath {
                block: SelectedBlockId(3),
                ..
            })
        ));

        // 3b. Returning with dirty upper YMM must be rejected.
        let mut bad_dirty_return = shared_merge.clone();
        bad_dirty_return.blocks[1].instructions.pop();
        assert!(matches!(
            verify_path_sensitive_vzeroupper(
                &bad_dirty_return,
                UpperYmmState::Clean,
                vec256_class,
                true,
                &|_| false,
                &needs_vzeroupper_before_inst,
            ),
            Err(VZeroUpperVerificationError::DirtyUpperYmmAtReturn {
                block: SelectedBlockId(3),
            })
        ));
    }

    #[test]
    fn fuse_movemask_bitwise_ops_guards_settlements_flags_and_origins() {
        use super::*;
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let mm_key = packed_keys.movemask_u8x16_reg.expect("movemask_u8x16_reg");
        let mm_row = env.constraint(mm_key).unwrap();
        let or_key = keys.add_i64;
        let or_row = env.constraint(or_key).unwrap();
        let vec128_class = mm_row.operands[0].class;
        let gpr_class = mm_row.operands[1].class;
        let flag_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let vec_ty = packed_vector_scalar_type();

        let make_func = |with_settlement: bool, flag_reader: bool, observe_mm0: bool| {
            let mut vregs = vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: vec128_class,
                    scalar_type: vec_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: vec128_class,
                    scalar_type: vec_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(4),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            let mut insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    constraint: mm_key,
                    operands: make_operands(mm_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                    implicit_uses: mm_row.implicit_uses.clone(),
                    implicit_defs: mm_row.implicit_defs.clone(),
                    clobbers: mm_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    constraint: mm_key,
                    operands: make_operands(mm_row, &[VirtualRegisterId(1), VirtualRegisterId(3)]),
                    implicit_uses: mm_row.implicit_uses.clone(),
                    implicit_defs: mm_row.implicit_defs.clone(),
                    clobbers: mm_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::BitwiseOrI64,
                    constraint: or_key,
                    operands: make_operands(
                        or_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                            VirtualRegisterId(4),
                        ],
                    ),
                    implicit_uses: vec![],
                    implicit_defs: if flag_reader {
                        flag_units.clone()
                    } else {
                        or_row.implicit_defs.clone()
                    },
                    clobbers: or_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            if flag_reader {
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(5),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::MaterializeBooleanEqual,
                    constraint: keys.materialize_boolean,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(5),
                        access: RegisterOperandAccess::Def,
                        class: gpr_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: flag_units.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            if observe_mm0 {
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(6),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(1),
                        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(6),
                            access: RegisterOperandAccess::Use,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(6),
                            access: RegisterOperandAccess::Def,
                            class: gpr_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: if with_settlement {
                        vec![selected_instructions::SelectedBoundarySettlement {
                            block: SelectedBlockId(0),
                            instruction_index: 3,
                            settlement:
                                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                                    execution:
                                        target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                                        ),
                                    boundary: semantic_vocabulary::BoundaryMachineId::new(1)
                                        .unwrap(),
                                    source: semantic_vocabulary::ValueId::new(1).unwrap(),
                                },
                        }]
                    } else {
                        vec![]
                    },
                    structural_block_parameters: vec![],
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: selected_instructions::SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(9),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: vec![],
                            implicit_uses: vec![],
                            implicit_defs: vec![],
                            clobbers: vec![],
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let multi_def = VregSet::new();
        let mut plain = make_func(false, false, false);
        assert!(fuse_movemask_bitwise_ops(
            &mut plain,
            &env,
            &packed_keys,
            vec128_class,
            &multi_def,
        ));
        assert_eq!(plain.blocks[0].instructions.len(), 2);
        assert_eq!(
            plain.blocks[0].instructions[0].kind,
            SelectedInstructionKind::PackedBitOrU8x16Reg
        );

        for (label, settled, flags, observed) in [
            ("block has boundary settlements", true, false, false),
            ("bitwise op flags are read downstream", false, true, false),
            (
                "movemask has StructuralObservation dependent",
                false,
                false,
                true,
            ),
        ] {
            let mut func = make_func(settled, flags, observed);
            assert!(
                !fuse_movemask_bitwise_ops(&mut func, &env, &packed_keys, vec128_class, &multi_def,),
                "must not fuse movemask bitwise ops when {label}"
            );
        }
    }
}
