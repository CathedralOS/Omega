// Unit tests for x86-64 conditional branch relaxation, reflow, jump threading,
// fallthrough elision, and `encoding_admission` tamper rejection.

use isa_x86_64::{
    ValidatedX86_64SelectedFormEncoding, encode_x86_64_selected_i64_greater_or_equal_branch_form,
    encode_x86_64_selected_i64_less_than_branch_form, encode_x86_64_selected_jump_form,
    encode_x86_64_selected_nonzero_branch_form, encode_x86_64_selected_short_nonzero_branch_form,
    encode_x86_64_selected_short_zero_branch_form,
    encode_x86_64_selected_u64_greater_or_equal_branch_form,
    encode_x86_64_selected_u64_greater_than_branch_form,
    encode_x86_64_selected_u64_less_or_equal_branch_form,
    encode_x86_64_selected_u64_less_than_branch_form, encode_x86_64_selected_zero_branch_form,
};
use machine_code::layout::evidence::X86BranchRelaxationIdentity;
use machine_code::{
    ResolvedConditionalBranchPredicate, ResolvedSelectedBlockLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedControlEffect, SelectedBlockId,
    SelectedInstructionId,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::NativeTarget;

use super::{
    OptimizedX86BranchRelaxationError, RevisionRoots, X86BranchRelaxationAction,
    X86BranchRelaxationAttempt, X86BranchRelaxationAttemptOutcome, X86BranchRelaxationPolicy,
    X86BranchRelaxationRevisionIdentity, X86BranchRelaxationWorkAxis, artifact_identity, charge,
    ensure_x86_target, revision_identity,
};

fn selected_alternative(
    predicate: ResolvedConditionalBranchPredicate,
    alternative: MachineAlternativeKey,
    near: bool,
) -> MachineAlternativeKey {
    let variant = if near { 0 } else { 1 };
    match predicate {
        ResolvedConditionalBranchPredicate::NonZeroV1
        | ResolvedConditionalBranchPredicate::ZeroV1 => alternative,
        ResolvedConditionalBranchPredicate::U64LessThanV1 => key(
            MachineAlternativeFamily::ConditionalBranchU64LessThan,
            variant,
        ),
        ResolvedConditionalBranchPredicate::I64LessThanV1 => key(
            MachineAlternativeFamily::ConditionalBranchI64LessThan,
            variant,
        ),
        ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => key(
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual,
            variant,
        ),
        ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => key(
            MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual,
            variant,
        ),
        ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => key(
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
            variant,
        ),
        ResolvedConditionalBranchPredicate::U64GreaterThanV1 => key(
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
            variant,
        ),
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
        | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
            unreachable!("AArch64-only branch predicate")
        }
    }
}

const fn key(family: MachineAlternativeFamily, variant: u32) -> MachineAlternativeKey {
    MachineAlternativeKey { family, variant }
}

type Encoding =
    Result<ValidatedX86_64SelectedFormEncoding, isa_x86_64::X86_64SelectedFormEncodingError>;

fn encode_lane(
    predicate: ResolvedConditionalBranchPredicate,
    near: bool,
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    displacement: i64,
) -> Encoding {
    match predicate {
        ResolvedConditionalBranchPredicate::NonZeroV1 if near => {
            encode_x86_64_selected_nonzero_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::NonZeroV1 => {
            encode_x86_64_selected_short_nonzero_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::ZeroV1 if near => {
            encode_x86_64_selected_zero_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::ZeroV1 => {
            encode_x86_64_selected_short_zero_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::U64LessThanV1 => {
            encode_x86_64_selected_u64_less_than_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::I64LessThanV1 => {
            encode_x86_64_selected_i64_less_than_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
            encode_x86_64_selected_u64_greater_or_equal_branch_form(
                physical,
                alternative,
                displacement,
            )
        }
        ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
            encode_x86_64_selected_i64_greater_or_equal_branch_form(
                physical,
                alternative,
                displacement,
            )
        }
        ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
            encode_x86_64_selected_u64_less_or_equal_branch_form(
                physical,
                alternative,
                displacement,
            )
        }
        ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
            encode_x86_64_selected_u64_greater_than_branch_form(physical, alternative, displacement)
        }
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
        | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
            unreachable!("AArch64-only branch predicate")
        }
    }
}

fn control_rows(
    functions: &[ResolvedSelectedFunctionLayout],
    physical: &ValidatedPhysicalRegisterModel,
) -> Vec<machine_code::SelectedFormEncodingRow> {
    use machine_code::{
        BranchDisplacementField as Field, EncodedBranchAlternative, EncodedControlAlternatives,
        SelectedFormDecodedFootprint, SelectedFormEncodingState,
    };
    functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.instructions)
        .filter_map(|row| {
            let branch = row.branch.as_deref()?;
            let make =
                |key, encoded: ValidatedX86_64SelectedFormEncoding, field, offset, reference| {
                    let fp = encoded.footprint();
                    EncodedBranchAlternative {
                        alternative: key,
                        bytes: encoded.bytes().to_vec(),
                        field,
                        field_offset: offset,
                        reference_offset: reference,
                        footprint: SelectedFormDecodedFootprint {
                            register_reads: fp.register_reads.clone(),
                            register_writes: fp.register_writes.clone(),
                            implicit_defs: fp.encoded.implicit_unit_defs.clone(),
                            implicit_clobbers: fp.encoded.implicit_unit_clobbers.clone(),
                            encoded: fp.encoded.clone(),
                        },
                    }
                };
            let (baseline, shortened) = match branch {
                machine_code::ResolvedBranchEvidence::Jump(_) => (
                    make(
                        row.alternative,
                        encode_x86_64_selected_jump_form(physical, row.alternative, 0).unwrap(),
                        Field::Relative32,
                        1,
                        5,
                    ),
                    None,
                ),
                machine_code::ResolvedBranchEvidence::Conditional(branch) => {
                    let near = selected_alternative(branch.predicate, alternative(), true);
                    let short = selected_alternative(branch.predicate, alternative(), false);
                    (
                        make(
                            near,
                            encode_lane(branch.predicate, true, physical, near, 0).unwrap(),
                            Field::Relative32,
                            2,
                            6,
                        ),
                        Some(make(
                            short,
                            encode_lane(branch.predicate, false, physical, short, 0).unwrap(),
                            Field::Relative8,
                            1,
                            2,
                        )),
                    )
                }
            };
            Some(machine_code::SelectedFormEncodingRow {
                instruction: row.instruction,
                alternative: baseline.alternative,
                state: SelectedFormEncodingState::DeferredControl {
                    reason:
                        machine_code::DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    alternatives: std::sync::Arc::new(EncodedControlAlternatives {
                        baseline,
                        widened: None,
                        shortened,
                    }),
                },
                machine_disposition: machine_code::SelectedFormMachineDisposition::RetainedV1,
                address: machine_code::SelectedFormAddressHandle::default(),
                code: Default::default(),
                footprint: Default::default(),
            })
        })
        .collect()
}

fn reflow_production_functions(
    functions: &mut [ResolvedSelectedFunctionLayout],
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    let rows = control_rows(functions, physical);
    let controls = machine_code::EncodedControlIndex::partition(
        &rows,
        functions.iter().map(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .filter(|row| row.branch.is_some())
                .count()
        }),
    )
    .unwrap();
    super::reflow_production_functions(functions, &controls)
}

fn baseline(functions: Vec<ResolvedSelectedFunctionLayout>) -> machine_code::ResolvedMachineLayout {
    let machine = machine_code::test_support::placeholder_machine();
    machine_code::ResolvedMachineLayout {
        machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(machine),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(&machine.selected),
        pre_layout: machine_code::test_support::placeholder_encoding(),
        target: sweep_roots().target,
        policy: machine_code::SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
        functions,
    }
}

fn relax(
    source: &machine_code::ResolvedMachineLayout,
    budget: OptimizationWorkBudget,
    audit: bool,
) -> Result<machine_code::layout::X86BranchRelaxationRecord, OptimizedX86BranchRelaxationError> {
    let functions = source.functions();
    let physical = physical();
    let rows = control_rows(functions, physical);
    let controls = machine_code::EncodedControlIndex::partition(
        &rows,
        functions.iter().map(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .filter(|row| row.branch.is_some())
                .count()
        }),
    )
    .unwrap();
    super::stage_optimized_x86_branch_relaxation(physical, source, &controls, budget, audit)
}

fn inspect_production_branch(
    function: &ResolvedSelectedFunctionLayout,
    block: usize,
    instruction: usize,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<(X86BranchRelaxationAttemptOutcome, Option<i64>), OptimizedX86BranchRelaxationError> {
    let rows = control_rows(std::slice::from_ref(function), physical);
    let controls = machine_code::EncodedControlIndex::new(&rows).unwrap();
    super::inspect_production_branch(function, block, instruction, &controls)
}

fn physical() -> &'static ValidatedPhysicalRegisterModel {
    isa_x86_64::validated_x86_64_physical_register_model()
}

fn alternative() -> MachineAlternativeKey {
    MachineAlternativeKey {
        family: MachineAlternativeFamily::ConditionalBranchNonZero,
        variant: 0,
    }
}

fn function(zero_arm_bytes: usize) -> ResolvedSelectedFunctionLayout {
    conditional_function(
        ResolvedConditionalBranchPredicate::NonZeroV1,
        zero_arm_bytes,
    )
}

fn less_than_function(not_less_arm_bytes: usize) -> ResolvedSelectedFunctionLayout {
    conditional_function(
        ResolvedConditionalBranchPredicate::U64LessThanV1,
        not_less_arm_bytes,
    )
}

fn signed_less_than_function(not_less_arm_bytes: usize) -> ResolvedSelectedFunctionLayout {
    conditional_function(
        ResolvedConditionalBranchPredicate::I64LessThanV1,
        not_less_arm_bytes,
    )
}

fn conditional_function(
    predicate: ResolvedConditionalBranchPredicate,
    fallthrough_arm_bytes: usize,
) -> ResolvedSelectedFunctionLayout {
    let physical = physical();
    let displacement = i64::try_from(fallthrough_arm_bytes).unwrap();
    let branch_alternative = selected_alternative(predicate, alternative(), true);
    let near = encode_lane(predicate, true, physical, branch_alternative, displacement).unwrap();
    let entry = SelectedBlockId(0);
    let fallthrough = SelectedBlockId(1);
    let taken = SelectedBlockId(2);
    let fallthrough_offset = 6;
    let taken_offset = fallthrough_offset + u64::try_from(fallthrough_arm_bytes).unwrap();
    ResolvedSelectedFunctionLayout {
        machine: MachineId::new(1).unwrap(),
        byte_count: taken_offset + 1,
        blocks: vec![
            near_conditional_block(
                entry,
                0,
                SelectedInstructionId(0),
                branch_alternative,
                predicate,
                &near,
                entry,
                (taken, taken_offset, 1),
                (fallthrough, fallthrough_offset, 2),
                displacement,
            ),
            padding_block(
                fallthrough,
                fallthrough_offset,
                SelectedInstructionId(1),
                fallthrough_arm_bytes,
            ),
            return_block(taken, taken_offset, SelectedInstructionId(2)),
        ],
    }
}

fn backward_conditional_function(target_block_bytes: usize) -> ResolvedSelectedFunctionLayout {
    let physical = physical();
    let taken = SelectedBlockId(0);
    let entry = SelectedBlockId(1);
    let fallthrough = SelectedBlockId(2);
    let branch_offset = u64::try_from(target_block_bytes).unwrap();
    let fallthrough_offset = branch_offset + 6;
    let near_displacement = -(i64::try_from(branch_offset).unwrap() + 6);
    let near =
        encode_x86_64_selected_nonzero_branch_form(physical, alternative(), near_displacement)
            .unwrap();
    ResolvedSelectedFunctionLayout {
        machine: MachineId::new(1).unwrap(),
        byte_count: fallthrough_offset + 1,
        blocks: vec![
            padding_block(taken, 0, SelectedInstructionId(0), target_block_bytes),
            near_conditional_block(
                entry,
                branch_offset,
                SelectedInstructionId(1),
                alternative(),
                ResolvedConditionalBranchPredicate::NonZeroV1,
                &near,
                entry,
                (taken, 0, 1),
                (fallthrough, fallthrough_offset, 2),
                near_displacement,
            ),
            return_block(fallthrough, fallthrough_offset, SelectedInstructionId(2)),
        ],
    }
}

fn jump_across_branch_function(fallthrough_arm_bytes: usize) -> ResolvedSelectedFunctionLayout {
    let physical = physical();
    let jump_block = SelectedBlockId(0);
    let entry = SelectedBlockId(1);
    let fallthrough = SelectedBlockId(2);
    let taken = SelectedBlockId(3);
    let branch_offset = 5;
    let fallthrough_offset = branch_offset + 6;
    let taken_offset = fallthrough_offset + u64::try_from(fallthrough_arm_bytes).unwrap();
    let near_displacement = i64::try_from(fallthrough_arm_bytes).unwrap();
    let jump_displacement = i64::try_from(taken_offset).unwrap() - 5;
    let jump_alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::Jump,
        variant: 0,
    };
    let jump =
        encode_x86_64_selected_jump_form(physical, jump_alternative, jump_displacement).unwrap();
    let near =
        encode_x86_64_selected_nonzero_branch_form(physical, alternative(), near_displacement)
            .unwrap();
    ResolvedSelectedFunctionLayout {
        machine: MachineId::new(1).unwrap(),
        byte_count: taken_offset + 1,
        blocks: vec![
            ResolvedSelectedBlockLayout {
                block: jump_block,
                offset: 0,
                byte_count: 5,
                instructions: vec![ResolvedSelectedFormRow {
                    instruction: SelectedInstructionId(0),
                    alternative: jump_alternative,
                    offset: 0,
                    bytes: (jump.bytes().to_vec()).into(),
                    branch: Some(std::sync::Arc::new(
                        machine_code::ResolvedBranchEvidence::Jump(
                            machine_code::ResolvedJumpEvidence {
                                source_block: jump_block,
                                target_edge: Some(EdgeId::new(3).unwrap()),
                                target_block: taken,
                                target_offset: taken_offset,
                                byte_displacement: jump_displacement,
                                decoded_effects: jump.footprint().encoded.clone().into(),
                            },
                        ),
                    )),
                    internal_machine_fixup: None,
                    normalized_foreign_call_fixup: None,
                    image_address_fixup: None,
                }],
            },
            near_conditional_block(
                entry,
                branch_offset,
                SelectedInstructionId(1),
                alternative(),
                ResolvedConditionalBranchPredicate::NonZeroV1,
                &near,
                entry,
                (taken, taken_offset, 1),
                (fallthrough, fallthrough_offset, 2),
                near_displacement,
            ),
            padding_block(
                fallthrough,
                fallthrough_offset,
                SelectedInstructionId(2),
                fallthrough_arm_bytes,
            ),
            return_block(taken, taken_offset, SelectedInstructionId(3)),
        ],
    }
}

fn conditional_branch_mut(
    function: &mut ResolvedSelectedFunctionLayout,
    block_index: usize,
    instruction_index: usize,
) -> &mut machine_code::ResolvedConditionalBranchEvidence {
    let Some(branch) = function.blocks[block_index].instructions[instruction_index]
        .branch
        .as_mut()
        .map(std::sync::Arc::make_mut)
    else {
        panic!("the fixture row must carry branch evidence")
    };
    match branch {
        machine_code::ResolvedBranchEvidence::Conditional(branch) => branch,
        machine_code::ResolvedBranchEvidence::Jump(_) => {
            panic!("the fixture row must carry a conditional branch")
        }
    }
}

fn padding_block(
    block: SelectedBlockId,
    offset: u64,
    instruction: SelectedInstructionId,
    bytes: usize,
) -> ResolvedSelectedBlockLayout {
    ResolvedSelectedBlockLayout {
        block,
        offset,
        byte_count: u64::try_from(bytes).unwrap(),
        instructions: vec![return_row(instruction, offset, vec![0x90; bytes])],
    }
}

fn return_block(
    block: SelectedBlockId,
    offset: u64,
    instruction: SelectedInstructionId,
) -> ResolvedSelectedBlockLayout {
    ResolvedSelectedBlockLayout {
        block,
        offset,
        byte_count: 1,
        instructions: vec![return_row(instruction, offset, vec![0xc3])],
    }
}

fn near_conditional_block(
    block: SelectedBlockId,
    offset: u64,
    instruction: SelectedInstructionId,
    alternative: MachineAlternativeKey,
    predicate: ResolvedConditionalBranchPredicate,
    near: &ValidatedX86_64SelectedFormEncoding,
    source_block: SelectedBlockId,
    taken: (SelectedBlockId, u64, u64),
    fallthrough: (SelectedBlockId, u64, u64),
    displacement: i64,
) -> ResolvedSelectedBlockLayout {
    ResolvedSelectedBlockLayout {
        block,
        offset,
        byte_count: 6,
        instructions: vec![ResolvedSelectedFormRow {
            instruction,
            alternative,
            offset,
            bytes: (near.bytes().to_vec()).into(),
            branch: Some(std::sync::Arc::new(
                machine_code::ResolvedBranchEvidence::Conditional(
                    machine_code::ResolvedConditionalBranchEvidence {
                        predicate,
                        source_block,
                        when_taken_edge: Some(EdgeId::new(taken.2).unwrap()),
                        when_taken_block: taken.0,
                        when_taken_offset: taken.1,
                        when_fallthrough_edge: Some(EdgeId::new(fallthrough.2).unwrap()),
                        when_fallthrough_block: fallthrough.0,
                        when_fallthrough_offset: fallthrough.1,
                        byte_displacement: displacement,
                        decoded_register_reads: std::sync::Arc::from([]),
                        decoded_effects: near.footprint().encoded.clone().into(),
                    },
                ),
            )),
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
        }],
    }
}

fn return_row(
    instruction: SelectedInstructionId,
    offset: u64,
    bytes: Vec<u8>,
) -> ResolvedSelectedFormRow {
    ResolvedSelectedFormRow {
        instruction,
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::ReturnScalar,
            variant: 0,
        },
        offset,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
    }
}

fn assert_near_branch_relaxes_to_the_short_form(
    source: ResolvedSelectedFunctionLayout,
    branch_block: usize,
    displacement: i64,
    short_bytes: [u8; 2],
    offsets: &[(usize, u64)],
) -> Vec<ResolvedSelectedFunctionLayout> {
    let physical = physical();
    assert_eq!(
        inspect_production_branch(&source, branch_block, 0, physical).unwrap(),
        (
            X86BranchRelaxationAttemptOutcome::SelectedForRelaxation,
            Some(displacement),
        )
    );
    let short =
        encode_x86_64_selected_short_nonzero_branch_form(physical, alternative(), displacement)
            .unwrap();
    let mut produced = vec![source.clone()];
    produced[0].blocks[branch_block].instructions[0].bytes = (short.bytes().to_vec()).into();
    reflow_production_functions(&mut produced, physical).unwrap();
    assert_eq!(source.byte_count - produced[0].byte_count, 4);
    assert_eq!(
        produced[0].blocks[branch_block].instructions[0].bytes,
        short_bytes
    );
    for &(block, offset) in offsets {
        assert_eq!(produced[0].blocks[block].offset, offset);
    }
    assert_eq!(
        produced[0].blocks[branch_block].instructions[0]
            .branch
            .as_deref()
            .and_then(machine_code::ResolvedBranchEvidence::as_conditional)
            .unwrap()
            .byte_displacement,
        displacement
    );
    assert_eq!(
        inspect_production_branch(&produced[0], branch_block, 0, physical).unwrap(),
        (X86BranchRelaxationAttemptOutcome::AlreadyShort, None)
    );
    produced
}

#[test]
fn changed_displacement_bytes_are_refused_against_the_issued_form() {
    let mut layout = function(1);
    let issued = machine_code::EncodedControlIndex::new(&control_rows(
        std::slice::from_ref(&layout),
        physical(),
    ))
    .unwrap();
    assert!(super::inspect_production_branch(&layout, 0, 0, &issued).is_ok());
    layout.blocks[0].instructions[0].bytes[2] ^= 1;
    assert_eq!(
        super::inspect_production_branch(&layout, 0, 0, &issued),
        Err(OptimizedX86BranchRelaxationError::X86_64(
            super::X86BranchFormError::EncodedFormMismatch
        ))
    );
}

#[test]
fn eligible_near_branch_shrinks_and_reflow_settles_on_the_short_form() {
    let mut produced = assert_near_branch_relaxes_to_the_short_form(
        function(127),
        0,
        127,
        [0x75, 0x7f],
        &[(1, 2), (2, 129)],
    );
    let fixed_point = produced.clone();
    reflow_production_functions(&mut produced, physical()).unwrap();
    assert_eq!(produced, fixed_point);
}

#[test]
fn u64_less_than_relaxation_uses_jb_and_changes_only_the_alternative_variant() {
    let physical = physical();
    let source = less_than_function(127);
    assert_eq!(source.blocks[0].instructions[0].bytes[..2], [0x0f, 0x82]);
    assert_eq!(source.blocks[0].instructions[0].alternative.variant, 0);
    assert_eq!(
        inspect_production_branch(&source, 0, 0, physical).unwrap(),
        (
            X86BranchRelaxationAttemptOutcome::SelectedForRelaxation,
            Some(127),
        )
    );
    let short_alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ConditionalBranchU64LessThan,
        variant: 1,
    };
    let short =
        encode_x86_64_selected_u64_less_than_branch_form(physical, short_alternative, 127).unwrap();
    let mut produced = vec![source.clone()];
    produced[0].blocks[0].instructions[0].alternative = short_alternative;
    produced[0].blocks[0].instructions[0].bytes = (short.bytes().to_vec()).into();
    reflow_production_functions(&mut produced, physical).unwrap();
    assert_eq!(source.byte_count - produced[0].byte_count, 4);
    assert_eq!(produced[0].blocks[0].instructions[0].bytes, [0x72, 0x7f]);
    assert_eq!(
        produced[0].blocks[0].instructions[0].alternative,
        short_alternative
    );
    assert_eq!(
        inspect_production_branch(&produced[0], 0, 0, physical).unwrap(),
        (X86BranchRelaxationAttemptOutcome::AlreadyShort, None)
    );
}

#[test]
fn i64_less_than_relaxation_uses_jl() {
    let physical = physical();
    let source = signed_less_than_function(127);
    assert_eq!(source.blocks[0].instructions[0].bytes[..2], [0x0f, 0x8c]);
    let short_alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ConditionalBranchI64LessThan,
        variant: 1,
    };
    let short =
        encode_x86_64_selected_i64_less_than_branch_form(physical, short_alternative, 127).unwrap();
    let mut produced = vec![source.clone()];
    produced[0].blocks[0].instructions[0].alternative = short_alternative;
    produced[0].blocks[0].instructions[0].bytes = (short.bytes().to_vec()).into();
    reflow_production_functions(&mut produced, physical).unwrap();
    assert_eq!(source.byte_count - produced[0].byte_count, 4);
    assert_eq!(produced[0].blocks[0].instructions[0].bytes, [0x7c, 0x7f]);
}

#[test]
fn branch_predicate_and_opcode_cannot_be_substituted() {
    let physical = physical();
    let mut less = less_than_function(1);
    less.blocks[0].instructions[0].alternative = alternative();
    less.blocks[0].instructions[0].bytes = (vec![0x0f, 0x85, 1, 0, 0, 0]).into();
    assert!(inspect_production_branch(&less, 0, 0, physical).is_err());

    let mut nonzero = function(1);
    nonzero.blocks[0].instructions[0].alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ConditionalBranchU64LessThan,
        variant: 0,
    };
    nonzero.blocks[0].instructions[0].bytes = (vec![0x0f, 0x82, 1, 0, 0, 0]).into();
    assert!(inspect_production_branch(&nonzero, 0, 0, physical).is_err());
}

#[test]
fn out_of_range_near_branch_is_no_change_attempt() {
    let physical = physical();
    let source = function(128);
    assert_eq!(
        inspect_production_branch(&source, 0, 0, physical).unwrap(),
        (
            X86BranchRelaxationAttemptOutcome::NearDisplacementOutsideI8,
            None,
        )
    );
}

#[test]
fn malformed_short_opcode_and_work_overrun_fail_closed() {
    let physical = physical();
    let mut source = function(1);
    source.blocks[0].instructions[0].bytes = (vec![0x74, 1]).into();
    assert!(matches!(
        inspect_production_branch(&source, 0, 0, physical),
        Err(OptimizedX86BranchRelaxationError::X86_64(_))
    ));
    source.blocks[0].instructions[0].bytes = (vec![0x0f, 0x85, 1]).into();
    assert!(matches!(
        inspect_production_branch(&source, 0, 0, physical),
        Err(OptimizedX86BranchRelaxationError::MalformedBranch(
            SelectedInstructionId(0)
        ))
    ));

    let mut usage = 0;
    assert_eq!(
        charge(&mut usage, 0, X86BranchRelaxationWorkAxis::Commits),
        Err(OptimizedX86BranchRelaxationError::BudgetExceeded(
            X86BranchRelaxationWorkAxis::Commits
        ))
    );
}

#[test]
fn non_x86_target_is_rejected_before_any_relaxation_work() {
    let physical = physical();
    assert_eq!(
        ensure_x86_target(NativeTarget::linux_arm64(), physical),
        Err(OptimizedX86BranchRelaxationError::UnsupportedTarget(
            NativeTarget::linux_arm64()
        ))
    );
}

struct IdentityFixture {
    roots: RevisionRoots,
    functions: Vec<ResolvedSelectedFunctionLayout>,
    action: X86BranchRelaxationAction,
    attempts: Vec<X86BranchRelaxationAttempt>,
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
    output_revision: X86BranchRelaxationRevisionIdentity,
}

impl IdentityFixture {
    fn new() -> Self {
        let roots = RevisionRoots {
            target: NativeTarget::linux_x64(),
        };
        let functions = vec![function(1)];
        let input = revision_identity(roots, &functions);
        Self {
            roots,
            functions,
            action: X86BranchRelaxationAction {
                iteration: 1,
                input,
                output: X86BranchRelaxationRevisionIdentity::from_bytes([5; 32]),
                instruction: SelectedInstructionId(0),
                old_offset: 0,
                new_offset: 0,
                old_displacement: 1,
                new_displacement: 1,
                old_bytes: vec![0x0f, 0x85, 1, 0, 0, 0],
                new_bytes: vec![0x75, 1],
            },
            attempts: vec![X86BranchRelaxationAttempt {
                iteration: 1,
                input,
                instruction: SelectedInstructionId(0),
                offset: 0,
                byte_displacement: 1,
                encoded_bytes: 6,
                outcome: X86BranchRelaxationAttemptOutcome::SelectedForRelaxation,
            }],
            budget: OptimizationWorkBudget::new(8, 8, 8, 8, 8).unwrap(),
            usage: OptimizationWorkUsage {
                rule_evaluations: 1,
                candidates: 1,
                validation_steps: 1,
                commits: 1,
                iterations: 2,
            },
            output_revision: X86BranchRelaxationRevisionIdentity::from_bytes([7; 32]),
        }
    }

    fn identity(
        &self,
        attempts: &[X86BranchRelaxationAttempt],
        actions: &[X86BranchRelaxationAction],
    ) -> X86BranchRelaxationIdentity {
        artifact_identity(
            self.roots,
            X86BranchRelaxationPolicy::X86RelaxConditionalBranchesToRel8,
            self.budget,
            self.usage,
            self.output_revision,
            attempts,
            actions,
            &self.functions,
        )
    }
}

#[test]
fn corrupted_action_changes_the_artifact_identity() {
    let fixture = IdentityFixture::new();
    let identity = fixture.identity(&fixture.attempts, std::slice::from_ref(&fixture.action));
    let mut corrupted = fixture.action.clone();
    corrupted.new_bytes = vec![0x74, 1];
    let corrupted_identity = fixture.identity(&fixture.attempts, std::slice::from_ref(&corrupted));
    assert_ne!(identity, corrupted_identity);
}

#[test]
fn backward_branch_at_the_i8_floor_relaxes_to_the_short_form() {
    assert_near_branch_relaxes_to_the_short_form(
        backward_conditional_function(126),
        1,
        -128,
        [0x75, 0x80],
        &[(1, 126), (2, 128)],
    );
}

#[test]
fn backward_branch_beyond_the_i8_floor_is_no_change() {
    let physical = physical();
    let source = backward_conditional_function(127);
    assert_eq!(
        inspect_production_branch(&source, 1, 0, physical).unwrap(),
        (
            X86BranchRelaxationAttemptOutcome::NearDisplacementOutsideI8,
            None,
        )
    );
}

#[test]
fn jump_whose_target_crosses_the_relaxed_branch_is_reencoded_by_reflow() {
    let physical = physical();
    let source = jump_across_branch_function(127);
    assert_eq!(
        inspect_production_branch(&source, 1, 0, physical).unwrap(),
        (
            X86BranchRelaxationAttemptOutcome::SelectedForRelaxation,
            Some(127),
        )
    );
    let jump_evidence = |function: &ResolvedSelectedFunctionLayout| match function.blocks[0]
        .instructions[0]
        .branch
        .as_deref()
    {
        Some(machine_code::ResolvedBranchEvidence::Jump(jump)) => jump.clone(),
        _ => panic!("the fixture row must carry jump evidence"),
    };
    assert_eq!(jump_evidence(&source).byte_displacement, 133);

    let short =
        encode_x86_64_selected_short_nonzero_branch_form(physical, alternative(), 127).unwrap();
    let mut produced = vec![source.clone()];
    produced[0].blocks[1].instructions[0].bytes = (short.bytes().to_vec()).into();
    reflow_production_functions(&mut produced, physical).unwrap();
    assert_eq!(source.byte_count - produced[0].byte_count, 4);
    let jump = jump_evidence(&produced[0]);
    assert_eq!(jump.target_offset, 134);
    assert_eq!(jump.byte_displacement, 129);
    assert_eq!(
        produced[0].blocks[0].instructions[0].bytes,
        [0xe9, 129, 0, 0, 0]
    );
}

#[test]
fn a_taken_block_absent_from_the_layout_is_rejected() {
    let physical = physical();
    let mut source = function(1);
    conditional_branch_mut(&mut source, 0, 0).when_taken_block = SelectedBlockId(99);
    assert_eq!(
        inspect_production_branch(&source, 0, 0, physical),
        Err(OptimizedX86BranchRelaxationError::MissingTargetBlock(
            SelectedBlockId(99)
        ))
    );
}

#[test]
fn a_fallthrough_that_is_not_the_next_block_is_rejected() {
    let physical = physical();
    let mut functions = vec![function(1)];
    conditional_branch_mut(&mut functions[0], 0, 0).when_fallthrough_block = SelectedBlockId(2);
    assert_eq!(
        reflow_production_functions(&mut functions, physical),
        Err(OptimizedX86BranchRelaxationError::BranchFallthroughMismatch(SelectedInstructionId(0)))
    );
}

#[test]
fn drifted_recorded_branch_effects_are_rejected() {
    let physical = physical();
    let mut functions = vec![function(1)];
    std::sync::Arc::make_mut(
        &mut conditional_branch_mut(&mut functions[0], 0, 0).decoded_effects,
    )
    .control = MachineEncodedControlEffect::FallThroughV1;
    assert_eq!(
        reflow_production_functions(&mut functions, physical),
        Err(OptimizedX86BranchRelaxationError::BranchEffectsMismatch(
            SelectedInstructionId(0)
        ))
    );
}

#[test]
fn corrupted_attempt_outcome_changes_the_artifact_identity() {
    let fixture = IdentityFixture::new();
    let identity = fixture.identity(&fixture.attempts, &[]);
    let mut corrupted_attempts = fixture.attempts.clone();
    corrupted_attempts[0].outcome = X86BranchRelaxationAttemptOutcome::AlreadyShort;
    let corrupted_identity = fixture.identity(&corrupted_attempts, &[]);
    assert_ne!(identity, corrupted_identity);
}

fn branch_chain_function(
    branch_count: u32,
    padding_bytes: usize,
) -> ResolvedSelectedFunctionLayout {
    let physical = physical();
    let padding = SelectedBlockId(branch_count);
    let taken = SelectedBlockId(branch_count + 1);
    let padding_offset = u64::from(branch_count) * 6;
    let taken_offset = padding_offset + u64::try_from(padding_bytes).unwrap();
    let mut blocks = Vec::new();
    for index in 0..branch_count {
        let offset = u64::from(index) * 6;
        let displacement = i64::try_from(taken_offset - offset - 6).unwrap();
        let near =
            encode_x86_64_selected_nonzero_branch_form(physical, alternative(), displacement)
                .unwrap();
        let fallthrough = if index + 1 == branch_count {
            padding
        } else {
            SelectedBlockId(index + 1)
        };
        blocks.push(near_conditional_block(
            SelectedBlockId(index),
            offset,
            SelectedInstructionId(index),
            alternative(),
            ResolvedConditionalBranchPredicate::NonZeroV1,
            &near,
            SelectedBlockId(index),
            (taken, taken_offset, u64::from(index) * 2 + 1),
            (fallthrough, offset + 6, u64::from(index) * 2 + 2),
            displacement,
        ));
    }
    blocks.push(padding_block(
        padding,
        padding_offset,
        SelectedInstructionId(branch_count),
        padding_bytes,
    ));
    blocks.push(return_block(
        taken,
        taken_offset,
        SelectedInstructionId(branch_count + 1),
    ));
    ResolvedSelectedFunctionLayout {
        machine: MachineId::new(1).unwrap(),
        byte_count: taken_offset + 1,
        blocks,
    }
}

fn sweep_roots() -> RevisionRoots {
    RevisionRoots {
        target: NativeTarget::linux_x64(),
    }
}

fn sweep_budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1_000, 1_000, 1_000, 1_000, 1_000).unwrap()
}

fn branch_bytes(functions: &[ResolvedSelectedFunctionLayout]) -> String {
    functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
        .filter(|row| row.branch.is_some())
        .map(|row| {
            row.bytes
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn sweep_report(functions: Vec<ResolvedSelectedFunctionLayout>) -> String {
    let production = relax(&baseline(functions), sweep_budget(), false).unwrap();
    format!(
        "sweeps={} commits={} branches={}",
        production.usage.iterations,
        production.usage.commits,
        branch_bytes(production.functions())
    )
}

#[test]
fn ordinary_and_audited_relaxation_share_layout_and_work_limits() {
    use X86BranchRelaxationWorkAxis::*;
    // Three sweeps narrow the chain. The separate rel32 stays one byte beyond rel8.
    let source = baseline(vec![branch_chain_function(3, 118), function(128)]);
    let ordinary = relax(&source, sweep_budget(), false).unwrap();
    let audited = relax(&source, sweep_budget(), true).unwrap();
    assert!(ordinary.audit.is_none());
    let history = audited.audit.as_ref().unwrap();
    assert_eq!(history.attempts.len(), 12);
    assert_eq!(history.actions.len(), 3);
    assert_eq!(ordinary.layout, audited.layout);
    assert_eq!(
        branch_bytes(ordinary.functions()),
        "757a 7578 7576 0f8580000000"
    );
    assert_eq!(ordinary.usage, audited.usage);
    let usage = OptimizationWorkUsage {
        rule_evaluations: 12,
        candidates: 3,
        validation_steps: 3,
        commits: 3,
        iterations: 3,
    };
    assert_eq!(ordinary.usage, usage);
    assert_eq!(
        encoding_admission::layout::relaxation::validate_optimized_x86_branch_relaxation(
            physical(),
            &source,
            &ordinary
        ),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
    for (axis, limits) in [
        (RuleEvaluations, [11, 3, 3, 3, 3]),
        (Candidates, [12, 2, 3, 3, 3]),
        (ValidationSteps, [12, 3, 2, 3, 3]),
        (Commits, [12, 3, 3, 2, 3]),
        (Iterations, [12, 3, 3, 3, 2]),
    ] {
        let [rules, candidates, validation, commits, iterations] = limits;
        let budget =
            OptimizationWorkBudget::new(rules, candidates, validation, commits, iterations)
                .unwrap();
        for audit in [false, true] {
            assert_eq!(
                relax(&source, budget, audit),
                Err(OptimizedX86BranchRelaxationError::BudgetExceeded(axis))
            );
        }
    }
}

#[test]
fn retained_relaxation_record_rejects_changed_roots_trace_and_layout() {
    use encoding_admission::layout::relaxation::validate_optimized_x86_branch_relaxation;
    let baseline = baseline(vec![function(1)]);
    let physical = physical();
    let record = relax(&baseline, sweep_budget(), true).unwrap();
    let forms =
        machine_code::EncodedControlIndex::new(&control_rows(baseline.functions(), physical))
            .unwrap();
    let check_output = |output: &machine_code::ResolvedMachineLayout| {
        encoding_admission::layout::relaxation::validate_layout_transition(
            &baseline,
            output,
            std::slice::from_ref(&forms),
        )
    };
    assert_eq!(check_output(record.layout()), Ok(()));
    let reject = |change: fn(&mut machine_code::ResolvedMachineLayout)| {
        let mut output = record.layout().clone();
        change(&mut output);
        assert_eq!(
            check_output(&output),
            Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
        );
    };
    reject(|out| out.functions[0].blocks[0].instructions[0].bytes[0] ^= 1);
    reject(|out| out.functions[0].blocks[0].instructions[0].bytes[1] ^= 1);
    reject(|out| out.functions[0].blocks[1].offset += 1);
    reject(|out| out.functions[0].byte_count += 1);
    reject(|out| {
        let row = &mut out.functions[0].blocks[0].instructions[0];
        let Some(machine_code::ResolvedBranchEvidence::Conditional(branch)) =
            row.branch.as_mut().map(std::sync::Arc::make_mut)
        else {
            panic!("expected a conditional")
        };
        branch.when_taken_edge = Some(EdgeId::new(999).unwrap());
    });

    let verify = |candidate: &machine_code::layout::X86BranchRelaxationRecord| {
        validate_optimized_x86_branch_relaxation(physical, &baseline, candidate)
    };
    assert_eq!(verify(&record), Ok(()));

    // A record that started from other rows does not belong to this baseline.
    let mut other_baseline = baseline.clone();
    other_baseline.functions[0].blocks[0].instructions[0].bytes[2] ^= 1;
    assert_eq!(
        validate_optimized_x86_branch_relaxation(physical, &other_baseline, &record),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
    // A record whose machine plan names another selected program does not
    // belong to this baseline.
    let mut changed = record.clone();
    let mut other_machine = (**machine_code::test_support::placeholder_machine()).clone();
    other_machine.selected = selected_instructions::test_support::placeholder_plan(99);
    let other_machine = std::sync::Arc::new(other_machine);
    changed.machine = post_allocation_machine::PostAllocationMachinePlanHandle::of(&other_machine);
    assert_eq!(
        verify(&changed),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
    // A record naming another machine plan does not belong to this baseline.
    let mut changed = record.clone();
    let mut other_machine = (**machine_code::test_support::placeholder_machine()).clone();
    other_machine.rows = post_allocation_machine::MachineRows::from_editable(&[
        post_allocation_machine::editable::EditableFunction {
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            blocks: Vec::new(),
        },
    ]);
    let other_machine = std::sync::Arc::new(other_machine);
    changed.machine = post_allocation_machine::PostAllocationMachinePlanHandle::of(&other_machine);
    assert_eq!(
        verify(&changed),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
    let mut changed = record.clone();
    std::sync::Arc::make_mut(changed.audit.as_mut().unwrap()).actions[0].new_bytes[1] ^= 1;
    assert_eq!(
        verify(&changed),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
    let mut changed = record;
    std::sync::Arc::make_mut(&mut changed.layout).functions[0].blocks[0].instructions[0].bytes
        [1] ^= 1;
    assert_eq!(
        verify(&changed),
        Err(OptimizedX86BranchRelaxationError::ArtifactMismatch)
    );
}

#[test]
fn one_sweep_narrows_every_admissible_branch_in_the_chain() {
    assert_eq!(
        sweep_report(vec![branch_chain_function(3, 100)]),
        "sweeps=2 commits=3 branches=7568 7566 7564"
    );
}

#[test]
fn a_branch_admitted_only_after_the_batch_narrows_in_a_later_sweep() {
    assert_eq!(
        sweep_report(vec![branch_chain_function(3, 118)]),
        "sweeps=3 commits=3 branches=757a 7578 7576"
    );
}

#[test]
fn a_chain_with_nothing_admissible_costs_one_declining_sweep() {
    assert_eq!(
        sweep_report(vec![branch_chain_function(1, 200)]),
        "sweeps=1 commits=0 branches=0f85c8000000"
    );
}

#[test]
fn a_ten_branch_chain_settles_in_two_sweeps() {
    assert_eq!(
        sweep_report(vec![branch_chain_function(10, 40)]),
        "sweeps=2 commits=10 branches=753a 7538 7536 7534 7532 7530 752e 752c 752a 7528"
    );
}

#[test]
fn a_mixed_roster_of_every_branch_shape_reaches_one_fixed_point() {
    assert_eq!(
        sweep_report(vec![
            function(1),
            less_than_function(1),
            signed_less_than_function(1),
            backward_conditional_function(126),
            jump_across_branch_function(1),
            branch_chain_function(4, 90),
        ]),
        "sweeps=2 commits=9 branches=7501 7201 7c01 7580 e903000000 7501 7560 755e 755c 755a"
    );
}

fn threading_fixture(has_move: bool, cycle: bool) -> machine_code::ResolvedMachineLayout {
    use machine_code::ResolvedBranchEvidence::Jump;
    let mut f = jump_across_branch_function(3);
    let mut intermediate = f.blocks[0].clone();
    let relay = SelectedBlockId(17);
    intermediate.block = relay;
    let outgoing = &mut intermediate.instructions[0];
    outgoing.instruction = SelectedInstructionId(17);
    let Some(Jump(edge)) = outgoing.branch.as_mut().map(std::sync::Arc::make_mut) else {
        unreachable!()
    };
    edge.source_block = relay;
    if cycle {
        edge.target_block = SelectedBlockId(0);
    }
    if has_move {
        intermediate.instructions.insert(
            0,
            return_row(SelectedInstructionId(18), 0, vec![0x89, 0xd8]),
        );
    }
    let Some(Jump(entry)) = f.blocks[0].instructions[0]
        .branch
        .as_mut()
        .map(std::sync::Arc::make_mut)
    else {
        unreachable!()
    };
    entry.target_block = relay;
    conditional_branch_mut(&mut f, 1, 0).when_taken_block = relay;
    f.blocks.push(intermediate);
    reflow_production_functions(std::slice::from_mut(&mut f), physical()).unwrap();
    baseline(vec![f])
}

#[test]
fn jump_threading_redirects_taken_edges_and_rejects_forged_branch_bytes() {
    let before = threading_fixture(false, false);
    let forms =
        [
            machine_code::EncodedControlIndex::new(&control_rows(&before.functions, physical()))
                .unwrap(),
        ];
    let mut result = before.clone();
    let budget = sweep_budget();
    let usage = crate::jump_threading::thread(&mut result.functions, &forms, budget).unwrap();
    assert_eq!(usage.commits, 2);
    let check = |layout: &machine_code::ResolvedMachineLayout| {
        encoding_admission::layout::jump_threading::validate(&before, layout, &forms, budget, usage)
    };
    check(&result).unwrap();
    let rows = &result.functions[0].blocks;
    let Some(machine_code::ResolvedBranchEvidence::Jump(jump)) =
        rows[0].instructions[0].branch.as_deref()
    else {
        unreachable!()
    };
    assert_eq!(jump.target_block, SelectedBlockId(3));
    let cond = rows[1].instructions[0]
        .branch
        .as_deref()
        .unwrap()
        .as_conditional()
        .unwrap();
    assert_eq!(cond.when_taken_block, SelectedBlockId(3));
    assert_eq!(cond.when_fallthrough_block, SelectedBlockId(2));
    result.functions[0].blocks[0].instructions[0].bytes[1] ^= 1;
    assert!(check(&result).is_err());
}

#[test]
fn jump_threading_preserves_elided_entry_to_a_relay() {
    let mut before = threading_fixture(false, false);
    let function = &mut before.functions[0];
    let relay = function.blocks.pop().unwrap();
    function.blocks.insert(1, relay);
    function.blocks[0].instructions[0].bytes.clear();
    reflow_production_functions(std::slice::from_mut(function), physical()).unwrap();
    let forms =
        [
            machine_code::EncodedControlIndex::new(&control_rows(&before.functions, physical()))
                .unwrap(),
        ];
    let mut result = before.clone();
    let budget = sweep_budget();
    let usage = crate::jump_threading::thread(&mut result.functions, &forms, budget).unwrap();
    // The conditional can bypass the relay. The zero-width entry must still fall into it.
    assert_eq!(usage.commits, 1);
    assert_eq!(before.functions[0].blocks[0], result.functions[0].blocks[0]);
    let check = |layout: &machine_code::ResolvedMachineLayout| {
        encoding_admission::layout::jump_threading::validate(&before, layout, &forms, budget, usage)
    };
    check(&result).unwrap();
    result.functions[0].blocks[0].instructions[0]
        .bytes
        .push(0x90);
    assert!(check(&result).is_err());
}

#[test]
fn jump_threading_preserves_blocks_with_a_move_and_branches_entering_cycles() {
    for (has_move, cycle) in [(true, false), (false, true)] {
        let before = threading_fixture(has_move, cycle);
        let forms =
            [
                machine_code::EncodedControlIndex::new(&control_rows(
                    &before.functions,
                    physical(),
                ))
                .unwrap(),
            ];
        let mut result = before.clone();
        let budget = sweep_budget();
        let usage = crate::jump_threading::thread(&mut result.functions, &forms, budget).unwrap();
        assert_eq!(usage.commits, 0);
        assert_eq!(before, result);
        encoding_admission::layout::jump_threading::validate(
            &before, &result, &forms, budget, usage,
        )
        .unwrap();
    }
}

#[test]
fn elision_preserves_the_edge_and_reflows_only_a_jump_to_the_next_block() {
    use machine_code::ResolvedBranchEvidence::Jump;
    let mut function = jump_across_branch_function(3);
    let Some(Jump(jump)) = function.blocks[0].instructions[0]
        .branch
        .as_mut()
        .map(std::sync::Arc::make_mut)
    else {
        unreachable!()
    };
    jump.target_block = SelectedBlockId(1);
    reflow_production_functions(std::slice::from_mut(&mut function), physical()).unwrap();
    let before = baseline(vec![function, jump_across_branch_function(3)]);
    let controls: Vec<_> = before
        .functions
        .iter()
        .map(|function| {
            machine_code::EncodedControlIndex::new(&control_rows(
                std::slice::from_ref(function),
                physical(),
            ))
            .unwrap()
        })
        .collect();
    let mut after = before.clone();
    let budget = sweep_budget();
    let usage = crate::x86_fallthrough::elide(&mut after.functions, &controls, budget).unwrap();
    assert_eq!(usage.commits, 1);
    assert_eq!(after.functions[1], before.functions[1]);
    let function = &after.functions[0];
    assert_eq!(function.byte_count + 5, before.functions[0].byte_count);
    assert_eq!(function.blocks[0].byte_count, 0);
    let row = &function.blocks[0].instructions[0];
    let Some(Jump(jump)) = row.branch.as_deref() else {
        unreachable!()
    };
    assert_eq!(jump.target_edge, Some(EdgeId::new(3).unwrap()));
    assert_eq!(row.offset, function.blocks[1].offset);
    let check = |layout: &machine_code::ResolvedMachineLayout| {
        encoding_admission::layout::x86_fallthrough::validate(
            &before, layout, &controls, budget, usage,
        )
    };
    check(&after).unwrap();
    assert!(check(&before).is_err());
    after.functions[0].blocks[1].instructions[0].bytes[2] ^= 1;
    assert!(check(&after).is_err());
}

#[test]
fn branch_relaxation_and_reflow_agree_for_sparse_sorted_and_unsorted_block_ids() {
    let mut sparse_sorted = branch_chain_function(3, 100);
    let remap_block = |id: SelectedBlockId| SelectedBlockId((id.0 + 1) * 10);
    for block in &mut sparse_sorted.blocks {
        block.block = remap_block(block.block);
        for row in &mut block.instructions {
            if let Some(branch) = row.branch.as_mut().map(std::sync::Arc::make_mut) {
                match branch {
                    machine_code::ResolvedBranchEvidence::Jump(jump) => {
                        jump.source_block = remap_block(jump.source_block);
                        jump.target_block = remap_block(jump.target_block);
                    }
                    machine_code::ResolvedBranchEvidence::Conditional(cond) => {
                        cond.source_block = remap_block(cond.source_block);
                        cond.when_taken_block = remap_block(cond.when_taken_block);
                        cond.when_fallthrough_block = remap_block(cond.when_fallthrough_block);
                    }
                }
            }
        }
    }
    assert!(sparse_sorted.blocks.is_sorted_by_key(|block| block.block));
    reflow_production_functions(std::slice::from_mut(&mut sparse_sorted), physical()).unwrap();
    assert_eq!(
        sweep_report(vec![sparse_sorted.clone()]),
        "sweeps=2 commits=3 branches=7568 7566 7564"
    );

    // Permute block IDs so the block slice is unsorted while preserving physical layout order.
    let mut unsorted = sparse_sorted;
    let invert_block = |id: SelectedBlockId| SelectedBlockId(1000 - id.0);
    for block in &mut unsorted.blocks {
        block.block = invert_block(block.block);
        for row in &mut block.instructions {
            if let Some(branch) = row.branch.as_mut().map(std::sync::Arc::make_mut) {
                match branch {
                    machine_code::ResolvedBranchEvidence::Jump(jump) => {
                        jump.source_block = invert_block(jump.source_block);
                        jump.target_block = invert_block(jump.target_block);
                    }
                    machine_code::ResolvedBranchEvidence::Conditional(cond) => {
                        cond.source_block = invert_block(cond.source_block);
                        cond.when_taken_block = invert_block(cond.when_taken_block);
                        cond.when_fallthrough_block = invert_block(cond.when_fallthrough_block);
                    }
                }
            }
        }
    }
    assert!(!unsorted.blocks.is_sorted_by_key(|block| block.block));
    reflow_production_functions(std::slice::from_mut(&mut unsorted), physical()).unwrap();
    assert_eq!(
        sweep_report(vec![unsorted]),
        "sweeps=2 commits=3 branches=7568 7566 7564"
    );
}

#[test]
fn jump_threading_handles_sparse_sorted_blocks_and_missing_target_errors() {
    let mut before = threading_fixture(false, false);
    let remap_block = |id: SelectedBlockId| SelectedBlockId((id.0 + 1) * 10);
    for block in &mut before.functions[0].blocks {
        block.block = remap_block(block.block);
        for row in &mut block.instructions {
            if let Some(branch) = row.branch.as_mut().map(std::sync::Arc::make_mut) {
                match branch {
                    machine_code::ResolvedBranchEvidence::Jump(jump) => {
                        jump.source_block = remap_block(jump.source_block);
                        jump.target_block = remap_block(jump.target_block);
                    }
                    machine_code::ResolvedBranchEvidence::Conditional(cond) => {
                        cond.source_block = remap_block(cond.source_block);
                        cond.when_taken_block = remap_block(cond.when_taken_block);
                        cond.when_fallthrough_block = remap_block(cond.when_fallthrough_block);
                    }
                }
            }
        }
    }
    assert!(before.functions[0].blocks.is_sorted_by_key(|b| b.block));
    let forms =
        [
            machine_code::EncodedControlIndex::new(&control_rows(&before.functions, physical()))
                .unwrap(),
        ];
    let mut result = before.clone();
    let budget = sweep_budget();
    let usage = crate::jump_threading::thread(&mut result.functions, &forms, budget).unwrap();
    assert_eq!(usage.commits, 2);
    encoding_admission::layout::jump_threading::validate(&before, &result, &forms, budget, usage)
        .unwrap();

    // Missing target block on the forwarding path must fail closed with MissingTargetBlock.
    let missing = SelectedBlockId(999);
    let mut broken = before;
    let Some(machine_code::ResolvedBranchEvidence::Jump(jump)) = broken.functions[0].blocks[0]
        .instructions[0]
        .branch
        .as_mut()
        .map(std::sync::Arc::make_mut)
    else {
        unreachable!()
    };
    jump.target_block = missing;
    assert_eq!(
        crate::jump_threading::thread(&mut broken.functions, &forms, budget),
        Err(OptimizedX86BranchRelaxationError::MissingTargetBlock(
            missing
        ))
    );
}
