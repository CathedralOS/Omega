// Unit tests verifying block-order derivation, x86-64 short-branch relaxation, AArch64 imm19 widening, and trampoline threading in layout validation.

use encoding_admission::layout::{derive_order, validate_function, validate_row};

#[cfg(test)]
mod order_tests {
    fn derive_order(
        function: &selected_instructions::SelectedFunction,
        policy: crate::SelectedFunctionLayoutPolicy,
    ) -> Result<
        Vec<&selected_instructions::SelectedBlock>,
        crate::OptimizedResolvedSelectedFormLayoutError,
    > {
        crate::order_suite::projected_order(function, policy, super::derive_order)
    }
    crate::order_suite::order_suite!(derive_order);
}

#[cfg(test)]
mod tests {
    use isa_aarch64::{
        encode_aarch64_selected_conditional_branch_form, encode_aarch64_selected_jump_form,
    };
    use machine_code::{
        DeferredControlEncodingReason, SelectedFormDecodedFootprint, SelectedFormEncodingRow,
        SelectedFormEncodingState, SelectedFormMachineDisposition,
    };
    use post_allocation_machine::{
        PostAllocationMachineFunction, PostAllocationMachineInstruction,
    };
    use selected_instructions::{
        MachineAlternative, MachineAlternativeApplicability, MachineAlternativeFamily,
        MachineAlternativeKey, MachineLatencyKnowledge, MachineSizeKnowledge, SelectedBlock,
        SelectedFunction, SelectedInstruction, SelectedInstructionKind, SelectedTerminator,
    };
    use semantic_vocabulary::EdgeId;
    use target::Architecture;

    fn validate_function(
        architecture: Architecture,
        selected: &SelectedFunction,
        machine: &PostAllocationMachineFunction,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        policy: SelectedFunctionLayoutPolicy,
        rows: &mut std::slice::Iter<'_, SelectedFormEncodingRow>,
        candidate: &ResolvedSelectedFunctionLayout,
        encoded: &machine_code::SelectedFormEncodedRowStore,
        short: bool,
    ) -> Result<(), crate::OptimizedResolvedSelectedFormLayoutError> {
        use encoding_admission::layout_requirements::*;
        super::validate_function(
            architecture,
            &prepare_function_control(selected),
            &prepare_function_alternatives(machine),
            physical,
            policy,
            rows,
            candidate,
            encoded,
            short,
        )
    }
    fn validate_row(
        architecture: Architecture,
        block: &SelectedBlock,
        instruction: &SelectedInstruction,
        machine: &PostAllocationMachineInstruction,
        pre: &SelectedFormEncodingRow,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        offset: u64,
        offsets: &[(selected_instructions::SelectedBlockId, u64)],
        candidate: &crate::ResolvedSelectedFormRow,
        widened: bool,
        encoded: &machine_code::SelectedFormEncodedRowStore,
        short: bool,
    ) -> Result<(), crate::OptimizedResolvedSelectedFormLayoutError> {
        use encoding_admission::layout_requirements::*;
        let block_offsets =
            encoding_admission::layout::geometry::BlockTable::from_entries(offsets.iter().copied());
        super::validate_row(
            architecture,
            &prepare_block_control(block),
            &prepare_row_control(instruction),
            &prepare_alternative(machine),
            pre,
            physical,
            offset,
            &block_offsets,
            &encoding_admission::layout::geometry::BaselineBranchTargets::default(),
            candidate,
            widened,
            encoded,
            short,
        )
    }
    use crate::order_suite::{block_with, branch, function_from_blocks, instruction, successor};
    fn layout<'machine>(
        architecture: Architecture,
        selected: &SelectedFunction,
        rows: &[SelectedFormEncodingRow],
        machine: impl Iterator<Item = PostAllocationMachineInstruction<'machine>>,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        policy: SelectedFunctionLayoutPolicy,
        encoded: &machine_code::SelectedFormEncodedRowStore,
    ) -> Result<ResolvedSelectedFunctionLayout, crate::OptimizedResolvedSelectedFormLayoutError>
    {
        use encoding_admission::layout::geometry::InstructionRows;
        use encoding_admission::layout_requirements::*;
        let rows = InstructionRows::new(rows.iter().map(|row| (row.instruction, row))).unwrap();
        let requirements: Vec<_> = machine.map(|row| prepare_alternative(&row)).collect();
        let alternatives =
            InstructionRows::new(requirements.iter().map(|row| (row.instruction, row))).unwrap();
        let function = prepare_function_control(selected);
        let alt_rows = InstructionRows::new(
            alternatives
                .rows()
                .iter()
                .map(|(id, row)| (*id, &*row.alternative)),
        )
        .unwrap();
        let _ = physical;
        let mut order_scratch = crate::ordinary::OrdinaryOrderScratch::default();
        let mut branch_effects = Vec::new();
        let mut branch_reads = Vec::new();
        order_scratch.layout(
            &crate::ordinary::OrdinaryLayoutInputs {
                architecture,
                function: &function,
                pre_rows: &rows,
                machine_rows: &alt_rows,
                policy,
                encoded,
            },
            &mut crate::ordinary::BranchInternTables {
                effects: &mut branch_effects,
                reads: &mut branch_reads,
            },
        )
    }
    use crate::{
        ResolvedBranchEvidence, ResolvedSelectedFunctionLayout, SelectedFunctionLayoutPolicy,
    };

    // AArch64 `b.cond` encodes a signed 19-bit word offset (+/-1 MiB, or 2^18 instructions),
    // so (2^18 + 4) four-byte instructions forces widening to an inverted skip plus `b`.
    const PAD_BEYOND_IMM19: usize = (1 << 18) + 4;

    fn jump(source: u32, destination: u32) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: instruction(source, SelectedInstructionKind::Jump),
            successor: successor(destination),
        }
    }

    fn returned(source: u32) -> SelectedTerminator {
        SelectedTerminator::Return {
            instruction: instruction(source, SelectedInstructionKind::ReturnUnit),
            psi_return_edge: EdgeId::new(u64::from(source) + 1).unwrap(),
        }
    }

    fn block(id: u32, terminator: SelectedTerminator) -> SelectedBlock {
        block_with(id, Vec::new(), terminator)
    }

    fn physical() -> &'static register_model::ValidatedPhysicalRegisterModel {
        isa_aarch64::validated_aarch64_physical_register_model()
    }

    fn branch_alternative() -> MachineAlternative {
        let physical = physical();
        let key = MachineAlternativeKey {
            family: MachineAlternativeFamily::ConditionalBranchNonZero,
            variant: 0,
        };
        let encoded = encode_aarch64_selected_conditional_branch_form(
            physical,
            key,
            MachineAlternativeFamily::ConditionalBranchNonZero,
            isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1,
            8,
        )
        .unwrap();
        MachineAlternative {
            key,
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(8),
            },
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: encoded.footprint().encoded.clone(),
        }
    }

    fn jump_alternative() -> MachineAlternative {
        let physical = physical();
        let key = MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        };
        let encoded = encode_aarch64_selected_jump_form(physical, key, 4).unwrap();
        MachineAlternative {
            key,
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(4),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: encoded.footprint().encoded.clone(),
        }
    }

    fn plain_alternative() -> MachineAlternative {
        MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::CopyI64,
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(4),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: branch_alternative().encoded,
        }
    }

    fn row_alternative(
        instruction: &SelectedInstruction,
        alternatives: &Alternatives,
    ) -> MachineAlternativeKey {
        alternatives.of(instruction).key
    }

    fn footprint(alternatives: &Alternatives) -> SelectedFormDecodedFootprint {
        SelectedFormDecodedFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            implicit_defs: Vec::new(),
            implicit_clobbers: Vec::new(),
            encoded: alternatives.plain.encoded.clone(),
        }
    }

    fn encoded_row(
        instruction: &SelectedInstruction,
        footprint: &SelectedFormDecodedFootprint,
        encoded: &mut machine_code::SelectedFormEncodedRowStore,
    ) -> SelectedFormEncodingRow {
        let (code, interned) = encoded.intern(&[0; 4], footprint.clone());
        SelectedFormEncodingRow {
            instruction: instruction.id,
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::CopyI64,
                variant: 0,
            },
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::Encoded,
            address: machine_code::SelectedFormAddressHandle::default(),
            code,
            footprint: interned,
        }
    }

    fn control_templates(
        key: MachineAlternativeKey,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        architecture: target::Architecture,
    ) -> machine_code::EncodedControlAlternatives {
        use machine_code::{
            BranchDisplacementField as Field, EncodedBranchAlternative, EncodedControlAlternatives,
        };
        macro_rules! form {
            ($encoded:expr, $key:expr, $field:expr, $offset:expr, $reference:expr) => {{
                let encoded = $encoded.unwrap();
                let fp = encoded.footprint();
                EncodedBranchAlternative {
                    alternative: $key,
                    bytes: encoded.bytes().to_vec(),
                    field: $field,
                    field_offset: $offset,
                    reference_offset: $reference,
                    footprint: SelectedFormDecodedFootprint {
                        register_reads: fp.register_reads.clone(),
                        register_writes: fp.register_writes.clone(),
                        implicit_defs: fp.encoded.implicit_unit_defs.clone(),
                        implicit_clobbers: fp.encoded.implicit_unit_clobbers.clone(),
                        encoded: fp.encoded.clone(),
                    },
                }
            }};
        }
        match architecture {
            target::Architecture::Aarch64 if key.family == MachineAlternativeFamily::Jump => {
                EncodedControlAlternatives {
                    baseline: form!(
                        encode_aarch64_selected_jump_form(physical, key, 0),
                        key,
                        Field::Aarch64Branch26,
                        0,
                        0
                    ),
                    widened: None,
                    shortened: None,
                }
            }
            target::Architecture::Aarch64 => EncodedControlAlternatives {
                baseline: form!(
                    encode_aarch64_selected_conditional_branch_form(
                        physical,
                        key,
                        key.family,
                        isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1,
                        0
                    ),
                    key,
                    Field::Aarch64Conditional19,
                    0,
                    0
                ),
                widened: Some(form!(
                    encode_aarch64_selected_conditional_branch_form(
                        physical,
                        key,
                        key.family,
                        isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1,
                        4
                    ),
                    key,
                    Field::Aarch64Branch26,
                    4,
                    4
                )),
                shortened: None,
            },
            target::Architecture::X86_64 => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "test fixture encodes only conditional branch MachineAlternativeFamily variants"
                )]
                let encode = |key: MachineAlternativeKey, short| match key.family {
                    MachineAlternativeFamily::ConditionalBranchNonZero if short => {
                        isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchNonZero => {
                        isa_x86_64::encode_x86_64_selected_nonzero_branch_form(physical, key, 0)
                    }
                    MachineAlternativeFamily::ConditionalBranchZero if short => {
                        isa_x86_64::encode_x86_64_selected_short_zero_branch_form(physical, key, 0)
                    }
                    MachineAlternativeFamily::ConditionalBranchZero => {
                        isa_x86_64::encode_x86_64_selected_zero_branch_form(physical, key, 0)
                    }
                    MachineAlternativeFamily::ConditionalBranchU64LessThan => {
                        isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchI64LessThan => {
                        isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual => {
                        isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual => {
                        isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchU64LessOrEqual => {
                        isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    MachineAlternativeFamily::ConditionalBranchU64GreaterThan => {
                        isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    _ => panic!("fixture requires a conditional branch"),
                };
                let short = MachineAlternativeKey {
                    variant: u32::from(!matches!(
                        key.family,
                        MachineAlternativeFamily::ConditionalBranchNonZero
                            | MachineAlternativeFamily::ConditionalBranchZero
                    )),
                    ..key
                };
                EncodedControlAlternatives {
                    baseline: form!(encode(key, false), key, Field::Relative32, 2, 6),
                    shortened: Some(form!(encode(short, true), short, Field::Relative8, 1, 2)),
                    widened: None,
                }
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("native-only layout validation test")
            }
        }
    }

    fn deferred_row(
        instruction: &SelectedInstruction,
        alternatives: &Alternatives,
    ) -> SelectedFormEncodingRow {
        SelectedFormEncodingRow {
            instruction: instruction.id,
            alternative: row_alternative(instruction, alternatives),
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives: std::sync::Arc::new(control_templates(
                    row_alternative(instruction, alternatives),
                    physical(),
                    target::Architecture::Aarch64,
                )),
            },
            address: machine_code::SelectedFormAddressHandle::default(),
            code: machine_code::SelectedFormEncodedByteSpan::default(),
            footprint: machine_code::SelectedFormDecodedFootprintHandle::default(),
        }
    }

    fn terminator_row(terminator: &SelectedTerminator) -> &SelectedInstruction {
        selected_instructions::terminator_instruction(terminator)
    }

    fn machine_row(
        instruction: &SelectedInstruction,
        alternative: &MachineAlternative,
    ) -> post_allocation_machine::editable::EditableInstruction {
        post_allocation_machine::editable::EditableInstruction {
            instruction: instruction.id,
            alternative: std::sync::Arc::new(alternative.clone()),
            operands: Vec::new(),
            address: None,
            implicit_unit_uses: register_model::RegisterUnitList::new(),
            implicit_unit_defs: register_model::RegisterUnitList::new(),
            implicit_unit_clobbers: register_model::RegisterUnitList::new(),
            unit_uses: register_model::RegisterUnitList::new(),
            unit_defs: register_model::RegisterUnitList::new(),
            unit_clobbers: register_model::RegisterUnitList::new(),
        }
    }

    fn pre_layout_rows(
        function: &SelectedFunction,
        footprint: &SelectedFormDecodedFootprint,
        alternatives: &Alternatives,
        encoded: &mut machine_code::SelectedFormEncodedRowStore,
    ) -> Vec<SelectedFormEncodingRow> {
        let mut rows = Vec::new();
        for block in &function.blocks {
            for instruction in &block.instructions {
                rows.push(encoded_row(instruction, footprint, encoded));
            }
            let terminator = terminator_row(&block.terminator);
            rows.push(match &block.terminator {
                SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | selected_instructions::conditional_branch_less_pair_pattern!(..)
                | selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(..)
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Jump { .. } => deferred_row(terminator, alternatives),
                selected_instructions::terminator_no_successor_pattern!(..) => {
                    encoded_row(terminator, footprint, encoded)
                }
            });
        }
        rows
    }

    fn machine_function(
        function: &SelectedFunction,
        alternatives: &Alternatives,
    ) -> post_allocation_machine::MachineRows {
        post_allocation_machine::MachineRows::from_editable(&[
            post_allocation_machine::editable::EditableFunction {
                machine: function.machine,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                blocks: function
                    .blocks
                    .iter()
                    .map(|block| post_allocation_machine::editable::EditableBlock {
                        block: block.id,
                        instructions: block
                            .instructions
                            .iter()
                            .chain(std::iter::once(terminator_row(&block.terminator)))
                            .map(|instruction| {
                                machine_row(instruction, alternatives.of(instruction))
                            })
                            .collect(),
                    })
                    .collect(),
            },
        ])
    }

    struct Alternatives {
        branch: MachineAlternative,
        jump: MachineAlternative,
        plain: MachineAlternative,
    }

    impl Alternatives {
        fn of(&self, instruction: &SelectedInstruction) -> &MachineAlternative {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "test helper selects branch/jump/plain alternative over full 595+ variant SelectedInstructionKind catalog"
            )]
            match instruction.kind {
                SelectedInstructionKind::ConditionalBranchNonZero => &self.branch,
                SelectedInstructionKind::Jump => &self.jump,
                _ => &self.plain,
            }
        }
    }

    fn produce_and_admit(selected: &SelectedFunction) -> ResolvedSelectedFunctionLayout {
        let alternatives = Alternatives {
            branch: branch_alternative(),
            jump: jump_alternative(),
            plain: plain_alternative(),
        };
        let footprint = footprint(&alternatives);
        let mut encoded = machine_code::SelectedFormEncodedRowStore::new();
        let rows = pre_layout_rows(selected, &footprint, &alternatives, &mut encoded);
        let machine_rows = machine_function(selected, &alternatives);
        let machine = machine_rows.functions().at(0);
        let produced = layout(
            Architecture::Aarch64,
            selected,
            &rows,
            machine.instructions(),
            physical(),
            SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
            &encoded,
        )
        .unwrap();
        let mut iter = rows.iter();
        validate_function(
            Architecture::Aarch64,
            selected,
            &machine,
            physical(),
            SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
            &mut iter,
            &produced,
            &encoded,
            false,
        )
        .unwrap();
        assert!(iter.next().is_none());
        produced
    }

    #[test]
    fn current_x86_short_rows_require_selection_exact_bytes_and_successors() {
        use machine_code::{ResolvedConditionalBranchEvidence, ResolvedConditionalBranchPredicate};
        let physical = isa_x86_64::validated_x86_64_physical_register_model();
        for predicate in [
            ResolvedConditionalBranchPredicate::NonZeroV1,
            ResolvedConditionalBranchPredicate::ZeroV1,
            ResolvedConditionalBranchPredicate::U64LessThanV1,
            ResolvedConditionalBranchPredicate::I64LessThanV1,
            ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1,
            ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1,
            ResolvedConditionalBranchPredicate::U64LessOrEqualV1,
            ResolvedConditionalBranchPredicate::U64GreaterThanV1,
        ] {
            let (kind, family) = match predicate {
                ResolvedConditionalBranchPredicate::NonZeroV1 => (
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    MachineAlternativeFamily::ConditionalBranchNonZero,
                ),
                ResolvedConditionalBranchPredicate::ZeroV1 => (
                    SelectedInstructionKind::ConditionalBranchZero,
                    MachineAlternativeFamily::ConditionalBranchZero,
                ),
                ResolvedConditionalBranchPredicate::U64LessThanV1 => (
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    MachineAlternativeFamily::ConditionalBranchU64LessThan,
                ),
                ResolvedConditionalBranchPredicate::I64LessThanV1 => (
                    SelectedInstructionKind::ConditionalBranchI64LessThan,
                    MachineAlternativeFamily::ConditionalBranchI64LessThan,
                ),
                ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => (
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual,
                ),
                ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => (
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual,
                    MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual,
                ),
                ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => (
                    SelectedInstructionKind::ConditionalBranchU64LessOrEqual,
                    MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
                ),
                ResolvedConditionalBranchPredicate::U64GreaterThanV1 => (
                    SelectedInstructionKind::ConditionalBranchU64GreaterThan,
                    MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
                ),
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    unreachable!("AArch64-only branch predicate")
                }
            };
            let instruction = instruction(0, kind);
            let terminator = match predicate {
                ResolvedConditionalBranchPredicate::NonZeroV1 => {
                    SelectedTerminator::ConditionalBranch {
                        instruction: instruction.clone(),
                        when_nonzero: successor(2),
                        when_zero: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::ZeroV1 => {
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: instruction.clone(),
                        when_zero: successor(2),
                        when_nonzero: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::U64LessThanV1 => {
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: instruction.clone(),
                        when_less: successor(2),
                        when_not_less: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::I64LessThanV1 => {
                    SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction: instruction.clone(),
                        when_less: successor(2),
                        when_not_less: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
                    SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction: instruction.clone(),
                        when_not_less: successor(2),
                        when_less: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
                    SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                        instruction: instruction.clone(),
                        when_not_less: successor(2),
                        when_less: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
                    SelectedTerminator::ConditionalBranchU64LessOrEqual {
                        instruction: instruction.clone(),
                        when_less_or_equal: successor(2),
                        when_greater: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
                    SelectedTerminator::ConditionalBranchU64GreaterThan {
                        instruction: instruction.clone(),
                        when_greater: successor(2),
                        when_less_or_equal: successor(1),
                    }
                }
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    unreachable!("AArch64-only branch predicate")
                }
            };
            let block = block(0, terminator);
            let near_key = MachineAlternativeKey { family, variant: 0 };
            let short_key = MachineAlternativeKey {
                family,
                variant: u32::from(!matches!(
                    predicate,
                    ResolvedConditionalBranchPredicate::NonZeroV1
                        | ResolvedConditionalBranchPredicate::ZeroV1
                )),
            };
            let near = match predicate {
                ResolvedConditionalBranchPredicate::NonZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_nonzero_branch_form(physical, near_key, 1)
                }
                ResolvedConditionalBranchPredicate::ZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_zero_branch_form(physical, near_key, 1)
                }
                ResolvedConditionalBranchPredicate::U64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::I64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(
                        physical, near_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    unreachable!("AArch64-only branch predicate")
                }
            }
            .unwrap();
            let short = match predicate {
                ResolvedConditionalBranchPredicate::NonZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::ZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_short_zero_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::I64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(
                        physical, short_key, 1,
                    )
                }
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
                | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    unreachable!("AArch64-only branch predicate")
                }
            }
            .unwrap();
            let alternative = MachineAlternative {
                key: near_key,
                applicability: MachineAlternativeApplicability::Always,
                size: MachineSizeKnowledge::ExactBytes(6),
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded: near.footprint().encoded.clone(),
            };
            let machine = machine_row(&instruction, &alternative);
            let pre = SelectedFormEncodingRow {
                instruction: instruction.id,
                alternative: near_key,
                machine_disposition: SelectedFormMachineDisposition::RetainedV1,
                state: SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    alternatives: std::sync::Arc::new(control_templates(
                        near_key,
                        physical,
                        target::Architecture::X86_64,
                    )),
                },
                address: machine_code::SelectedFormAddressHandle::default(),
                code: Default::default(),
                footprint: Default::default(),
            };
            let row = machine_code::ResolvedSelectedFormRow {
                instruction: instruction.id,
                alternative: short_key,
                offset: 0,
                bytes: (short.bytes().to_vec()).into(),
                branch: Some(Box::new(ResolvedBranchEvidence::Conditional(
                    ResolvedConditionalBranchEvidence {
                        predicate,
                        source_block: block.id,
                        when_taken_edge: successor(2).psi_edge,
                        when_taken_block: successor(2).block,
                        when_taken_offset: 3,
                        when_fallthrough_edge: successor(1).psi_edge,
                        when_fallthrough_block: successor(1).block,
                        when_fallthrough_offset: 2,
                        byte_displacement: 1,
                        decoded_register_reads: short.footprint().register_reads.clone().into(),
                        decoded_effects: short.footprint().encoded.clone().into(),
                    },
                ))),
                internal_machine_fixup: None,
                normalized_foreign_call_fixup: None,
                image_address_fixup: None,
            };
            let offsets = [(successor(1).block, 2), (successor(2).block, 3)];
            let encoded = machine_code::SelectedFormEncodedRowStore::new();
            let check = |row, allowed| {
                validate_row(
                    Architecture::X86_64,
                    &block,
                    &instruction,
                    &machine.view(),
                    &pre,
                    physical,
                    0,
                    &offsets,
                    row,
                    false,
                    &encoded,
                    allowed,
                )
            };
            check(&row, true).unwrap();
            assert!(
                check(&row, false).is_err(),
                "baseline validation cannot admit a relaxed row"
            );
            let mut changed = row.clone();
            changed.bytes[1] = 2;
            assert!(
                check(&changed, true).is_err(),
                "branch displacement is decoded independently"
            );
            let mut changed = row.clone();
            let Some(ResolvedBranchEvidence::Conditional(branch)) = changed.branch.as_deref_mut()
            else {
                unreachable!()
            };
            branch.when_taken_edge = successor(1).psi_edge;
            assert!(
                check(&changed, true).is_err(),
                "equal offsets do not authorize another edge"
            );
            let mut changed = row.clone();
            changed.alternative.variant = 9;
            assert!(
                check(&changed, true).is_err(),
                "only the exact short alternative is admitted"
            );
        }
    }

    #[test]
    fn taken_edge_beyond_imm19_widens_to_inverted_skip_plus_unconditional_branch() {
        let padding: Vec<SelectedInstruction> = (0..PAD_BEYOND_IMM19 as u32)
            .map(|index| instruction(1000 + index, SelectedInstructionKind::CopyI64))
            .collect();
        let selected = function_from_blocks(vec![
            block(0, branch(0, 2, 1)),
            block_with(1, padding, jump(1, 2)),
            block(2, returned(2)),
        ]);
        let layout = produce_and_admit(&selected);
        let row = &layout.blocks[0].instructions[0];
        assert_eq!(row.bytes.len(), 8);
        let skip = u32::from_le_bytes(row.bytes[0..4].try_into().unwrap());
        assert_eq!(skip, 0x5400_0000 | (2 << 5));
        let target = u32::from_le_bytes(row.bytes[4..8].try_into().unwrap());
        assert_eq!(target & 0xfc00_0000, 0x1400_0000);
        let branch_offset = layout.blocks[0].instructions[0].offset;
        let taken_offset = layout.blocks[2].offset;
        let decoded = i64::from(((target & 0x03ff_ffff) << 6) as i32 >> 6) * 4;
        assert_eq!(
            decoded,
            i64::try_from(taken_offset).unwrap() - i64::try_from(branch_offset).unwrap() - 4
        );
        assert!(
            i64::try_from(taken_offset).unwrap() - i64::try_from(branch_offset).unwrap() > 1 << 20
        );
        let Some(ResolvedBranchEvidence::Conditional(evidence)) =
            layout.blocks[0].instructions[0].branch.as_deref()
        else {
            panic!("conditional branch must carry conditional evidence")
        };
        assert_eq!(
            evidence.byte_displacement,
            i64::try_from(taken_offset).unwrap() - i64::try_from(branch_offset).unwrap()
        );
        let jump_row = layout.blocks[1].instructions.last().unwrap();
        assert!(jump_row.bytes.is_empty());
        let Some(ResolvedBranchEvidence::Jump(jump_evidence)) = jump_row.branch.as_deref() else {
            panic!("elided fallthrough jump must retain jump evidence")
        };
        assert_eq!(
            jump_evidence.target_block,
            selected_instructions::SelectedBlockId(2)
        );
        assert_eq!(jump_evidence.target_offset, jump_row.offset);
        assert_eq!(jump_evidence.byte_displacement, 0);
    }

    #[test]
    fn backward_taken_edge_beyond_imm19_widens() {
        let padding: Vec<SelectedInstruction> = (0..PAD_BEYOND_IMM19 as u32)
            .map(|index| instruction(2000 + index, SelectedInstructionKind::CopyI64))
            .collect();
        let selected = function_from_blocks(vec![
            block(0, jump(0, 1)),
            block_with(1, padding, branch(1, 0, 2)),
            block(2, returned(2)),
        ]);
        let layout = produce_and_admit(&selected);
        let row = layout.blocks[1].instructions.last().unwrap();
        assert_eq!(row.bytes.len(), 8);
        let skip = u32::from_le_bytes(row.bytes[0..4].try_into().unwrap());
        assert_eq!(skip, 0x5400_0000 | (2 << 5));
        let target = u32::from_le_bytes(row.bytes[4..8].try_into().unwrap());
        let decoded = i64::from(((target & 0x03ff_ffff) << 6) as i32 >> 6) * 4;
        assert_eq!(decoded, -(i64::try_from(row.offset).unwrap()) - 4);
    }

    #[test]
    fn in_range_branch_keeps_the_canonical_four_byte_form() {
        let padding: Vec<SelectedInstruction> = (0..4u32)
            .map(|index| instruction(3000 + index, SelectedInstructionKind::CopyI64))
            .collect();
        let selected = function_from_blocks(vec![
            block(0, branch(0, 2, 1)),
            block_with(1, padding, jump(1, 2)),
            block(2, returned(2)),
        ]);
        let layout = produce_and_admit(&selected);
        let row = &layout.blocks[0].instructions[0];
        assert_eq!(row.bytes.len(), 4);
        let word = u32::from_le_bytes(row.bytes[..4].try_into().unwrap());
        assert_eq!(word & 0xff00_001f, 0x5400_0001);
    }

    #[test]
    fn baseline_threads_past_zero_body_jump_trampolines_and_elides_fallthrough_jumps() {
        // Block 0: branch(taken -> trampoline 3, fallthrough -> block 1)
        // Block 1: CopyI64 + jump(-> trampoline 4)
        // Block 2: return
        // Block 3: empty jump(-> block 2) (zero-body trampoline)
        // Block 4: empty jump(-> block 2) (zero-body trampoline)
        // Emission order is [0, 1, 2, 3, 4], so:
        // - block 0's taken edge threads 3 -> 2
        // - block 1's jump threads 4 -> 2, which is immediately next, so block 1's jump elides to 0 bytes.
        let selected = function_from_blocks(vec![
            block(0, branch(0, 3, 1)),
            block_with(
                1,
                vec![instruction(10, SelectedInstructionKind::CopyI64)],
                jump(1, 4),
            ),
            block(2, returned(2)),
            block(3, jump(3, 2)),
            block(4, jump(4, 2)),
        ]);
        let layout = produce_and_admit(&selected);

        let Some(ResolvedBranchEvidence::Conditional(b0)) =
            layout.blocks[0].instructions[0].branch.as_deref()
        else {
            panic!("expected conditional branch in block 0");
        };
        assert_eq!(
            b0.when_taken_block,
            selected_instructions::SelectedBlockId(2)
        );
        assert_eq!(b0.when_taken_offset, layout.blocks[2].offset);

        let b1_jump = layout.blocks[1].instructions.last().unwrap();
        assert!(b1_jump.bytes.is_empty());
        let Some(ResolvedBranchEvidence::Jump(b1)) = b1_jump.branch.as_deref() else {
            panic!("expected elided jump in block 1");
        };
        assert_eq!(b1.target_block, selected_instructions::SelectedBlockId(2));
        assert_eq!(b1.target_offset, layout.blocks[2].offset);
        assert_eq!(b1.byte_displacement, 0);
    }

    #[test]
    fn baseline_keeps_non_empty_and_cyclic_jump_blocks_unthreaded() {
        // Block 0: branch(taken -> block 2 (has 4-byte CopyI64 before jump to 3), fallthrough -> block 1)
        // Block 1: jump -> block 4 (enters 2-block empty jump cycle 4 <-> 5)
        // Block 2: CopyI64 + jump -> block 3
        // Block 3: return
        // Block 4: jump -> block 5
        // Block 5: jump -> block 4
        // `ordinary::derive_order` chains unconditional jumps into [0, 1, 4, 5, 2, 3],
        // so block 1's jump to block 4 elides to 0 bytes (remaining unthreaded to block 4),
        // while block 5's cyclic back-edge to block 4 stays 4 bytes and unthreaded.
        let selected = function_from_blocks(vec![
            block(0, branch(0, 2, 1)),
            block(1, jump(1, 4)),
            block_with(
                2,
                vec![instruction(20, SelectedInstructionKind::CopyI64)],
                jump(2, 3),
            ),
            block(3, returned(3)),
            block(4, jump(4, 5)),
            block(5, jump(5, 4)),
        ]);
        let layout = produce_and_admit(&selected);

        let Some(ResolvedBranchEvidence::Conditional(b0)) =
            layout.blocks[0].instructions[0].branch.as_deref()
        else {
            panic!("expected conditional branch in block 0");
        };
        assert_eq!(
            b0.when_taken_block,
            selected_instructions::SelectedBlockId(2)
        );

        let b1_jump = layout.blocks[1].instructions.last().unwrap();
        assert!(b1_jump.bytes.is_empty());
        let Some(ResolvedBranchEvidence::Jump(b1)) = b1_jump.branch.as_deref() else {
            panic!("expected jump in block 1");
        };
        assert_eq!(b1.target_block, selected_instructions::SelectedBlockId(4));

        let b5_jump = layout
            .blocks
            .iter()
            .find(|block| block.block == selected_instructions::SelectedBlockId(5))
            .expect("block 5 present")
            .instructions
            .last()
            .unwrap();
        assert_eq!(b5_jump.bytes.len(), 4);
        let Some(ResolvedBranchEvidence::Jump(b5)) = b5_jump.branch.as_deref() else {
            panic!("expected jump in block 5");
        };
        assert_eq!(b5.target_block, selected_instructions::SelectedBlockId(4));
    }
}
