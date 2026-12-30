// Modular-inverse divisibility folding for `strength_reduce`: replaces an
// unsigned constant remainder whose only consumer tests for zero (`x % d == 0`)
// with a multiply-rotate-compare sequence.

use super::{
    alloc_scratch_vreg, compute_flags_live_on_entry, flags_dead_after, flags_dead_into_successors,
    integer_value_to_u64, is_untied_row, make_operands, next_instruction_id,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId,
};
use selected_instructions::{
    SelectI64Condition as Cond, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Op, SelectedInstructionProvenance,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegisterId, scratch::StampSet,
};

// Multiplication by the inverse of the odd part permutes the 64-bit words.
// Multiples d*k become k << t for 0 <= k <= MAX/d. Rotating right by t
// maps precisely those distinct words onto the interval [0, MAX/d].
fn parameters(divisor: u64) -> (u64, u8, u64) {
    let trailing_zero_count = divisor.trailing_zeros();
    let odd = divisor >> trailing_zero_count;
    let mut inv = 1u64;
    // Newton's iteration squares the error 1 - odd*inv, doubling correct bits.
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv)));
    }
    (inv, trailing_zero_count as u8, u64::MAX / divisor)
}

fn instruction(
    id: SelectedInstructionId,
    kind: Op,
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: row.key,
        operands: make_operands(row, registers).into(),
        implicit_uses: row.implicit_uses.as_slice().into(),
        implicit_defs: row.implicit_defs.as_slice().into(),
        clobbers: row.clobbers.as_slice().into(),
        provenance,
    }
}

fn compares_with_zero(
    test: &SelectedInstruction,
    destination: VirtualRegisterId,
    constant: impl Fn(VirtualRegisterId) -> Option<u64>,
) -> bool {
    if test
        .operands
        .iter()
        .any(|operand| operand.access != RegisterOperandAccess::Use)
    {
        return false;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only integer comparisons against zero qualify.
    match test.kind {
        Op::CompareI64Zero => {
            test.operands.len() == 1 && test.operands[0].virtual_register == destination
        }
        Op::CompareI64Immediate { immediate } => {
            integer_value_to_u64(immediate.into_integer_value()) == Some(0)
                && test.operands.len() == 1
                && test.operands[0].virtual_register == destination
        }
        Op::CompareI64 if test.operands.len() == 2 => {
            let first_operand = test.operands[0].virtual_register;
            let second_operand = test.operands[1].virtual_register;
            (first_operand == destination && constant(second_operand) == Some(0))
                || (second_operand == destination && constant(first_operand) == Some(0))
        }
        _ => false,
    }
}

fn rewrite_branch(term: &mut SelectedTerminator, flag_units: &[RegisterUnitId]) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)] // Only branches on equality consume this predicate.
    let (new_kind, eq, ne) = match term {
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == Op::ConditionalBranchZero
            && instruction.operands.is_empty()
            && instruction
                .implicit_uses
                .iter()
                .any(|unit| flag_units.contains(unit))
            && when_zero.role != SelectedSuccessorRole::CaseDispatchContinuation
            && when_nonzero.role != SelectedSuccessorRole::CaseDispatchContinuation =>
        {
            (Op::ConditionalBranchU64LessOrEqual, when_zero, when_nonzero)
        }
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == Op::ConditionalBranchNonZero
            && instruction.operands.is_empty()
            && instruction
                .implicit_uses
                .iter()
                .any(|unit| flag_units.contains(unit))
            && when_zero.role != SelectedSuccessorRole::CaseDispatchContinuation
            && when_nonzero.role != SelectedSuccessorRole::CaseDispatchContinuation =>
        {
            (Op::ConditionalBranchU64GreaterThan, when_zero, when_nonzero)
        }
        _ => return false,
    };
    let (eq, ne) = (eq.clone(), ne.clone());
    let mut branch = selected_instructions::terminator_instruction(term).clone();
    branch.kind = new_kind;
    *term = if new_kind == Op::ConditionalBranchU64LessOrEqual {
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction: branch,
            when_less_or_equal: eq,
            when_greater: ne,
        }
    } else {
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction: branch,
            when_greater: ne,
            when_less_or_equal: eq,
        }
    };
    true
}

pub(super) fn fold(
    function: &mut SelectedFunction,
    env: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    class: RegisterClassId,
    constants: &[Option<u64>],
    defs: &[u32],
    uses: &[u32],
    pinned_or_tied: &[bool],
    memory: &StampSet,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> bool {
    let pure_row = |key, arity| {
        env.constraint(key).filter(|row| {
            is_untied_row(row, arity)
                && row.implicit_uses.is_empty()
                && row.implicit_defs.is_empty()
                && row.clobbers.is_empty()
        })
    };
    let (Some(mat), Some(mul), Some(ror), Some(cmp)) = (
        pure_row(keys.materialize_i64, 1),
        pure_row(keys.multiply_i64, 3),
        pure_row(keys.extend_integer_word, 2),
        env.constraint(keys.compare_i64)
            .filter(|row| is_untied_row(row, 2)),
    ) else {
        return false;
    };
    if !function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Op::ExactRemainderU64 { .. }))
    }) {
        return false;
    }
    let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, &cmp.implicit_defs);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let is_single_unpinned = |reg: VirtualRegisterId| {
        let register_index = reg.0 as usize;
        defs.get(register_index) == Some(&1)
            && uses.get(register_index) == Some(&1)
            && pinned_or_tied.get(register_index) == Some(&false)
    };
    let operands_unpinned = |inst: &SelectedInstruction| {
        inst.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
    };
    let constant =
        |register: VirtualRegisterId| constants.get(register.0 as usize).copied().flatten();
    let (has_settlements, settled_blocks) = super::super::cleanup::collect_settled_blocks(function);
    let mut changed = false;
    for block_index in 0..function.blocks.len() {
        if (has_settlements && settled_blocks.contains(function.blocks[block_index].id.0))
            || !function.blocks[block_index]
                .instructions
                .iter()
                .any(|instruction| matches!(instruction.kind, Op::ExactRemainderU64 { .. }))
        {
            continue;
        }
        let mut stream = std::mem::take(&mut function.blocks[block_index].instructions).into_iter();
        let mut out = Vec::with_capacity(stream.len());
        while let Some(remainder_inst) = stream.next() {
            let remaining = stream.as_mut_slice();
            if !matches!(remainder_inst.kind, Op::ExactRemainderU64 { .. })
                || remainder_inst.operands.len() != 3
                || remainder_inst.operands[0].access != RegisterOperandAccess::Use
                || remainder_inst.operands[1].access != RegisterOperandAccess::Use
                || remainder_inst.operands[2].access != RegisterOperandAccess::Def
                || !remainder_inst.implicit_uses.is_empty()
                || !remainder_inst.implicit_defs.is_empty()
                || memory.contains(remainder_inst.id.0)
                || remainder_inst.operands.iter().any(|operand| {
                    operand.class != class
                        || operand.fixed_view.is_some()
                        || operand.tied_to.is_some()
                        || (operand.access != RegisterOperandAccess::Def && operand.early_clobber)
                })
            {
                out.push(remainder_inst);
                continue;
            }
            let dividend = remainder_inst.operands[0].virtual_register;
            let destination = remainder_inst.operands[2].virtual_register;
            let Some(divisor) =
                constant(remainder_inst.operands[1].virtual_register).filter(|candidate_divisor| {
                    *candidate_divisor >= 3 && !candidate_divisor.is_power_of_two()
                })
            else {
                out.push(remainder_inst);
                continue;
            };
            let Some(test) = remaining.first() else {
                out.push(remainder_inst);
                continue;
            };
            if !compares_with_zero(test, destination, constant)
                || !is_single_unpinned(destination)
                || !operands_unpinned(test)
                || memory.contains(test.id.0)
                || test.implicit_defs != cmp.implicit_defs
                || test.clobbers != cmp.clobbers
                || test.implicit_uses != cmp.implicit_uses
            {
                out.push(remainder_inst);
                continue;
            }
            let term = &mut function.blocks[block_index].terminator;
            // Psi represents a returned inequality as equality followed by boolean
            // negation. Reverse the comparison so CSET LO returns limit < value.
            let inverted = if let [_, boolean, retest, output, ..] = &*remaining {
                let candidate_ok = boolean.kind == Op::MaterializeBooleanEqual
                    && boolean.operands.len() == 1
                    && boolean.operands[0].access == RegisterOperandAccess::Def
                    && is_single_unpinned(boolean.operands[0].virtual_register)
                    && operands_unpinned(boolean)
                    && boolean
                        .implicit_uses
                        .iter()
                        .any(|unit| cmp.implicit_defs.contains(unit))
                    && boolean.implicit_defs.is_empty()
                    && boolean.clobbers.is_empty()
                    && !boolean.provenance.has_any_obligations()
                    && boolean.provenance.edges_slice().is_empty()
                    && compares_with_zero(retest, boolean.operands[0].virtual_register, constant)
                    && operands_unpinned(retest)
                    && retest.implicit_uses.is_empty()
                    && retest.implicit_defs == cmp.implicit_defs
                    && retest.clobbers == cmp.clobbers
                    && !retest.provenance.has_any_obligations()
                    && retest.provenance.edges_slice().is_empty()
                    && output.kind == Op::MaterializeBooleanEqual
                    && operands_unpinned(output)
                    && output
                        .implicit_uses
                        .iter()
                        .any(|unit| cmp.implicit_defs.contains(unit))
                    && !output.provenance.has_any_obligations()
                    && !memory.contains(boolean.id.0)
                    && !memory.contains(retest.id.0)
                    && !origin_index.has_other(boolean.id, boolean.operands[0].virtual_register)
                    && !origin_index.has_any(retest.id)
                    && flags_dead_after(
                        remaining,
                        term,
                        3,
                        &cmp.implicit_defs,
                        &flags_live_on_entry,
                    );
                if candidate_ok {
                    let mut merged = output.provenance.clone();
                    super::merge_provenance_into(&mut merged, boolean.provenance.clone());
                    super::merge_provenance_into(&mut merged, retest.provenance.clone());
                    merged.work_settles_only_claimed_sites()
                } else {
                    false
                }
            } else {
                false
            };
            if inverted {
                remaining[3].kind = Op::MaterializeBooleanU64LessThan;
            } else if remaining.len() == 1 {
                if !flags_dead_into_successors(term, &flags_live_on_entry)
                    || !rewrite_branch(term, &cmp.implicit_defs)
                {
                    out.push(remainder_inst);
                    continue;
                }
            } else {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Other consumers need the original flags.
                let new_kind = match remaining[1].kind {
                    Op::MaterializeBooleanEqual => Op::MaterializeBooleanU64LessOrEqual,
                    Op::SelectI64 {
                        condition: Cond::Equal,
                    } => Op::SelectI64 {
                        condition: Cond::U64LessOrEqual,
                    },
                    Op::SelectI64 {
                        condition: Cond::NotEqual,
                    } => Op::SelectI64 {
                        condition: Cond::U64GreaterThan,
                    },
                    _ => {
                        out.push(remainder_inst);
                        continue;
                    }
                };
                if !operands_unpinned(&remaining[1])
                    || !remaining[1]
                        .implicit_uses
                        .iter()
                        .any(|unit| cmp.implicit_defs.contains(unit))
                    || !flags_dead_after(
                        remaining,
                        term,
                        1,
                        &cmp.implicit_defs,
                        &flags_live_on_entry,
                    )
                {
                    out.push(remainder_inst);
                    continue;
                }
                remaining[1].kind = new_kind;
            }
            let (inverse, shift, limit) = parameters(divisor);
            let mut materialize = |value: u64, function: &mut SelectedFunction| {
                let id = next_instruction_id(next_instruction);
                let reg = alloc_scratch_vreg(function, next_register, id, 0, class);
                (
                    reg,
                    instruction(
                        id,
                        Op::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(value),
                        },
                        mat,
                        &[reg],
                        SelectedInstructionProvenance::default(),
                    ),
                )
            };
            let (inv, literal) = materialize(inverse, function);
            let (bound, bound_literal) = materialize(limit, function);
            // The inverse product is a different value. Give it a fresh
            // register so the remainder's proved interval dies with its
            // only use, even before the next compaction.
            let product = alloc_scratch_vreg(function, next_register, remainder_inst.id, 2, class);
            out.push(literal);
            out.push(instruction(
                remainder_inst.id,
                Op::WrappingMultiplyI64,
                mul,
                &[dividend, inv, product],
                remainder_inst.provenance,
            ));
            let value = if shift == 0 {
                product
            } else {
                let id = next_instruction_id(next_instruction);
                let rotated = alloc_scratch_vreg(function, next_register, id, 1, class);
                out.push(instruction(
                    id,
                    Op::RotateRightI64Immediate { shift },
                    ror,
                    &[product, rotated],
                    SelectedInstructionProvenance::default(),
                ));
                rotated
            };
            out.push(bound_literal);
            let operands = if inverted {
                [bound, value]
            } else {
                [value, bound]
            };
            let compare = stream.next().expect("matched comparison");
            out.push(instruction(
                compare.id,
                Op::CompareI64,
                cmp,
                &operands,
                compare.provenance,
            ));
            if inverted {
                let boolean = stream.next().expect("matched equality");
                let retest = stream.next().expect("matched negation");
                let output = &mut stream.as_mut_slice()[0];
                super::merge_provenance_into(&mut output.provenance, boolean.provenance);
                super::merge_provenance_into(&mut output.provenance, retest.provenance);
            }
            changed = true;
        }
        function.blocks[block_index].instructions = out;
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::{super::magic_unsigned_u64, parameters};

    #[test]
    fn quotients_remainders_and_divisibility_match_rust() {
        for d in [
            3u64,
            5,
            6,
            7,
            10,
            12,
            100,
            1000,
            65535,
            1_000_000_007,
            (1 << 63) + 1,
            u64::MAX,
        ] {
            let (inv, t, limit) = parameters(d);
            let (magic, shift, add) = magic_unsigned_u64(d);
            let last = limit * d;
            for x in [
                0,
                1,
                d - 1,
                d,
                d.wrapping_add(1),
                d.wrapping_mul(2),
                u64::from(u32::MAX),
                u64::MAX,
                last - 1,
                last,
                last.wrapping_add(1),
            ] {
                let hi = ((u128::from(x) * u128::from(magic)) >> 64) as u64;
                let q = if add {
                    (hi + ((x - hi) >> 1)) >> (shift - 1)
                } else {
                    hi >> shift
                };
                assert_eq!(q, x / d, "{x}/{d}");
                assert_eq!(x - q * d, x % d, "{x}%{d}");
                assert_eq!(
                    x.wrapping_mul(inv).rotate_right(u32::from(t)) <= limit,
                    x.is_multiple_of(d),
                    "{x}%{d} == 0"
                );
            }
        }
    }

    #[test]
    fn inverted_divisibility_fold_guards_inlined_obligations_and_unclaimed_work() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        use super::*;
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
            SelectedFunctionContracts, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId,
            ScalarType, ValueId,
        };
        use target::NativeTarget;
        use target_vocabulary::TerminalPsiProvenance;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let rem_key = keys
            .for_semantic(selected_instructions::MachineSemanticKind::ExactRemainderU64)
            .unwrap();
        let rem_row = env.constraint(rem_key).unwrap();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mut run = |bool_prov: SelectedInstructionProvenance| {
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: (0..5)
                        .map(|id| VirtualRegister {
                            id: VirtualRegisterId(id),
                            class: gpr_class,
                            scalar_type: u64_ty,
                            origin: if id == 0 {
                                VirtualRegisterOrigin::EntryParameter {
                                    source_value: ValueId::new(1).unwrap(),
                                    parameter_index: 0,
                                }
                            } else {
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(
                                        [0, 1, 2, 4, 6][id as usize],
                                    ),
                                    operand: if id == 2 { 2 } else { 0 },
                                }
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        })
                        .collect(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        instruction(
                            SelectedInstructionId(1),
                            Op::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::unsigned(3),
                            },
                            mat_row,
                            &[VirtualRegisterId(1)],
                            SelectedInstructionProvenance::default(),
                        ),
                        instruction(
                            SelectedInstructionId(2),
                            Op::ExactRemainderU64 {
                                obligation: ObligationId::new(1).unwrap(),
                                accepted_fact: facts.exact_facts.push(
                                    optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                        [1; 32],
                                    ),
                                ),
                            },
                            rem_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                            SelectedInstructionProvenance::default(),
                        ),
                        instruction(
                            SelectedInstructionId(3),
                            Op::CompareI64Immediate {
                                immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                                    0,
                                ),
                            },
                            cmp_row,
                            &[VirtualRegisterId(2)],
                            SelectedInstructionProvenance::default(),
                        ),
                        instruction(
                            SelectedInstructionId(4),
                            Op::MaterializeBooleanEqual,
                            bool_row,
                            &[VirtualRegisterId(3)],
                            bool_prov,
                        ),
                        instruction(
                            SelectedInstructionId(5),
                            Op::CompareI64Immediate {
                                immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                                    0,
                                ),
                            },
                            cmp_row,
                            &[VirtualRegisterId(3)],
                            SelectedInstructionProvenance::default(),
                        ),
                        instruction(
                            SelectedInstructionId(6),
                            Op::MaterializeBooleanEqual,
                            bool_row,
                            &[VirtualRegisterId(4)],
                            SelectedInstructionProvenance::default(),
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(9),
                            kind: Op::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            let constants = vec![None, Some(3), None, None, None];
            let defs = vec![1, 1, 1, 1, 1];
            let uses = vec![1, 1, 1, 1, 0];
            let pinned_or_tied = vec![false; 5];
            let memory = StampSet::new();
            let mut next_inst = 20;
            let mut next_reg = 20;
            let changed = fold(
                &mut func,
                &env,
                &keys,
                gpr_class,
                &constants,
                &defs,
                &uses,
                &pinned_or_tied,
                &memory,
                &mut next_inst,
                &mut next_reg,
            );
            (changed, func)
        };

        // Positive baseline: clean inverted sequence folds to MaterializeBooleanU64LessThan.
        let (ok_changed, mut ok_func) = run(SelectedInstructionProvenance::default());
        assert!(ok_changed);
        assert!(
            ok_func.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == Op::MaterializeBooleanU64LessThan),
            "clean inverted divisibility check should fold into MaterializeBooleanU64LessThan"
        );

        // A remainder modulo three fits in two bits. The inverse product
        // can use all 64 bits, so neither global nor guarded facts transfer.
        use operation_evidence::value_ranges::ValueRange;
        let input = ValueRange::new(0, 100).unwrap();
        let remainder = VirtualRegisterId(2);
        let mut ranges = selected_instructions::SelectedValueRanges {
            register_ranges: [
                (VirtualRegisterId(0), input),
                (remainder, ValueRange::new(0, 2).unwrap()),
            ]
            .into(),
            block_offsets: [0, 1].into(),
            block_entries: [(remainder, ValueRange::new(0, 1).unwrap())].into(),
        };
        selected_instructions::compaction::compact_with_ranges(&mut ok_func, Some(&mut ranges));
        selected_instructions::verify_selected_function_value_ranges(&ok_func, &ranges).unwrap();
        let product = ok_func
            .instructions()
            .find(|instruction| instruction.kind == Op::WrappingMultiplyI64)
            .unwrap()
            .operands[2]
            .virtual_register;
        assert_eq!(ranges.range_at_block(product, SelectedBlockId(0)), None);
        assert_eq!(
            ranges.register_ranges.as_ref(),
            &[(VirtualRegisterId(0), input)]
        );
        assert!(ranges.block_entries.is_empty());

        // Negative 1: boolean carrying inlined_obligations must not be dropped by inverted fold.
        let mut obl_prov = SelectedInstructionProvenance::default();
        obl_prov.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(2).unwrap());
        let (_obl_changed, obl_func) = run(obl_prov);
        assert!(
            !obl_func.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == Op::MaterializeBooleanU64LessThan),
            "inverted fold must not drop a boolean instruction with inlined_obligations"
        );
        assert!(
            obl_func.blocks[0].instructions.iter().any(|inst| {
                inst.id == SelectedInstructionId(4) && inst.provenance.has_any_obligations()
            }),
            "boolean instruction with inlined_obligations must survive intact"
        );

        // Negative 2: boolean carrying unclaimed work site must not merge into output.
        let mut bad_work = SelectedInstructionProvenance::default();
        bad_work.push_work(WorkSettlement {
            site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
            units: 1,
        });
        let (_work_changed, work_func) = run(bad_work);
        assert!(
            !work_func.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == Op::MaterializeBooleanU64LessThan),
            "inverted fold must not merge an unclaimed work site into output"
        );

        // Negative 3: boolean carrying provenance edges must not be dropped by inverted fold.
        let mut edge_prov = SelectedInstructionProvenance::default();
        edge_prov.push_edge(EdgeId::new(9).unwrap());
        let (_edge_changed, edge_func) = run(edge_prov);
        assert!(
            !edge_func.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == Op::MaterializeBooleanU64LessThan),
            "inverted fold must not drop a boolean instruction carrying provenance edges"
        );
    }

    #[test]
    fn rewrite_branch_guards_case_dispatch_and_flag_contract() {
        use super::*;
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{SelectedBlockId, SelectedOperand, SelectedSuccessor};
        use semantic_vocabulary::{BlockId, EdgeId};
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let gpr_class = cmp_row.operands[0].class;

        let mk_succ = |block: u32, role: SelectedSuccessorRole| SelectedSuccessor {
            role,
            psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let mk_term = |role: SelectedSuccessorRole,
                       operands: Vec<SelectedOperand>,
                       implicit_uses: Vec<RegisterUnitId>| {
            SelectedTerminator::ConditionalBranchZero {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: Op::ConditionalBranchZero,
                    constraint: keys.conditional_branch,
                    operands: operands.into(),
                    implicit_uses: implicit_uses.into(),
                    implicit_defs: br_row.implicit_defs.as_slice().into(),
                    clobbers: br_row.clobbers.as_slice().into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_zero: mk_succ(1, role),
                when_nonzero: mk_succ(2, SelectedSuccessorRole::Semantic),
            }
        };

        // Positive: plain flag-reading ConditionalBranchZero rewrites to ConditionalBranchU64LessOrEqual.
        let mut plain = mk_term(
            SelectedSuccessorRole::Semantic,
            Vec::new(),
            br_row.implicit_uses.clone(),
        );
        assert!(rewrite_branch(&mut plain, &cmp_row.implicit_defs));
        assert!(matches!(
            plain,
            SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        ));

        // Negative 1: CaseDispatchContinuation edge must refuse rewrite.
        let mut case_dispatch = mk_term(
            SelectedSuccessorRole::CaseDispatchContinuation,
            Vec::new(),
            br_row.implicit_uses.clone(),
        );
        assert!(
            !rewrite_branch(&mut case_dispatch, &cmp_row.implicit_defs),
            "must not rewrite CaseDispatchContinuation branch to U64LessOrEqual"
        );

        // Negative 2: operand-bearing branch (e.g., compare-and-branch) must refuse rewrite.
        let mut with_operand = mk_term(
            SelectedSuccessorRole::Semantic,
            vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            br_row.implicit_uses.clone(),
        );
        assert!(
            !rewrite_branch(&mut with_operand, &cmp_row.implicit_defs),
            "must not rewrite branch instruction with explicit operands"
        );

        // Negative 3: branch not reading compare flag units must refuse rewrite.
        let mut no_flags = mk_term(SelectedSuccessorRole::Semantic, Vec::new(), Vec::new());
        assert!(
            !rewrite_branch(&mut no_flags, &cmp_row.implicit_defs),
            "must not rewrite branch instruction that does not read compare flags"
        );
    }
}
