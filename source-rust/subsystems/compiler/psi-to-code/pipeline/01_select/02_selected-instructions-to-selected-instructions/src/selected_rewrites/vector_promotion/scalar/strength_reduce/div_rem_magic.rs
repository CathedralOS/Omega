// Modular-inverse divisibility folding for `strength_reduce`: replaces an
// unsigned constant remainder whose only consumer tests for zero (`x % d == 0`)
// with a multiply-rotate-compare sequence.

use super::{
    alloc_scratch_vreg, compute_flags_live_on_entry, flags_dead_after, flags_dead_into_successors,
    integer_value_to_u64, is_untied_row, make_operands, next_instruction_id,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint};
use selected_instructions::{
    SelectI64Condition as Cond, SelectedConstraintKeys, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Op, SelectedInstructionProvenance,
    SelectedTerminator, VirtualRegisterId, scratch::StampSet,
};
use semantic_vocabulary::IntegerValue;

// Multiplication by the inverse of the odd part permutes the 64-bit words.
// Multiples d*k become k << t for 0 <= k <= MAX/d. Rotating right by t
// maps precisely those distinct words onto the interval [0, MAX/d].
fn parameters(d: u64) -> (u64, u8, u64) {
    let t = d.trailing_zeros();
    let odd = d >> t;
    let mut inv = 1u64;
    // Newton's iteration squares the error 1 - odd*inv, doubling correct bits.
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv)));
    }
    (inv, t as u8, u64::MAX / d)
}

fn instruction(
    id: SelectedInstructionId,
    kind: Op,
    row: &RegisterInstructionConstraint,
    regs: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: row.key,
        operands: make_operands(row, regs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    }
}

fn compares_with_zero(
    test: &SelectedInstruction,
    dst: VirtualRegisterId,
    constant: impl Fn(VirtualRegisterId) -> Option<u64>,
) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only integer comparisons against zero qualify.
    match test.kind {
        Op::CompareI64Zero => test.operands.len() == 1 && test.operands[0].virtual_register == dst,
        Op::CompareI64Immediate { immediate } => {
            integer_value_to_u64(immediate) == Some(0)
                && test.operands.len() == 1
                && test.operands[0].virtual_register == dst
        }
        Op::CompareI64 if test.operands.len() == 2 => {
            let a = test.operands[0].virtual_register;
            let b = test.operands[1].virtual_register;
            (a == dst && constant(b) == Some(0)) || (b == dst && constant(a) == Some(0))
        }
        _ => false,
    }
}

fn rewrite_branch(term: &mut SelectedTerminator) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)] // Only branches on equality consume this predicate.
    let (new_kind, eq, ne) = match term {
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == Op::ConditionalBranchZero => {
            (Op::ConditionalBranchU64LessOrEqual, when_zero, when_nonzero)
        }
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == Op::ConditionalBranchNonZero => {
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
    next_inst: &mut u32,
    next_reg: &mut u32,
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
            .filter(|r| is_untied_row(r, 2)),
    ) else {
        return false;
    };
    if !function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|i| matches!(i.kind, Op::ExactRemainderU64 { .. }))
    }) {
        return false;
    }
    let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, &cmp.implicit_defs);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let is_single_unpinned = |reg: VirtualRegisterId| {
        let idx = reg.0 as usize;
        defs.get(idx) == Some(&1)
            && uses.get(idx) == Some(&1)
            && !pinned_or_tied.get(idx).copied().unwrap_or(true)
    };
    let operands_unpinned = |inst: &SelectedInstruction| {
        inst.operands
            .iter()
            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
    };
    let constant = |v: VirtualRegisterId| constants.get(v.0 as usize).copied().flatten();
    let (has_settlements, settled_blocks) = super::super::cleanup::collect_settled_blocks(function);
    let mut changed = false;
    for b in 0..function.blocks.len() {
        if (has_settlements && settled_blocks.contains(function.blocks[b].id.0))
            || !function.blocks[b]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, Op::ExactRemainderU64 { .. }))
        {
            continue;
        }
        let mut stream = std::mem::take(&mut function.blocks[b].instructions).into_iter();
        let mut out = Vec::with_capacity(stream.len());
        while let Some(rem) = stream.next() {
            let remaining = stream.as_mut_slice();
            if !matches!(rem.kind, Op::ExactRemainderU64 { .. })
                || rem.operands.len() != 3
                || memory.contains(rem.id.0)
                || rem
                    .operands
                    .iter()
                    .any(|o| o.class != class || o.fixed_view.is_some() || o.tied_to.is_some())
            {
                out.push(rem);
                continue;
            }
            let x = rem.operands[0].virtual_register;
            let dst = rem.operands[2].virtual_register;
            let Some(d) = constant(rem.operands[1].virtual_register)
                .filter(|d| *d >= 3 && !d.is_power_of_two())
            else {
                out.push(rem);
                continue;
            };
            let Some(test) = remaining.first() else {
                out.push(rem);
                continue;
            };
            if !compares_with_zero(test, dst, constant)
                || !is_single_unpinned(dst)
                || !operands_unpinned(test)
                || memory.contains(test.id.0)
                || test.implicit_defs != cmp.implicit_defs
                || test.clobbers != cmp.clobbers
                || test.implicit_uses != cmp.implicit_uses
            {
                out.push(rem);
                continue;
            }
            let term = &mut function.blocks[b].terminator;
            // Psi represents a returned inequality as equality followed by boolean
            // negation. Reverse the comparison so CSET LO returns limit < value.
            let inverted = if let [_, boolean, retest, output, ..] = remaining {
                boolean.kind == Op::MaterializeBooleanEqual
                    && boolean.operands.len() == 1
                    && is_single_unpinned(boolean.operands[0].virtual_register)
                    && operands_unpinned(boolean)
                    && compares_with_zero(retest, boolean.operands[0].virtual_register, constant)
                    && operands_unpinned(retest)
                    && output.kind == Op::MaterializeBooleanEqual
                    && operands_unpinned(output)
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
                    )
            } else {
                false
            };
            if inverted {
                remaining[3].kind = Op::MaterializeBooleanU64LessThan;
            } else if remaining.len() == 1 {
                if !flags_dead_into_successors(term, &flags_live_on_entry) || !rewrite_branch(term)
                {
                    out.push(rem);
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
                        out.push(rem);
                        continue;
                    }
                };
                if !operands_unpinned(&remaining[1])
                    || !flags_dead_after(
                        remaining,
                        term,
                        1,
                        &cmp.implicit_defs,
                        &flags_live_on_entry,
                    )
                {
                    out.push(rem);
                    continue;
                }
                remaining[1].kind = new_kind;
            }
            let (inverse, shift, limit) = parameters(d);
            let mut materialize = |value: u64, function: &mut SelectedFunction| {
                let id = next_instruction_id(next_inst);
                let reg = alloc_scratch_vreg(function, next_reg, id, 0, class);
                (
                    reg,
                    instruction(
                        id,
                        Op::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(value)),
                        },
                        mat,
                        &[reg],
                        SelectedInstructionProvenance::default(),
                    ),
                )
            };
            let (inv, literal) = materialize(inverse, function);
            let (bound, bound_literal) = materialize(limit, function);
            out.push(literal);
            out.push(instruction(
                rem.id,
                Op::WrappingMultiplyI64,
                mul,
                &[x, inv, dst],
                rem.provenance,
            ));
            let value = if shift == 0 {
                dst
            } else {
                let id = next_instruction_id(next_inst);
                let rotated = alloc_scratch_vreg(function, next_reg, id, 1, class);
                out.push(instruction(
                    id,
                    Op::RotateRightI64Immediate { shift },
                    ror,
                    &[dst, rotated],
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
        function.blocks[b].instructions = out;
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
}
