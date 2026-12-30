// Support module for `pressure_order`: independently certifies a candidate
// reduction rewrite before renumbering by comparing sorted call-site leaf
// signatures, verifying clobber safety, and reconstructing the exact expected
// `SelectedFunction`.
use register_model::RegisterOperandAccess::{Def, Use};
use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstructionKind as Kind, SelectedTerminator,
    VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

const NO_SOURCE: u32 = u32::MAX;

/// A DAG plan names original rows, so the only permitted change is order.
/// Check inversions directly, independently of the planner's dependency
/// bitsets. No row in a window reads implicit units, so only the final
/// clobber of each architectural unit is observable outside the window.
pub(super) fn valid_window(
    rows: &[selected_instructions::SelectedInstruction],
    order: &[usize],
    edge_arguments: &selected_instructions::scratch::StampSet,
) -> bool {
    if order.len() != rows.len() {
        return false;
    }
    let mut rank = vec![usize::MAX; rows.len()];
    for (position, &original) in order.iter().enumerate() {
        if original >= rows.len() || rank[original] != usize::MAX {
            return false;
        }
        rank[original] = position;
    }
    for (index, row) in rows.iter().enumerate() {
        if !super::dag::movable(row)
            || row
                .vreg_defs()
                .any(|value| edge_arguments.contains(value.0))
        {
            return false;
        }
        for (earlier, prior) in rows[..index].iter().enumerate() {
            if rank[earlier] < rank[index] {
                continue;
            }
            if (super::dag::load(row.kind) && super::dag::load(prior.kind))
                || prior
                    .vreg_defs()
                    .any(|output| row.vreg_uses().any(|input| output == input))
                || row.vreg_defs().any(|output| {
                    prior
                        .operands
                        .iter()
                        .any(|operand| operand.virtual_register == output)
                })
            {
                return false;
            }
        }
        for unit in &row.clobbers {
            if !rows[index + 1..]
                .iter()
                .any(|other| other.clobbers.contains(unit))
                && order[rank[index] + 1..]
                    .iter()
                    .any(|&other| rows[other].clobbers.contains(unit))
            {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
pub(super) fn valid(
    before: &SelectedFunction,
    candidate: &SelectedFunction,
    reassociated: bool,
    scheduled: bool,
) -> bool {
    let mut scratch = super::PressureOrderScratch::default();
    valid_with_scratch(before, candidate, reassociated, scheduled, &mut scratch)
}

pub(super) fn valid_with_scratch(
    before: &SelectedFunction,
    candidate: &SelectedFunction,
    reassociated: bool,
    scheduled: bool,
    scratch: &mut super::PressureOrderScratch,
) -> bool {
    check_with_scratch(before, candidate, reassociated, scheduled, scratch).is_some()
}

fn check_with_scratch(
    before: &SelectedFunction,
    candidate: &SelectedFunction,
    reassociated: bool,
    scheduled: bool,
    scratch: &mut super::PressureOrderScratch,
) -> Option<()> {
    if before.blocks.len() != 1
        || candidate.blocks.len() != 1
        || !before.boundary_settlements.is_empty()
        || !before.memory_accesses.is_empty()
        || !before.normalized_foreign_calls.is_empty()
    {
        return None;
    }
    let block = &before.blocks[0];
    if !matches!(block.terminator, SelectedTerminator::Return { .. })
        || terminator_instruction(&block.terminator).kind != Kind::ReturnScalar
    {
        return None;
    }
    let rows = &block.instructions;
    let start = rows.iter().position(|row| {
        matches!(
            row.kind,
            Kind::BitwiseXorI64
                | Kind::BitwiseAndI64
                | Kind::BitwiseOrI64
                | Kind::WrappingAddI64
                | Kind::WrappingMultiplyI64
                | Kind::WrappingSubtractI64
        )
    })?;
    let kind = rows[start].kind;
    let end = start
        + rows[start..]
            .iter()
            .take_while(|row| row.kind == kind)
            .count();
    signature_with_scratch(
        before,
        kind,
        &mut scratch.reg_state,
        &mut scratch.reg_aux,
        &mut scratch.before_leaves,
    )?;
    if scratch.before_leaves.len() != end - start + 1 {
        return None;
    }
    signature_with_scratch(
        candidate,
        kind,
        &mut scratch.reg_state,
        &mut scratch.reg_aux,
        &mut scratch.candidate_leaves,
    )?;
    if scratch.candidate_leaves != scratch.before_leaves {
        return None;
    }

    // Reconstruct only the allowed differences. Full equality also covers work,
    // operand constraints, origins, calls and the complete return contract.
    let mut expected = before.clone();
    let mut fixed = rows[..start].iter().chain(&rows[end..]);
    // Identical effects and nested crossed suffixes let us test just
    // the earliest moved reduction against the union of crossed rows.
    if rows[start..end]
        .iter()
        .any(|row| row.clobbers != rows[start].clobbers)
    {
        return None;
    }
    let mut next = start;
    let mut sequence = Vec::with_capacity(rows.len());
    for (position, actual) in candidate.blocks[0].instructions.iter().enumerate() {
        if actual.kind != kind {
            sequence.push(fixed.next()?.clone());
            continue;
        }
        if next >= end || position > next || (!scheduled && position != next) {
            return None;
        }
        let mut row = rows[next].clone();
        if next == start
            && rows[position..start].iter().any(|crossed| {
                crossed
                    .implicit_uses
                    .iter()
                    .any(|unit| row.clobbers.contains(unit))
            })
        {
            return None;
        }
        next += 1;
        if reassociated {
            // In a subtraction chain every left input, including the first
            // positive term and all partials, must retain its identity.
            if kind == Kind::WrappingSubtractI64
                && row.operands[0].virtual_register != actual.operand(0)?.virtual_register
            {
                return None;
            }
            for operand in &mut row.operands[..2] {
                operand.virtual_register = actual.operand(operand.operand)?.virtual_register;
            }
            if next < end {
                let register =
                    &mut expected.virtual_registers[row.operands[2].virtual_register.0 as usize];
                register.origin = VirtualRegisterOrigin::InstructionScratch {
                    instruction: row.id,
                    operand: 2,
                };
                register.definition_site = None;
            }
        }
        sequence.push(row);
    }
    if next != end || fixed.next().is_some() {
        return None;
    }
    expected.blocks[0].instructions = sequence;
    (expected == *candidate).then_some(())
}

// With the positive term of subtraction fixed, the admitted fold is determined
// by its leaves. Keep multiplicities, and distinguish call sites even for the same callee.
fn signature_with_scratch(
    function: &SelectedFunction,
    kind: Kind,
    register_state: &mut Vec<u32>,
    source: &mut Vec<u32>,
    leaves: &mut Vec<u32>,
) -> Option<()> {
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
    let vreg_count = function.virtual_registers.len();
    register_state.clear();
    register_state.resize(vreg_count, 0);
    for row in function.instructions_and_terminators() {
        for register in row.vreg_uses() {
            let slot = register_state.get_mut(register.0 as usize)?;
            let count = *slot & super::USE_COUNT_MASK;
            if count >= super::USE_COUNT_MASK {
                return None;
            }
            *slot = count + 1;
        }
    }
    source.clear();
    source.resize(vreg_count, NO_SOURCE);
    leaves.clear();
    let mut previous = None;
    for row in function.instructions_and_terminators() {
        let direct = matches!(
            row.kind,
            Kind::CallScalar {
                target: SelectedCallTarget::Machine(_)
            }
        );
        // The return reads ABI units but never moves or gets crossed.
        if !direct
            && !matches!(row.kind, Kind::ReturnScalar)
            && (!row.implicit_uses.is_empty()
                || (row.kind != kind
                    && !matches!(row.kind, Kind::CopyI64 | Kind::MaterializeI64 { .. })))
        {
            return None;
        }
        for input in row.vreg_uses() {
            if (register_state[input.0 as usize] & super::DEFINED_BIT) == 0
                && !function.is_entry_register(function.virtual_register(input)?)
            {
                return None;
            }
        }
        if row.kind == kind {
            let [left, right, result] = row.operands.as_slice() else {
                return None;
            };
            if [left.operand, right.operand, result.operand] != [0, 1, 2]
                || [left.access, right.access, result.access] != [Use, Use, Def]
                || !row.implicit_defs.is_empty()
                || row.provenance.has_any_obligations()
                || !row.provenance.edges_slice().is_empty()
                || !row.provenance.work_settles_only_claimed_sites()
                || row.operands.iter().any(|operand| {
                    operand.fixed_view.is_some()
                        || operand.early_clobber
                        || operand.tied_to.is_some()
                })
            {
                return None;
            }
            for operand in &row.operands {
                let register = function.virtual_register(operand.virtual_register)?;
                if register.scalar_type != word
                    || register.class != operand.class
                    || (register_state[register.id.0 as usize] & super::USE_COUNT_MASK) != 1
                {
                    return None;
                }
            }
            let inputs = [left.virtual_register, right.virtual_register];
            if previous.is_some_and(|last| {
                !inputs.contains(&last) || (kind == Kind::WrappingSubtractI64 && last != inputs[0])
            }) {
                return None;
            }
            for input in inputs.into_iter().filter(|input| Some(*input) != previous) {
                let call_id = source[input.0 as usize];
                if call_id == NO_SOURCE {
                    return None;
                }
                leaves.push(call_id);
            }
            previous = Some(result.virtual_register);
        }
        let call = if direct {
            if row.id.0 == NO_SOURCE {
                return None;
            }
            row.id.0
        } else if row.kind == Kind::CopyI64 && row.vreg_uses().count() == 1 {
            source[row.vreg_uses().next()?.0 as usize]
        } else {
            NO_SOURCE
        };
        for output in row.vreg_defs() {
            let register = function.virtual_register(output)?;
            let index = output.0 as usize;
            let state = register_state[index];
            if (state & super::DEFINED_BIT) != 0 || function.is_entry_register(register) {
                return None;
            }
            register_state[index] = state | super::DEFINED_BIT;
            if register.scalar_type == word && (state & super::USE_COUNT_MASK) == 1 {
                source[index] = call;
            }
        }
    }
    if leaves.len() > 1 {
        if !leaves.is_sorted() {
            leaves.sort_unstable();
        }
        if leaves.windows(2).any(|pair| pair[0] == pair[1]) {
            return None;
        }
    }
    Some(())
}
