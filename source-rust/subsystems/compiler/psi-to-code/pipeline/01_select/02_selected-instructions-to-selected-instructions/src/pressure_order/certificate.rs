//! Compare selected-word semantics and the exact non-reduction transcript.
//! Input is an admitted selected function. Instruction IDs still name original rows.
use register_model::RegisterOperandAccess::{Def, Use};
use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstructionKind as Kind, SelectedTerminator,
    VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

pub(super) fn valid(
    before: &SelectedFunction,
    candidate: &SelectedFunction,
    reassociated: bool,
    scheduled: bool,
) -> bool {
    check(before, candidate, reassociated, scheduled).is_some()
}

fn check(
    before: &SelectedFunction,
    candidate: &SelectedFunction,
    reassociated: bool,
    scheduled: bool,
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
    let leaves = signature(before, kind)?;
    if leaves.len() != end - start + 1 || signature(candidate, kind)? != leaves {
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
fn signature(function: &SelectedFunction, kind: Kind) -> Option<Vec<u32>> {
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
    let mut uses = vec![0usize; function.virtual_registers.len()];
    for row in function.instructions_and_terminators() {
        for register in row.vreg_uses() {
            *uses.get_mut(register.0 as usize)? += 1;
        }
    }
    let mut defined = vec![false; uses.len()];
    let mut source = vec![None; uses.len()];
    let mut leaves = Vec::new();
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
            if !defined[input.0 as usize]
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
                || !row.provenance.obligations.is_empty()
                || !row.provenance.edges.is_empty()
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
                    || uses[register.id.0 as usize] != 1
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
                leaves.push(source[input.0 as usize]?);
            }
            previous = Some(result.virtual_register);
        }
        let call = if direct {
            Some(row.id.0)
        } else if row.kind == Kind::CopyI64 && row.vreg_uses().count() == 1 {
            source[row.vreg_uses().next()?.0 as usize]
        } else {
            None
        };
        for output in row.vreg_defs() {
            let register = function.virtual_register(output)?;
            let index = output.0 as usize;
            if defined[index] || function.is_entry_register(register) {
                return None;
            }
            defined[index] = true;
            if register.scalar_type == word && uses[index] == 1 {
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
    Some(leaves)
}
