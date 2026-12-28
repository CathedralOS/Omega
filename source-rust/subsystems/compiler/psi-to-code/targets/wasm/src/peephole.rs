// Support pass in `wasm` that compacts redundant local/stack instruction pairs,
// propagates lexically-dominated immutable constant locals, folds constant
// casts and inverted comparisons, removes unread `local.tee`/pure stores, and
// compacts live local indices before serialization while keeping the codec
// literal for malformed-module tests.
use super::codec::{Instruction, ValType};

pub(super) fn compact_body(body: &mut Vec<Instruction>, local_count: usize) {
    use Instruction::*;
    // The written prefix doubles as a stack. Removing one pair can expose another.
    let mut written = 0;
    for read in 0..body.len() {
        match (body[..written].last(), &body[read]) {
            (Some(LocalSet(destination)), LocalGet(source)) if destination == source => {
                body[written - 1] = LocalTee(*source);
            }
            (Some(LocalTee(local)), Drop) => body[written - 1] = LocalSet(*local),
            (Some(LocalTee(destination)), LocalSet(source)) if destination == source => {
                body[written - 1] = LocalSet(*source);
            }
            (Some(I32Const(_) | I64Const(_) | F32Const(_) | F64Const(_)), Drop) => written -= 1,
            // Never hide an invalid local index from binary validation.
            (Some(LocalGet(local)), Drop) if (*local as usize) < local_count => written -= 1,
            (Some(LocalGet(source)), LocalSet(destination))
                if source == destination && (*source as usize) < local_count =>
            {
                written -= 1;
            }
            (Some(LocalGet(source)), LocalTee(destination))
                if source == destination && (*source as usize) < local_count => {}
            _ => {
                if written != read {
                    body.swap(written, read);
                }
                written += 1;
            }
        }
    }
    body.truncate(written);
}

pub(super) fn optimize_function_locals(
    body: &mut Vec<Instruction>,
    parameter_count: usize,
    locals: &mut Vec<ValType>,
) {
    let total_locals = parameter_count + locals.len();
    if body.is_empty() || total_locals == 0 {
        return;
    }

    for _ in 0..2 {
        let mut changed = false;
        changed |= propagate_constant_locals(body, parameter_count, total_locals);
        changed |= fold_constant_casts_and_comparisons(body);
        let len_before = body.len();
        compact_body(body, total_locals);
        changed |= body.len() != len_before;
        changed |= eliminate_dead_local_writes(body, parameter_count, total_locals);
        if !changed {
            break;
        }
    }
    compact_live_locals(body, parameter_count, locals);
}

#[derive(Clone, Copy)]
enum ScalarConst {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
}

impl ScalarConst {
    fn to_instruction(self) -> Instruction {
        match self {
            Self::I32(value) => Instruction::I32Const(value),
            Self::I64(value) => Instruction::I64Const(value),
            Self::F32(bits) => Instruction::F32Const(bits),
            Self::F64(bits) => Instruction::F64Const(bits),
        }
    }
}

fn as_scalar_const(instruction: &Instruction) -> Option<ScalarConst> {
    if let Instruction::I32Const(value) = *instruction {
        Some(ScalarConst::I32(value))
    } else if let Instruction::I64Const(value) = *instruction {
        Some(ScalarConst::I64(value))
    } else if let Instruction::F32Const(bits) = *instruction {
        Some(ScalarConst::F32(bits))
    } else if let Instruction::F64Const(bits) = *instruction {
        Some(ScalarConst::F64(bits))
    } else {
        None
    }
}

/// Propagates immutable non-parameter locals initialized once via `const; local.set L`
/// to every `local.get L` that is lexically dominated by that write inside Wasm's
/// structured control tree, then removes the dead initializer pair.
fn propagate_constant_locals(
    body: &mut Vec<Instruction>,
    parameter_count: usize,
    total_locals: usize,
) -> bool {
    let mut write_count = vec![0u32; total_locals];
    let mut const_value: Vec<Option<ScalarConst>> = vec![None; total_locals];
    let mut write_position: Vec<usize> = vec![usize::MAX; total_locals];
    let mut write_scope_id: Vec<u32> = vec![0; total_locals];
    let mut read_safe = vec![true; total_locals];

    let mut scope_stack: Vec<u32> = vec![0];
    let mut next_scope_id: u32 = 1;

    for index in 0..body.len() {
        let current_scope = *scope_stack.last().unwrap_or(&0);
        if matches!(
            body[index],
            Instruction::Block(_) | Instruction::Loop(_) | Instruction::If(_)
        ) {
            scope_stack.push(next_scope_id);
            next_scope_id = next_scope_id.wrapping_add(1);
        } else if matches!(body[index], Instruction::Else) {
            if scope_stack.len() > 1 {
                scope_stack.pop();
            }
            scope_stack.push(next_scope_id);
            next_scope_id = next_scope_id.wrapping_add(1);
        } else if matches!(body[index], Instruction::End) {
            if scope_stack.len() > 1 {
                scope_stack.pop();
            }
        } else if let Instruction::LocalSet(local) = body[index] {
            let local_index = local as usize;
            if local_index >= parameter_count && local_index < total_locals {
                write_count[local_index] = write_count[local_index].saturating_add(1);
                if write_count[local_index] == 1 && index > 0 {
                    if let Some(constant) = as_scalar_const(&body[index - 1]) {
                        const_value[local_index] = Some(constant);
                        write_position[local_index] = index;
                        write_scope_id[local_index] = current_scope;
                    }
                } else {
                    const_value[local_index] = None;
                }
            }
        } else if let Instruction::LocalTee(local) = body[index] {
            let local_index = local as usize;
            if local_index >= parameter_count && local_index < total_locals {
                write_count[local_index] = write_count[local_index].saturating_add(2);
                const_value[local_index] = None;
            }
        } else if let Instruction::LocalGet(local) = body[index] {
            let local_index = local as usize;
            if local_index >= parameter_count && local_index < total_locals {
                let def_scope = write_scope_id[local_index];
                // Safe iff written before this read AND the defining lexical scope
                // is still active on `scope_stack` (strictly dominates this read).
                if write_count[local_index] != 1 || !scope_stack.contains(&def_scope) {
                    read_safe[local_index] = false;
                }
            }
        }
    }

    let mut propagatable = vec![false; total_locals];
    let mut any_propagatable = false;
    for local_index in parameter_count..total_locals {
        if write_count[local_index] == 1
            && const_value[local_index].is_some()
            && read_safe[local_index]
        {
            propagatable[local_index] = true;
            any_propagatable = true;
        }
    }
    if !any_propagatable {
        return false;
    }

    let mut dead_positions = vec![false; body.len()];
    for local_index in parameter_count..total_locals {
        if propagatable[local_index] {
            let pos = write_position[local_index];
            dead_positions[pos - 1] = true;
            dead_positions[pos] = true;
        }
    }

    let mut written = 0usize;
    for read in 0..body.len() {
        if dead_positions[read] {
            continue;
        }
        let replacement = if let Instruction::LocalGet(local) = body[read] {
            let local_index = local as usize;
            if local_index < total_locals && propagatable[local_index] {
                const_value[local_index].map(ScalarConst::to_instruction)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(instruction) = replacement {
            body[written] = instruction;
        } else if written != read {
            body.swap(written, read);
        }
        written += 1;
    }
    body.truncate(written);
    true
}

fn invert_comparison(instruction: &Instruction) -> Option<Instruction> {
    use Instruction::*;
    const PAIRS: &[(Instruction, Instruction)] = &[
        (I32Eq, I32Ne),
        (I32Ne, I32Eq),
        (I32LtS, I32GeS),
        (I32LeS, I32GtS),
        (I32GtS, I32LeS),
        (I32GeS, I32LtS),
        (I32LtU, I32GeU),
        (I32LeU, I32GtU),
        (I32GtU, I32LeU),
        (I32GeU, I32LtU),
        (I64Eq, I64Ne),
        (I64Ne, I64Eq),
        (I64LtS, I64GeS),
        (I64LeS, I64GtS),
        (I64GtS, I64LeS),
        (I64GeS, I64LtS),
        (I64LtU, I64GeU),
        (I64LeU, I64GtU),
        (I64GtU, I64LeU),
        (I64GeU, I64LtU),
    ];
    PAIRS
        .iter()
        .find(|(source, _)| source == instruction)
        .map(|(_, inverted)| inverted.clone())
}

fn fold_constant_casts_and_comparisons(body: &mut Vec<Instruction>) -> bool {
    use Instruction::*;
    let mut written = 0usize;
    let mut changed = false;
    for read in 0..body.len() {
        let folded = match (body[..written].last(), &body[read]) {
            (Some(I64Const(value)), I32WrapI64) => Some(I32Const(*value as i32)),
            (Some(I32Const(value)), I64ExtendI32S) => Some(I64Const(i64::from(*value))),
            (Some(I32Const(value)), I64ExtendI32U) => Some(I64Const(i64::from(*value as u32))),
            (Some(previous), I32Eqz) => invert_comparison(previous),
            _ => None,
        };
        if let Some(instruction) = folded {
            body[written - 1] = instruction;
            changed = true;
        } else {
            if written != read {
                body.swap(written, read);
            }
            written += 1;
        }
    }
    body.truncate(written);
    changed
}

fn eliminate_dead_local_writes(
    body: &mut Vec<Instruction>,
    parameter_count: usize,
    total_locals: usize,
) -> bool {
    let mut read_count = vec![0u32; total_locals];
    for instruction in body.iter() {
        if let Instruction::LocalGet(local) = *instruction {
            let local_index = local as usize;
            if local_index < total_locals {
                read_count[local_index] = read_count[local_index].saturating_add(1);
            }
        }
    }

    let mut written = 0usize;
    let mut changed = false;
    for read in 0..body.len() {
        if let Instruction::LocalTee(local) = body[read]
            && (local as usize) >= parameter_count
            && (local as usize) < total_locals
            && read_count[local as usize] == 0
        {
            // Value is already on top of the stack and `local` is never read.
            changed = true;
            continue;
        }
        if let Instruction::LocalSet(local) = body[read]
            && (local as usize) >= parameter_count
            && (local as usize) < total_locals
            && read_count[local as usize] == 0
        {
            let prev_is_pure = body[..written].last().is_some_and(|instruction| {
                matches!(
                    instruction,
                    Instruction::I32Const(_)
                        | Instruction::I64Const(_)
                        | Instruction::F32Const(_)
                        | Instruction::F64Const(_)
                        | Instruction::LocalGet(_)
                )
            });
            if prev_is_pure {
                written -= 1;
                changed = true;
                continue;
            }
        }
        if written != read {
            body.swap(written, read);
        }
        written += 1;
    }
    body.truncate(written);
    changed
}

fn compact_live_locals(
    body: &mut [Instruction],
    parameter_count: usize,
    locals: &mut Vec<ValType>,
) {
    let total_locals = parameter_count + locals.len();
    let mut used = vec![false; total_locals];
    for instruction in body.iter() {
        if let Instruction::LocalGet(local)
        | Instruction::LocalSet(local)
        | Instruction::LocalTee(local) = *instruction
        {
            let local_index = local as usize;
            if local_index < total_locals {
                used[local_index] = true;
            }
        }
    }

    let mut remap = vec![u32::MAX; total_locals];
    for (index, slot) in remap.iter_mut().enumerate().take(parameter_count) {
        *slot = index as u32;
    }
    let mut new_locals = Vec::with_capacity(locals.len());
    for old_index in parameter_count..total_locals {
        if used[old_index] {
            let new_index = (parameter_count + new_locals.len()) as u32;
            remap[old_index] = new_index;
            new_locals.push(locals[old_index - parameter_count]);
        }
    }
    if new_locals.len() == locals.len() {
        return;
    }
    for instruction in body.iter_mut() {
        if let Instruction::LocalGet(local)
        | Instruction::LocalSet(local)
        | Instruction::LocalTee(local) = instruction
        {
            let local_index = *local as usize;
            if local_index < total_locals && remap[local_index] != u32::MAX {
                *local = remap[local_index];
            }
        }
    }
    *locals = new_locals;
}
