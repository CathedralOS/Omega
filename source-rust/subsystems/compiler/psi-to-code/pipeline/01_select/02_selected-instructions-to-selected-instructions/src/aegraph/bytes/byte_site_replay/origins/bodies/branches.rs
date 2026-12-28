// Support for `origins::bodies`: extracts initial constant loop arguments for
// leaf expansions and proves when a constant caller argument makes a nested
// call unreachable in sealed Psi.
use super::super::super::bindings::expansions::{Initial, Literal};
use super::super::super::visits::{field, list};
use semantic_vocabulary::{BlockId, IntegerSign, IntegerValue, ScalarType, ValueId};
use terminal_psi::{Block, Operation, OperationKind, TerminalMachine, Terminator};

fn reaches(
    blocks: &[Block],
    entry: BlockId,
    goal: BlockId,
    forced: Option<(BlockId, BlockId)>,
) -> bool {
    let mut pending = vec![entry];
    let mut visited = vec![false; blocks.len()];
    while let Some(current) = pending.pop() {
        if current == goal {
            return true;
        }
        let index = blocks
            .iter()
            .position(|block| block.id == current)
            .expect("missing Psi successor");
        if std::mem::replace(&mut visited[index], true) {
            continue;
        }
        if let Some((guard, target)) = forced
            && current == guard
        {
            pending.push(target);
        } else {
            pending.extend(blocks[index].terminator.successor_target_iter());
        }
    }
    false
}

fn constant(rows: &[Operation], id: ValueId, kind: ScalarType) -> Option<(usize, u128)> {
    let (node, row) = rows.iter().enumerate().find(|(_, row)| {
        row.result
            .as_scalar()
            .is_some_and(|result| result.id == id && result.scalar_type == kind)
    })?;
    let OperationKind::IntegerConstant {
        value: IntegerValue::Unsigned(value),
    } = row.kind
    else {
        return None;
    };
    let ScalarType::Integer(integer) = kind else {
        return None;
    };
    let bits = integer.bits()?;
    if integer.sign() != IntegerSign::Unsigned
        || bits > 64
        || bits == 0
        || value >= (1u128 << bits)
        || row.suspension_crossing.is_some()
        || row.required_contract.is_some()
        || row.static_reach_binding.is_some()
    {
        return None;
    }
    Some((node, value))
}

pub(super) fn call_site(machine: &TerminalMachine, operation: u64) -> Option<(&Block, usize)> {
    machine.blocks.iter().find_map(|block| {
        Some((
            block,
            block
                .operations
                .iter()
                .position(|row| row.id.get() == operation)?,
        ))
    })
}

// Match the helper's actuals to the leaf's first jump in parameter order.
// Equal machine constants can be shared across different unsigned widths.
pub(super) fn initial(
    helper: &TerminalMachine,
    inner: u64,
    leaf: &TerminalMachine,
) -> Option<Vec<Initial>> {
    let (caller, position) = call_site(helper, inner)?;
    let call = caller.operations[position].module_invocation()?;
    if call.callee != leaf.id
        || !call.crash_continuations.is_empty()
        || call.arguments.len() != leaf.parameters.len()
    {
        return None;
    }
    let entry = leaf.block(&leaf.entry)?;
    let Terminator::Jump {
        target, arguments, ..
    } = &entry.terminator
    else {
        return None;
    };
    let header = leaf.block(target)?;
    if header.parameters.len() != arguments.len() || arguments.len() != leaf.parameters.len() {
        return None;
    }
    arguments
        .iter()
        .zip(&header.parameters)
        .enumerate()
        .map(|(index, (source, destination))| {
            let slot = leaf
                .parameters
                .iter()
                .position(|formal| formal.id == *source)?;
            let kind = leaf.parameters[slot].scalar_type;
            if destination.scalar_type != kind {
                return None;
            }
            let actual = call.arguments[slot];
            let (node, value) = constant(&caller.operations[..position], actual, kind)?;
            let scalar = format!("{kind:?}").replace(' ', "");
            Some(Initial {
                formal: format!(
                    "0~{scalar}~{}~Some(FunctionParameter({slot}))",
                    source.get()
                )
                .into(),
                parameter: format!(
                    "0~{scalar}~{}~Some(BlockParameter{{block:{target:?},position:{index}}})",
                    destination.id.get()
                )
                .into(),
                literal: format!(
                    "0~{scalar}~{}~Some(Node{{block:{:?},node:{node}}})",
                    actual.get(),
                    caller.id
                )
                .into(),
                value,
            })
        })
        .collect()
}

pub(super) fn excluded(
    root: &TerminalMachine,
    outer: u64,
    helper: &TerminalMachine,
    inner: u64,
    target: u64,
    arguments: &str,
) -> Option<Literal> {
    let (caller, position) = call_site(root, outer)?;
    let call = caller.operations[position].module_invocation()?;
    if call.callee != helper.id || !call.crash_continuations.is_empty() {
        return None;
    }
    let (missing, index) = call_site(helper, inner)?;
    assert_eq!(
        missing.operations[index].module_invocation()?.callee.get(),
        target
    );
    // No alternative entry via a resume, assembly exit or crash handler.
    if helper.blocks.iter().any(|block| {
        block.assembly_exit.is_some()
            || !matches!(
                block.terminator,
                Terminator::Conditional { .. }
                    | Terminator::Jump { .. }
                    | Terminator::Return { .. }
                    | Terminator::ReturnUnit { .. }
            )
            || block.operations.iter().any(|row| {
                row.suspension_crossing.is_some()
                    || row.static_reach_binding.is_some()
                    || row.required_contract.is_some()
                    || row
                        .declared_invocation()
                        .is_some_and(|invoke| !invoke.crash_continuations.is_empty())
                    || matches!(
                        row.kind,
                        OperationKind::CallMachine { .. } | OperationKind::BoundaryCall { .. }
                    )
            })
    }) || !reaches(&helper.blocks, helper.entry, missing.id, None)
    {
        return None;
    }
    for block in &helper.blocks {
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &block.terminator
        else {
            continue;
        };
        let Some(test) = block.operations.iter().position(|row| {
            row.result.as_scalar().is_some_and(|result| {
                result.id == *condition
                    && result.scalar_type
                        == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            })
        }) else {
            continue;
        };
        let OperationKind::IntegerEqual { left, right } = block.operations[test].kind else {
            continue;
        };
        for (parameter, expected) in [(left, right), (right, left)] {
            let Some(slot) = helper
                .parameters
                .iter()
                .position(|formal| formal.id == parameter)
            else {
                continue;
            };
            let kind = helper.parameters[slot].scalar_type;
            let actual = call.arguments[slot];
            let Some((node, value)) = constant(&caller.operations[..position], actual, kind) else {
                continue;
            };
            let Some((_, limit)) = constant(&block.operations[..test], expected, kind) else {
                continue;
            };
            let taken = if value == limit {
                when_true.target
            } else {
                when_false.target
            };
            if reaches(
                &helper.blocks,
                helper.entry,
                missing.id,
                Some((block.id, taken)),
            ) {
                continue;
            }
            let argument = list(arguments)
                .filter(|item| item.starts_with("Scalar { "))
                .nth(slot)
                .expect("missing literal argument");
            let source = field(argument, "source: ");
            assert!(source.starts_with("AbstractResult { "));
            assert_eq!(
                field(source, "value: "),
                format!("{actual:?}"),
                "wrong selected literal actual"
            );
            assert_eq!(
                field(source, "scalar_type: "),
                format!("{kind:?}"),
                "wrong selected literal type"
            );
            return Some(Literal {
                call: outer,
                slot,
                actual: actual.get(),
                formal: parameter.get(),
                scalar: format!("{kind:?}").replace(' ', "").into(),
                value,
                definition: caller.operations[node].id.get(),
                block: caller.id.get(),
                node,
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::EdgeId;
    use terminal_psi::SuccessorEdge;

    fn conditional(id: u64, taken: u64, other: u64) -> Block {
        let successor = |target, ordinal| SuccessorEdge {
            edge: EdgeId::new(id * 2 + ordinal).unwrap(),
            target: BlockId::new(target).unwrap(),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        };
        Block::plain(
            BlockId::new(id).unwrap(),
            Vec::new(),
            Terminator::Conditional {
                condition: ValueId::new(id).unwrap(),
                when_true: successor(taken, 0).into(),
                when_false: successor(other, 1).into(),
            },
        )
    }

    #[test]
    fn specializing_one_edge_cannot_hide_a_bypass_or_a_loop_exit() {
        let [entry, guard, body, call] = [1, 2, 3, 4].map(|id| BlockId::new(id).unwrap());
        let mut blocks = [
            conditional(1, 2, 3),
            conditional(2, 3, 4),
            conditional(3, 2, 3),
            conditional(4, 4, 4),
        ];
        assert!(reaches(&blocks, entry, call, None));
        assert!(!reaches(&blocks, entry, call, Some((guard, body))));
        assert!(reaches(&blocks, entry, call, Some((guard, call))));
        blocks[2] = conditional(3, 2, 4);
        assert!(reaches(&blocks, entry, call, Some((guard, body))));
        blocks[0] = conditional(1, 2, 4);
        blocks[2] = conditional(3, 2, 3);
        assert!(reaches(&blocks, entry, call, Some((guard, body))));
    }
}
