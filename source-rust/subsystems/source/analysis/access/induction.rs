// Backward unit-step induction search over intra-cycle scalar transfers for `access::findings`.
use super::super::timings::bytes;
use semantic_vocabulary::{BlockId, IntegerValue, ValueId};
use terminal_psi::{OperationKind, TerminalMachine};

struct Transfer {
    result: ValueId,
    source: ValueId,
    unit_step: bool, // True only for `left +/- 1`; false for block-parameter forwarding.
}

pub(super) struct Transfers(Vec<Transfer>);

impl Transfers {
    pub(super) fn collect(machine: &TerminalMachine, cycle: &[BlockId], peak: &mut usize) -> Self {
        let blocks = cycle.iter().filter_map(|block| machine.block(block));
        let mut units: Vec<_> = blocks
            .clone()
            .flat_map(|block| &block.operations)
            .filter(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1) | IntegerValue::Signed(1)
                    }
                )
            })
            .filter_map(|operation| Some(operation.result.as_scalar()?.id))
            .collect();
        units.sort_unstable();
        let mut edges = Vec::new();
        for block in blocks {
            for operation in &block.operations {
                if let OperationKind::ExactIntegerAdd { left, right, .. }
                | OperationKind::ExactIntegerSubtract { left, right, .. } = operation.kind
                    && units.binary_search(&right).is_ok()
                    && let Some(result) = operation.result.as_scalar()
                {
                    edges.push(Transfer {
                        result: result.id,
                        source: left,
                        unit_step: true,
                    });
                }
            }
            for target in block.terminator.successor_target_iter() {
                // `cycle` is sorted by BlockId (:CycleKey), so binary search keeps edge filtering O(log N).
                if cycle.binary_search(&target).is_err() {
                    continue;
                }
                let Some(destination) = machine.block(&target) else {
                    continue;
                };
                for arguments in block.terminator.scalar_arguments_to(target) {
                    for (parameter, &source) in destination.parameters.iter().zip(arguments) {
                        edges.push(Transfer {
                            result: parameter.id,
                            source,
                            unit_step: false,
                        });
                    }
                }
            }
        }
        edges.sort_unstable_by_key(|edge| edge.result);
        *peak = bytes(&units) + bytes(&edges);
        Self(edges)
    }

    // Walk backwards through forwarded arguments and +/- 1 steps. `seen[start]`
    // tracks two states per value (`stepped = false | true`) and we never take
    // a second `unit_step`, so a path succeeds iff it returns to `index`
    // through exactly one +/- 1 step (excluding loop-invariant forwards).
    pub(super) fn steps(&self, index: ValueId, peak: &mut usize) -> bool {
        let mut pending = vec![(index, false)];
        let mut seen = vec![[false; 2]; self.0.len()];
        let found = self.search(index, &mut pending, &mut seen);
        *peak = (*peak).max(bytes(&self.0) + bytes(&pending) + bytes(&seen));
        found
    }

    fn search(
        &self,
        index: ValueId,
        pending: &mut Vec<(ValueId, bool)>,
        seen: &mut [[bool; 2]],
    ) -> bool {
        while let Some((value, stepped)) = pending.pop() {
            let start = self.0.partition_point(|edge| edge.result < value);
            let Some(visited) = seen.get_mut(start) else {
                continue;
            };
            if self.0[start].result != value
                || std::mem::replace(&mut visited[usize::from(stepped)], true)
            {
                continue;
            }
            for edge in self.0[start..]
                .iter()
                .take_while(|edge| edge.result == value)
            {
                if stepped && edge.unit_step {
                    continue;
                }
                let advanced = stepped || edge.unit_step;
                if advanced && edge.source == index {
                    return true;
                }
                pending.push((edge.source, advanced));
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Enumerate all absent, forwarding and step edges on three vertices.
    // Independently split each witness at its unique step. Simple forwarding
    // paths on either side need at most one intermediate vertex.
    #[test]
    fn every_three_value_graph_agrees_with_enumerated_witnesses() {
        let values = [1, 2, 3].map(|raw| ValueId::new(raw).unwrap());
        for graph in 0..3usize.pow(9) {
            let mut code = graph;
            let mut edges = Vec::new();
            for result in values {
                for source in values {
                    if !code.is_multiple_of(3) {
                        edges.push(Transfer {
                            result,
                            source,
                            unit_step: code % 3 == 2,
                        });
                    }
                    code /= 3;
                }
            }
            let transfers = Transfers(edges);
            let direct = |from, to| {
                transfers
                    .0
                    .iter()
                    .any(|edge| !edge.unit_step && edge.result == from && edge.source == to)
            };
            let forwarded = |from, to| {
                from == to
                    || direct(from, to)
                    || values
                        .into_iter()
                        .any(|middle| direct(from, middle) && direct(middle, to))
            };
            for index in values {
                let expected = transfers.0.iter().any(|edge| {
                    edge.unit_step && forwarded(index, edge.result) && forwarded(edge.source, index)
                });
                assert_eq!(
                    transfers.steps(index, &mut 0),
                    expected,
                    "graph {graph}, {index:?}"
                );
            }
        }
    }

    #[test]
    fn only_forwarding_cycles_with_one_step_show_an_induction() {
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let third = ValueId::new(3).unwrap();
        let mut transfers = Transfers(vec![
            Transfer {
                result: first,
                source: second,
                unit_step: false,
            },
            Transfer {
                result: second,
                source: third,
                unit_step: false,
            },
            Transfer {
                result: third,
                source: first,
                unit_step: false,
            },
        ]);
        assert!(!transfers.steps(second, &mut 0));
        transfers.0[0].unit_step = true;
        assert!(transfers.steps(second, &mut 0));
        transfers.0[2].unit_step = true;
        assert!(!transfers.steps(second, &mut 0));
        transfers.0[2].source = third;
        assert!(!transfers.steps(first, &mut 0));
    }
}
