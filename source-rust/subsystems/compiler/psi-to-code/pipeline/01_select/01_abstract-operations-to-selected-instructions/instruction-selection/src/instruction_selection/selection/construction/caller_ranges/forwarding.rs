// Anchor for the parameter-range forwarding graph used by `caller_ranges`.
// Each recorded `Entry` tracks a parameter's original proved `ValueRange`,
// the union of already-known incoming bounds (`incoming`), and how many
// parent-parameter edges are still unresolved (`pending`).
//
// `resolve` first retires edges whose parent has no recorded entry (such as a
// public entry parameter, whose original range is still sound), then runs a
// reverse-topological worklist (`propagate`) that fires each entry only once
// `pending` reaches zero. If any block-parameter entries remain pending after
// the acyclic worklist stalls, `cycles::resolve` closes strongly connected
// components of simultaneous scalar block copies over their external inputs.

mod cycles;

use super::join_inputs;
use operation_evidence::provenance::ValueDefinitionSite;
use operation_evidence::value_ranges::ValueRange;
use selected_instructions::{VirtualRegister, VirtualRegisterOrigin};
use semantic_vocabulary::{MachineId, ScalarType, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Parameter {
    pub(super) machine: MachineId,
    definition: ValueDefinitionSite, // Distinguishes entry parameters from block parameters and slots.
    value: ValueId,
    scalar: ScalarType,
}

impl Parameter {
    pub(super) fn entry(
        machine: MachineId,
        parameter: &legalized_operations::LegalizedScalarParameter,
    ) -> Self {
        Self {
            machine,
            definition: parameter.definition_site,
            value: parameter.value,
            scalar: parameter.scalar_type.as_checking(),
        }
    }

    pub(super) fn is_block(self) -> bool {
        matches!(self.definition, ValueDefinitionSite::BlockParameter { .. })
    }

    // Call only for a register already present in SelectedValueRanges. That
    // table establishes canonical representation and a single definition.
    pub(super) fn of(machine: MachineId, register: &VirtualRegister) -> Option<Self> {
        let definition = register.definition_site?;
        let value = match (definition, register.origin) {
            (
                ValueDefinitionSite::FunctionParameter(slot),
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index,
                    source_value,
                },
            )
            | (
                ValueDefinitionSite::BlockParameter { position: slot, .. },
                VirtualRegisterOrigin::BlockParameter {
                    parameter_index,
                    source_value,
                    ..
                },
            ) if parameter_index == slot as usize => source_value,
            (
                ValueDefinitionSite::FunctionParameter(_)
                | ValueDefinitionSite::BlockParameter { .. },
                VirtualRegisterOrigin::InstructionResult { source_value, .. },
            ) => source_value,
            _ => return None,
        };
        Some(Self {
            machine,
            definition,
            value,
            scalar: register.scalar_type,
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Argument {
    pub(super) range: ValueRange, // Proved range at the call or transfer site (may include local guards).
    pub(super) parameter: Option<Parameter>, // Some when the argument is itself a forwardable parameter.
}

pub(super) const NO_ENTRY: u32 = u32::MAX; // Sentinel for unassigned node/component indices.

struct Entry {
    parameter: Parameter,
    original: ValueRange, // Range already present in `selected_value_ranges` before refinement.
    range: ValueRange, // Current best proved range; monotonically intersected with incoming bounds.
    incoming: Option<ValueRange>, // Union of all resolved incoming argument ranges so far.
    pending: u32,      // Remaining unresolved parent-parameter edges; entry fires when this hits 0.
}

impl Entry {
    fn include(&mut self, range: ValueRange) {
        self.incoming = Some(self.incoming.map_or(range, |other| other.union(range)));
    }
}

type Edge = (Parameter, u32, ValueRange);

fn outgoing(edges: &[Edge], key: Parameter) -> impl Iterator<Item = (u32, ValueRange)> + '_ {
    let start = edges.partition_point(|edge| edge.0 < key);
    edges[start..]
        .iter()
        .take_while(move |edge| edge.0 == key)
        .map(|&(_, child, range)| (child, range))
}

#[derive(Default)]
pub(super) struct Forwarding {
    entries: Vec<Entry>,
    edges: Vec<Edge>,
}

impl Forwarding {
    // Join the per-caller block records only when at least one proved
    // call actually forwards a block parameter. Child indices are local.
    pub(super) fn append(&mut self, mut part: Self) -> Option<()> {
        let base = u32::try_from(self.entries.len()).ok()?;
        base.checked_add(u32::try_from(part.entries.len()).ok()?)?;
        for (_, child, _) in &mut part.edges {
            *child = child.checked_add(base)?;
        }
        self.entries.append(&mut part.entries);
        self.edges.append(&mut part.edges);
        Some(())
    }

    // Only collect predecessor lists for callers forwarding a block value.
    pub(super) fn block_callers(&self) -> Vec<MachineId> {
        let mut callers: Vec<_> = self
            .edges
            .iter()
            .filter_map(|(parent, _, _)| {
                matches!(
                    parent.definition,
                    ValueDefinitionSite::BlockParameter { .. }
                )
                .then_some(parent.machine)
            })
            .collect();
        callers.sort_unstable();
        callers.dedup();
        callers
    }

    pub(super) fn record<Key: Ord>(
        &mut self,
        parameter: Parameter,
        original: ValueRange,
        count: usize,
        inputs: impl ExactSizeIterator<Item = Option<(Key, Argument)>>,
    ) {
        let Some(child) = u32::try_from(self.entries.len())
            .ok()
            .filter(|&id| id < NO_ENTRY)
        else {
            return;
        };
        let before = self.edges.len();
        let mut entry = Entry {
            parameter,
            original,
            range: original,
            incoming: None,
            pending: 0,
        };
        let direct = join_inputs(
            count,
            inputs.map(|input| {
                let (site, argument) = input?;
                if let Some(parent) = argument.parameter {
                    entry.pending = entry.pending.checked_add(1)?;
                    self.edges.push((parent, child, argument.range));
                } else {
                    entry.include(argument.range);
                }
                Some((site, argument.range))
            }),
        );
        if let Some(range) = direct.and_then(|bound| original.intersect(bound)) {
            entry.range = range;
            self.entries.push(entry);
        } else {
            // A missing site or argument invalidates the whole join.
            self.edges.truncate(before);
        }
    }

    pub(super) fn resolve(mut self) -> Vec<(Parameter, ValueRange)> {
        let mut changes = Vec::new();
        if !self.edges.is_empty() {
            let mut keys: Vec<_> = self.entries.iter().map(|entry| entry.parameter).collect();
            keys.sort_unstable();
            if keys.windows(2).any(|pair| pair[0] == pair[1]) {
                return changes;
            }
            // No inferred bound for this caller (e.g. a public entry).
            // Its original, independently proved word still participates.
            self.edges.retain(|&(parent, child, range)| {
                if keys.binary_search(&parent).is_ok() {
                    return true;
                }
                let entry = &mut self.entries[child as usize];
                entry.include(range);
                entry.pending -= 1;
                false
            });
            self.edges.sort_unstable_by_key(|edge| edge.0);
            let mut ready: Vec<u32> = self
                .entries
                .iter()
                .enumerate()
                .filter_map(|(index, entry)| (entry.pending == 0).then_some(index as u32))
                .collect();
            self.propagate(&mut ready);
            cycles::resolve(&mut self);
        }
        changes.extend(self.entries.into_iter().filter_map(|entry| {
            (entry.range != entry.original).then_some((entry.parameter, entry.range))
        }));
        changes.sort_unstable_by_key(|row| row.0);
        changes
    }

    fn propagate(&mut self, ready: &mut Vec<u32>) {
        while let Some(index) = ready.pop() {
            let parent = &self.entries[index as usize];
            let range = parent.range;
            for (child, actual) in outgoing(&self.edges, parent.parameter) {
                let entry = &mut self.entries[child as usize];
                if entry.pending == 0 {
                    // Internal edges of a group proved simultaneously.
                    continue;
                }
                entry.include(actual.intersect(range).unwrap_or(actual));
                entry.pending -= 1;
                if entry.pending == 0 {
                    if let Some(bound) = entry.incoming.and_then(|all| entry.range.intersect(all)) {
                        entry.range = bound;
                    }
                    ready.push(child);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Site;
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, OperationId};

    const WORD: ValueRange = ValueRange {
        min: 0,
        max: u64::MAX as i128,
    };
    const BYTE: ValueRange = ValueRange { min: 0, max: 255 };

    fn parameter(machine: u64) -> Parameter {
        Parameter {
            machine: MachineId::new(machine).unwrap(),
            value: ValueId::new(1).unwrap(),
            definition: ValueDefinitionSite::FunctionParameter(0),
            scalar: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        }
    }

    fn arg(site: u64, from: Option<Parameter>, range: ValueRange) -> Option<(Site, Argument)> {
        Some((
            (MachineId::new(1).unwrap(), OperationId::new(site).unwrap()),
            Argument {
                range,
                parameter: from,
            },
        ))
    }

    #[test]
    fn forwarding_waits_for_every_input_in_reverse_order() {
        let mut graph = Forwarding::default();
        let (first, second, third, fourth) =
            (parameter(1), parameter(2), parameter(3), parameter(4));
        let wide = ValueRange { min: 256, max: 256 };
        graph.record(
            fourth,
            WORD,
            2,
            [arg(1, Some(third), WORD), arg(2, None, wide)].into_iter(),
        );
        graph.record(
            third,
            WORD,
            2,
            [arg(1, Some(first), WORD), arg(2, Some(second), WORD)].into_iter(),
        );
        graph.record(second, WORD, 1, [arg(1, Some(first), WORD)].into_iter());
        graph.record(first, WORD, 1, [arg(1, None, BYTE)].into_iter());
        assert_eq!(
            graph.resolve(),
            vec![
                (first, BYTE),
                (second, BYTE),
                (third, BYTE),
                (fourth, ValueRange { min: 0, max: 256 })
            ]
        );
    }

    #[test]
    fn block_inputs_require_distinct_transfers_and_a_matching_definition() {
        use semantic_vocabulary::{BlockId, EdgeId};

        let source = parameter(1);
        let block = |id| Parameter {
            definition: ValueDefinitionSite::BlockParameter {
                block: BlockId::new(id).unwrap(),
                position: 0,
            },
            ..source
        };
        let destination = parameter(2);
        let edge = |index, parent, range| {
            Some((
                EdgeId::new(index).unwrap(),
                Argument {
                    parameter: parent,
                    range,
                },
            ))
        };
        let entry = edge(1, Some(source), WORD);
        let literal = ValueRange { min: 256, max: 256 };
        let resolve = |forwarded, back_edge| {
            let mut graph = Forwarding::default();
            graph.record(
                destination,
                WORD,
                1,
                [arg(1, Some(forwarded), WORD)].into_iter(),
            );
            assert_eq!(graph.block_callers(), [source.machine]);
            graph.record(block(2), WORD, 2, [entry, back_edge].into_iter());
            graph.record(source, WORD, 1, [arg(1, None, BYTE)].into_iter());
            graph
                .resolve()
                .into_iter()
                .find(|(key, _)| *key == destination)
                .map(|(_, range)| range)
        };
        assert_eq!(
            resolve(block(2), edge(2, None, literal)),
            ValueRange::new(0, 256)
        );
        assert_eq!(resolve(block(2), None), None);
        assert_eq!(resolve(block(2), entry), None);
        assert_eq!(resolve(block(3), edge(2, None, literal)), None);
    }

    fn block_parameter(slot: u32) -> Parameter {
        Parameter {
            definition: ValueDefinitionSite::BlockParameter {
                block: semantic_vocabulary::BlockId::new(2).unwrap(),
                position: slot,
            },
            value: ValueId::new(u64::from(slot) + 6).unwrap(),
            ..parameter(1)
        }
    }

    #[test]
    fn every_three_word_copy_graph_preserves_the_hull_of_reachable_inputs() {
        // A source supplies 9, 255 or 256. Enumerate all subsets of sources
        // and all directed copies. Track the individual values for three
        // simultaneous steps, independently of the interval solver.
        let values = [9_i128, 255, 256];
        let slots = [block_parameter(0), block_parameter(1), block_parameter(2)];
        for copies in 0..512_u16 {
            let sends = |from: usize, to: usize| copies & (1 << (from * 3 + to)) != 0;
            for initial in 1..8_u8 {
                let mut reachable: [u8; 3] =
                    std::array::from_fn(|bit_index| initial & (1 << bit_index));
                for _ in 0..3 {
                    let prior = reachable;
                    for (to, set) in reachable.iter_mut().enumerate() {
                        for (from, bits) in prior.into_iter().enumerate() {
                            if sends(from, to) {
                                *set |= bits;
                            }
                        }
                    }
                }
                if reachable.contains(&0) {
                    continue;
                }
                let mut graph = Forwarding::default();
                for (to, &target) in slots.iter().enumerate().rev() {
                    let mut sources = Vec::new();
                    if initial & (1 << to) != 0 {
                        let value = values[to];
                        sources.push(arg(
                            1,
                            None,
                            ValueRange {
                                min: value,
                                max: value,
                            },
                        ));
                    }
                    for (from, &source) in slots.iter().enumerate() {
                        if sends(from, to) {
                            sources.push(arg(from as u64 + 2, Some(source), WORD));
                        }
                    }
                    graph.record(target, WORD, sources.len(), sources.into_iter());
                }
                let changes = graph.resolve();
                for (target, bits) in slots.into_iter().zip(reachable) {
                    let min = values[bits.trailing_zeros() as usize];
                    let max = values[bits.ilog2() as usize];
                    assert!(
                        changes.contains(&(target, ValueRange { min, max })),
                        "copies={copies:09b}, inputs={initial:03b}, target={target:?}, got {changes:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_missing_base_case_or_recursive_call_blocks_loop_inference() {
        let (first, second, third) = (block_parameter(0), block_parameter(1), block_parameter(2));
        let callee = parameter(2);
        let mut graph = Forwarding::default();
        graph.record(first, WORD, 1, [arg(1, Some(second), WORD)].into_iter());
        graph.record(second, WORD, 1, [arg(1, Some(first), WORD)].into_iter());
        // A later cycle with an independent seed cannot ignore a predecessor
        // which has no base case of its own.
        graph.record(
            third,
            WORD,
            3,
            [
                arg(1, Some(second), WORD),
                arg(2, Some(third), WORD),
                arg(3, None, BYTE),
            ]
            .into_iter(),
        );
        graph.record(callee, WORD, 1, [arg(1, Some(third), WORD)].into_iter());
        assert!(graph.resolve().is_empty());

        let mut graph = Forwarding::default();
        graph.record(first, WORD, 1, [arg(1, Some(callee), WORD)].into_iter());
        graph.record(
            callee,
            WORD,
            2,
            [arg(1, None, BYTE), arg(2, Some(first), WORD)].into_iter(),
        );
        assert!(graph.resolve().is_empty());
    }

    #[test]
    fn circular_or_missing_proofs_cannot_bound_a_word() {
        let mut graph = Forwarding::default();
        let (first, second, third, fourth) =
            (parameter(1), parameter(2), parameter(3), parameter(4));
        graph.record(
            first,
            WORD,
            2,
            [arg(1, Some(second), WORD), arg(2, None, BYTE)].into_iter(),
        );
        graph.record(second, WORD, 1, [arg(1, Some(first), WORD)].into_iter());
        graph.record(
            third,
            WORD,
            2,
            [arg(1, Some(second), WORD), None].into_iter(),
        );
        graph.record(fourth, WORD, 1, [arg(1, Some(third), WORD)].into_iter());
        assert!(graph.resolve().is_empty());
    }

    #[test]
    fn a_different_slot_or_value_cannot_borrow_a_bound() {
        let mut graph = Forwarding::default();
        let (first, second, third) = (parameter(1), parameter(2), parameter(3));
        graph.record(first, WORD, 1, [arg(1, None, BYTE)].into_iter());
        let other_slot = Parameter {
            definition: ValueDefinitionSite::FunctionParameter(1),
            ..first
        };
        let other_value = Parameter {
            value: ValueId::new(2).unwrap(),
            ..first
        };
        graph.record(
            second,
            WORD,
            1,
            [arg(1, Some(other_slot), WORD)].into_iter(),
        );
        graph.record(
            third,
            WORD,
            1,
            [arg(1, Some(other_value), WORD)].into_iter(),
        );
        assert_eq!(graph.resolve(), vec![(first, BYTE)]);
    }
}
