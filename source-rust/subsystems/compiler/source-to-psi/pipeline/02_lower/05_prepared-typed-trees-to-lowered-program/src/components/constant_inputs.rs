// Discovers scalar const inputs that keep their invocation value across every
// call edge in a strongly connected component so loop lowering can reuse the
// entry SSA value instead of threading them through loop-head block parameters.
use super::{CallGraph, Components, index};
use crate::body::{ExpressionKind, Signature};
use crate::read::ConstBinding;
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct};

/// Per-machine formal slot indices that remain invariant across a cyclic component,
/// stored in matching order across all members of the component (slot numbers are
/// local to each member's signature).
#[derive(Default)]
pub(crate) struct ForwardedConsts(IdTable<MachineId, Vec<usize>>);

impl ForwardedConsts {
    pub(crate) fn slots(&self, member: MachineId) -> &[usize] {
        self.0.get(member).map_or(&[], Vec::as_slice)
    }

    pub(super) fn discover<'a>(
        calls: &CallGraph<'_>,
        components: &Components,
        signatures: &IdTable<MachineId, Signature>,
        scopes: impl Iterator<Item = (MachineId, &'a [ConstBinding])>,
    ) -> Checked<Self> {
        if !components.callee_first().any(|(_, cyclic)| cyclic) {
            return Ok(Self::default());
        }
        let mut static_slots = StaticSlotTable::new(signatures.len());
        for (machine, inputs) in scopes {
            if inputs.is_empty() || components.members(machine)?.is_empty() {
                continue;
            }
            let signature =
                terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
            static_slots.set_from_iter(
                index(machine),
                signature
                    .formal_values()
                    .into_iter()
                    .enumerate()
                    .filter_map(|(position, value)| {
                        inputs
                            .iter()
                            .any(|input| Some(input.value) == value)
                            .then_some(position)
                    }),
            );
        }
        if static_slots.is_empty() {
            return Ok(Self::default());
        }
        const UNSELECTED_SLOT: u32 = u32::MAX;
        let mut result: Option<Self> = None;
        let mut selected = vec![UNSELECTED_SLOT; signatures.len()];
        let mut pending: Vec<(u32, u32)> = Vec::new();
        for (members, cyclic) in components.callee_first() {
            if !cyclic {
                continue;
            }
            let first = members[0];
            let first_index = index(first);
            'candidate: for &input in static_slots.slots(first_index) {
                let input_u32 = u32::try_from(input).expect("formal slot fits in u32");
                for &member in members {
                    selected[index(member)] = UNSELECTED_SLOT;
                }
                selected[first_index] = input_u32;
                pending.clear();
                pending.push((first_index as u32, input_u32));
                // The component is strongly connected. Starting at one formal
                // and following every incoming transfer visits every member.
                while let Some((callee_index_u32, position_u32)) = pending.pop() {
                    let callee_index = callee_index_u32 as usize;
                    let position = position_u32 as usize;
                    let callee =
                        MachineId::new(callee_index as u64 + 1).expect("existing machine index");
                    for &(caller_index, occurrence) in components.call_sites(callee_index) {
                        if !components.same_component(caller_index, callee_index) {
                            continue;
                        }
                        let caller = MachineId::new(caller_index as u64 + 1)
                            .expect("existing machine index");
                        let argument = calls.sites[occurrence].arguments.get(position);
                        let Some(ExpressionKind::Slot(source)) = argument.map(|arg| &arg.kind)
                        else {
                            continue 'candidate;
                        };
                        let declared = signatures
                            .get(callee)
                            .and_then(|row| row.parameters.get(position));
                        let supplied = signatures
                            .get(caller)
                            .and_then(|row| row.parameters.get(*source));
                        if declared.is_none()
                            || declared != supplied
                            || supplied.copied() != argument.and_then(|actual| actual.result)
                        {
                            continue 'candidate;
                        }
                        if !static_slots.contains(caller_index, *source) {
                            continue 'candidate;
                        }
                        let source_u32 = u32::try_from(*source).expect("formal slot fits in u32");
                        let prev = selected[caller_index];
                        if prev == UNSELECTED_SLOT {
                            selected[caller_index] = source_u32;
                            pending.push((caller_index as u32, source_u32));
                        } else if prev != source_u32 {
                            continue 'candidate;
                        }
                    }
                }
                let table = result.get_or_insert_with(|| Self(signatures.map(|_, _| Vec::new())));
                for &member in members {
                    let slot = selected[index(member)];
                    assert_ne!(
                        slot, UNSELECTED_SLOT,
                        "all members reached by reverse calls"
                    );
                    table
                        .0
                        .get_mut(member)
                        .expect("component member has a signature")
                        .push(slot as usize);
                }
            }
        }
        Ok(result.unwrap_or_default())
    }
}

// Flat CSR storage for per-machine sorted static formal slot indices, avoiding
// one heap allocation per machine when most machines have no cyclic const inputs.
struct StaticSlotTable {
    ranges: Vec<(u32, u32)>, // [start, end) slice into `pool` per machine index.
    pool: Vec<usize>,        // Sorted formal slot indices for `binary_search` in `contains`.
    has_any: bool,           // Lets `discover` skip the SCC walk when no machine has static slots.
}

impl StaticSlotTable {
    fn new(machine_count: usize) -> Self {
        Self {
            ranges: vec![(0, 0); machine_count],
            pool: Vec::new(),
            has_any: false,
        }
    }

    fn set_from_iter(&mut self, machine_index: usize, iter: impl Iterator<Item = usize>) {
        let start = u32::try_from(self.pool.len()).expect("static slot pool fits in u32");
        self.pool.extend(iter);
        let end = u32::try_from(self.pool.len()).expect("static slot pool fits in u32");
        if end > start {
            self.has_any = true;
            self.ranges[machine_index] = (start, end);
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        !self.has_any
    }

    #[inline]
    fn slots(&self, machine_index: usize) -> &[usize] {
        let (start, end) = self.ranges[machine_index];
        &self.pool[start as usize..end as usize]
    }

    #[inline]
    fn contains(&self, machine_index: usize, slot: usize) -> bool {
        self.slots(machine_index).binary_search(&slot).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::StaticSlotTable;

    #[test]
    fn static_slot_table_stores_flat_sorted_spans_past_64_slots() {
        let mut table = StaticSlotTable::new(4);
        assert!(table.is_empty());
        table.set_from_iter(1, [2usize, 70, 80].into_iter());
        table.set_from_iter(3, [0usize, 75].into_iter());
        assert!(!table.is_empty());
        assert!(table.slots(0).is_empty());
        assert_eq!(table.slots(1), &[2, 70, 80]);
        assert!(table.contains(1, 70));
        assert!(table.contains(1, 80));
        assert!(!table.contains(1, 71));
        assert!(table.slots(2).is_empty());
        assert_eq!(table.slots(3), &[0, 75]);
        assert!(table.contains(3, 75));
        assert!(!table.contains(3, 70));
    }
}
