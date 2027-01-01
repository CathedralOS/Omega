// Sorted machine-name and call-graph ancestor table used to attribute
// `TerminalModule` diagnostics back to named source machines.

use semantic_vocabulary::MachineId;
use source_text::SourceSpan;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TerminalMachineProvenance {
    machines: Vec<(MachineId, (Box<str>, Option<SourceSpan>))>, // Strictly ascending by `MachineId`; dense IDs often sit at `id - 1`.
    callers: Vec<(MachineId, MachineId)>, // Strictly ascending by callee `MachineId`, mapping callee -> first-seen caller in BFS from root.
}

// The prefix is distinct from every canonical sequence count: a continuation
// byte followed by zero cannot begin a minimally encoded unsigned length.
const PROVENANCE_FORMAT: u8 = 0x80;
const EXPLICIT_NAMES: u8 = 4;

fn id_width(maximum: u64) -> u8 {
    match maximum {
        0..=0xff => 0,
        0x100..=0xffff => 1,
        0x10000..=0xffff_ffff => 2,
        _ => 3,
    }
}

impl TerminalMachineProvenance {
    fn layout(&self) -> u8 {
        let mut maximum = 0;
        let mut dense = true;
        for (slot, (machine, _)) in self.machines.iter().enumerate() {
            dense &= machine.get() == slot as u64 + 1;
            maximum = maximum.max(machine.get());
        }
        for &(machine, caller) in &self.callers {
            maximum = maximum.max(machine.get()).max(caller.get());
        }
        PROVENANCE_FORMAT | id_width(maximum) | if dense { 0 } else { EXPLICIT_NAMES }
    }
}

impl record_storage::Record for TerminalMachineProvenance {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            let layout = self.layout();
            let width = 1usize << (layout & 3);
            output.extend(&[layout, 0])?;
            output.sequence(self.machines.len())?;
            for (machine, label) in &self.machines {
                if layout & EXPLICIT_NAMES != 0 {
                    output.extend(&machine.get().to_le_bytes()[..width])?;
                }
                label.write(output)?;
            }
            output.sequence(self.callers.len())?;
            for (machine, caller) in &self.callers {
                output.extend(&machine.get().to_le_bytes()[..width])?;
                output.extend(&caller.get().to_le_bytes()[..width])?;
            }
            Ok(())
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let layout = input.take_byte()?;
            if layout & !7 != PROVENANCE_FORMAT || input.take_byte()? != 0 {
                return Err(input.error("invalid machine provenance layout"));
            }
            let width = 1usize << (layout & 3);
            let read_id = |input: &mut record_storage::RecordReader<'_, Context>| {
                let mut bytes = [0; 8];
                bytes[..width].copy_from_slice(input.take(width)?);
                MachineId::new(u64::from_le_bytes(bytes))
                    .ok_or_else(|| input.error("zero machine provenance ID"))
            };
            let count = input.sequence::<(MachineId, (Box<str>, Option<SourceSpan>))>()?;
            let mut machines = Vec::with_capacity(count.min(1024));
            for slot in 0..count {
                let machine = if layout & EXPLICIT_NAMES == 0 {
                    MachineId::new(slot as u64 + 1)
                        .ok_or_else(|| input.error("machine provenance count overflow"))?
                } else {
                    read_id(input)?
                };
                machines.push((machine, <(Box<str>, Option<SourceSpan>)>::read(input)?));
            }
            if !machines.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                return Err(input.error("machine provenance rows are not strictly ascending"));
            }
            let count = input.sequence::<(MachineId, MachineId)>()?;
            let mut callers = Vec::with_capacity(count.min(1024));
            for _ in 0..count {
                callers.push((read_id(input)?, read_id(input)?));
            }
            if !callers.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                return Err(
                    input.error("machine provenance caller rows are not strictly ascending")
                );
            }
            if callers.iter().any(|&(callee, caller)| callee == caller) {
                return Err(input.error("machine provenance caller row is self-referential"));
            }
            let provenance = Self { machines, callers };
            if provenance.layout() != layout {
                return Err(input.error("noncanonical machine provenance layout"));
            }
            Ok(provenance)
        })
    }
}

impl TerminalMachineProvenance {
    pub(super) fn references_known_machines(&self, module: &terminal_psi::TerminalModule) -> bool {
        // Both catalogs are ordered in a closed module. An inlined machine
        // can survive only in the retained behavior used by for_root.
        let known = |machine| {
            module
                .machines
                .binary_search_by_key(&machine, |row| row.id)
                .is_ok()
                || module
                    .execution
                    .unoptimized_behavior
                    .binary_search_by_key(&machine, |body| body.machine)
                    .is_ok()
        };
        self.machines.iter().all(|&(machine, _)| known(machine))
            && self
                .callers
                .iter()
                .all(|&(callee, caller)| known(callee) && known(caller))
    }

    pub(super) fn references_known_machine_ids(
        &self,
        machine_ids: &[MachineId],
        unoptimized_machine_ids: &[MachineId],
    ) -> bool {
        let known = |machine| {
            machine_ids.binary_search(&machine).is_ok()
                || unoptimized_machine_ids.binary_search(&machine).is_ok()
        };
        self.machines.iter().all(|&(machine, _)| known(machine))
            && self
                .callers
                .iter()
                .all(|&(callee, caller)| known(callee) && known(caller))
    }

    fn machine_entry(&self, machine: MachineId) -> Option<&(Box<str>, Option<SourceSpan>)> {
        let first = self.machines.first()?;
        if machine <= first.0 {
            return (machine == first.0).then_some(&first.1);
        }
        let last_index = self.machines.len() - 1;
        let last = &self.machines[last_index];
        if machine >= last.0 {
            return (machine == last.0).then_some(&last.1);
        }
        // Direct-index probe for dense 1-based machine IDs before falling back to binary search.
        if let Some(slot) = machine
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some((id, entry)) = self.machines.get(slot)
            && *id == machine
        {
            return Some(entry);
        }
        if last_index <= 1 {
            return None;
        }
        self.machines[1..last_index]
            .binary_search_by_key(&machine, |&(id, _)| id)
            .ok()
            .map(|offset| &self.machines[1 + offset].1)
    }

    fn caller_entry(&self, machine: MachineId) -> Option<MachineId> {
        let first = self.callers.first()?;
        if machine <= first.0 {
            return (machine == first.0).then_some(first.1);
        }
        let last_index = self.callers.len() - 1;
        let last = &self.callers[last_index];
        if machine >= last.0 {
            return (machine == last.0).then_some(last.1);
        }
        if let Some(slot) = machine
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(&(id, caller)) = self.callers.get(slot)
            && id == machine
        {
            return Some(caller);
        }
        if last_index <= 1 {
            return None;
        }
        self.callers[1..last_index]
            .binary_search_by_key(&machine, |&(id, _)| id)
            .ok()
            .map(|offset| self.callers[1 + offset].1)
    }

    pub fn for_root(
        &self,
        module: &terminal_psi::TerminalModule,
        entry: MachineId,
        name: Option<(&str, Option<SourceSpan>)>,
    ) -> Self {
        let mut provenance = Self {
            machines: self.machines.clone(),
            callers: Vec::new(),
        };
        if let Some((name, span)) = name {
            let name: Box<str> = Box::from(name);
            if let Some(slot) = entry
                .get()
                .checked_sub(1)
                .and_then(|slot| usize::try_from(slot).ok())
                && let Some((id, slot_entry)) = provenance.machines.get_mut(slot)
                && *id == entry
            {
                *slot_entry = (name, span);
            } else if let Some(&(last, _)) = provenance.machines.last() {
                if entry >= last {
                    if entry == last {
                        let last_index = provenance.machines.len() - 1;
                        provenance.machines[last_index].1 = (name, span);
                    } else {
                        provenance.machines.push((entry, (name, span)));
                    }
                } else {
                    let first = provenance.machines[0].0;
                    let last_index = provenance.machines.len() - 1;
                    if entry <= first {
                        if entry == first {
                            provenance.machines[0].1 = (name, span);
                        } else {
                            provenance.machines.push((entry, (name, span)));
                            provenance.machines.rotate_right(1);
                        }
                    } else if last_index <= 1 {
                        provenance.machines.push((entry, (name, span)));
                        provenance.machines[1..].rotate_right(1);
                    } else {
                        match provenance.machines[1..last_index]
                            .binary_search_by_key(&entry, |&(id, _)| id)
                        {
                            Ok(offset) => {
                                provenance.machines[1 + offset].1 = (name, span);
                            }
                            Err(offset) => {
                                provenance.machines.push((entry, (name, span)));
                                provenance.machines[1 + offset..].rotate_right(1);
                            }
                        }
                    }
                }
            } else {
                provenance.machines.push((entry, (name, span)));
            }
        }
        let behaviors = &module.execution.unoptimized_behavior;
        let behaviors_sorted = behaviors
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine);
        let behavior_index: Vec<(MachineId, usize)> = if behaviors_sorted {
            Vec::new()
        } else {
            let mut index: Vec<_> = behaviors
                .iter()
                .enumerate()
                .map(|(position, body)| (body.machine, position))
                .collect();
            index.sort_unstable_by_key(|&(id, _)| id);
            index
        };
        let lookup_body =
            |machine: MachineId| -> Option<&terminal_psi::UnoptimizedMachineBehavior> {
                if behaviors_sorted {
                    let first = behaviors.first()?;
                    if machine <= first.machine {
                        return (machine == first.machine).then_some(first);
                    }
                    let last_index = behaviors.len() - 1;
                    let last = &behaviors[last_index];
                    if machine >= last.machine {
                        return (machine == last.machine).then_some(last);
                    }
                    if let Some(slot) = machine
                        .get()
                        .checked_sub(1)
                        .and_then(|slot| usize::try_from(slot).ok())
                        && let Some(body) = behaviors.get(slot)
                        && body.machine == machine
                    {
                        return Some(body);
                    }
                    if last_index <= 1 {
                        return None;
                    }
                    behaviors[1..last_index]
                        .binary_search_by_key(&machine, |body| body.machine)
                        .ok()
                        .map(|offset| &behaviors[1 + offset])
                } else {
                    let first = behavior_index.first()?;
                    if machine <= first.0 {
                        return (machine == first.0).then_some(&behaviors[first.1]);
                    }
                    let last_index = behavior_index.len() - 1;
                    let last = &behavior_index[last_index];
                    if machine >= last.0 {
                        return (machine == last.0).then_some(&behaviors[last.1]);
                    }
                    if last_index <= 1 {
                        return None;
                    }
                    behavior_index[1..last_index]
                        .binary_search_by_key(&machine, |&(id, _)| id)
                        .ok()
                        .map(|offset| &behaviors[behavior_index[1 + offset].1])
                }
            };
        let candidates = &module.interfaces.provider_candidates;
        let candidates_sorted = candidates
            .windows(2)
            .all(|pair| pair[0].boundary <= pair[1].boundary);
        let mut sorted_candidates_index: Option<
            Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>,
        > = None;
        let mut pending = vec![entry];
        let mut pending_head = 0usize;
        let mut visited = arena::DirectProbeTable::<u64, ()>::with_capacity(behaviors.len());
        visited.insert(entry.get(), ());
        while pending_head < pending.len() {
            let current = pending[pending_head];
            pending_head += 1;
            let Some(body) = lookup_body(current) else {
                continue;
            };
            for operation in &body.operations {
                let mut visit = |callee: MachineId| {
                    if visited.insert(callee.get(), ()).is_none() {
                        provenance.callers.push((callee, current));
                        pending.push(callee);
                    }
                };
                match operation {
                    terminal_psi::UnoptimizedBehaviorOperation::Invocation { callee, .. }
                    | terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup {
                        callee, ..
                    } => visit(*callee),
                    terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation {
                        boundary,
                        ..
                    } => {
                        if candidates_sorted {
                            if let (Some(first), Some(last)) =
                                (candidates.first(), candidates.last())
                                && *boundary >= first.boundary
                                && *boundary <= last.boundary
                            {
                                let start = if *boundary == first.boundary {
                                    0
                                } else if candidates.len() == 2 {
                                    1
                                } else {
                                    1 + candidates[1..]
                                        .partition_point(|candidate| candidate.boundary < *boundary)
                                };
                                for candidate in &candidates[start..] {
                                    if candidate.boundary != *boundary {
                                        break;
                                    }
                                    visit(candidate.candidate);
                                }
                            }
                        } else if candidates.len() <= 16 {
                            for candidate in candidates {
                                if candidate.boundary == *boundary {
                                    visit(candidate.candidate);
                                }
                            }
                        } else {
                            let indexed = sorted_candidates_index.get_or_insert_with(|| {
                                let mut pairs: Vec<_> = candidates
                                    .iter()
                                    .map(|candidate| (candidate.boundary, candidate.candidate))
                                    .collect();
                                pairs.sort_unstable_by_key(|&(boundary_id, _)| boundary_id);
                                pairs
                            });
                            if let (Some(&(first_boundary, _)), Some(&(last_boundary, _))) =
                                (indexed.first(), indexed.last())
                                && *boundary >= first_boundary
                                && *boundary <= last_boundary
                            {
                                let start = if *boundary == first_boundary {
                                    0
                                } else if indexed.len() == 2 {
                                    1
                                } else {
                                    1 + indexed[1..].partition_point(|&(boundary_id, _)| {
                                        boundary_id < *boundary
                                    })
                                };
                                for &(boundary_id, candidate_machine) in &indexed[start..] {
                                    if boundary_id != *boundary {
                                        break;
                                    }
                                    visit(candidate_machine);
                                }
                            }
                        }
                    }
                    terminal_psi::UnoptimizedBehaviorOperation::InstructionService { .. }
                    | terminal_psi::UnoptimizedBehaviorOperation::Crash { .. } => {}
                }
            }
        }
        if provenance.callers.len() > 1 && !provenance.callers.is_sorted_by_key(|&(id, _)| id) {
            provenance.callers.sort_unstable_by_key(|&(id, _)| id);
        }
        provenance
    }

    pub fn name(
        &mut self,
        machine: MachineId,
        name: impl Into<Box<str>>,
        span: Option<SourceSpan>,
    ) {
        let name = name.into();
        if let Some(&(last, _)) = self.machines.last() {
            if last < machine {
                self.machines.push((machine, (name, span)));
                return;
            }
            if last == machine {
                return;
            }
        } else {
            self.machines.push((machine, (name, span)));
            return;
        }
        let first = self.machines[0].0;
        if machine <= first {
            if machine < first {
                self.machines.push((machine, (name, span)));
                self.machines.rotate_right(1);
            }
            return;
        }
        let last_index = self.machines.len() - 1;
        if last_index <= 1 {
            self.machines.push((machine, (name, span)));
            self.machines[1..].rotate_right(1);
            return;
        }
        if let Err(offset) =
            self.machines[1..last_index].binary_search_by_key(&machine, |&(id, _)| id)
        {
            self.machines.push((machine, (name, span)));
            self.machines[1 + offset..].rotate_right(1);
        }
    }

    fn named_ancestor(
        &self,
        machine: MachineId,
    ) -> Option<(MachineId, &(Box<str>, Option<SourceSpan>))> {
        let mut current = machine;
        // Bounding hops by `callers.len()` guards against cycles in malformed persisted tables.
        for _ in 0..=self.callers.len() {
            if let Some(named) = self.machine_entry(current) {
                return Some((current, named));
            }
            current = self.caller_entry(current)?;
        }
        None
    }

    pub fn exact_name(&self, machine: MachineId) -> Option<&str> {
        self.machine_entry(machine).map(|(name, _)| name.as_ref())
    }

    pub fn label(&self, machine: MachineId) -> String {
        match self.named_ancestor(machine) {
            Some((named, (name, _))) if named == machine => {
                format!("machine `{name}` (Terminal machine {machine})")
            }
            Some((named, (name, _))) => format!(
                "Terminal machine {machine}, reached through machine `{name}` (Terminal machine {named})"
            ),
            None => format!("Terminal machine {machine}"),
        }
    }

    pub fn source_span(&self, machine: MachineId) -> Option<SourceSpan> {
        let (_, (_, span)) = self.named_ancestor(machine)?;
        *span
    }
}

#[cfg(test)]
mod tests {
    use super::TerminalMachineProvenance;
    use semantic_vocabulary::{BlockId, BoundaryMachineId, InvocationSite, MachineId, OperationId};
    use terminal_psi::{
        NominalDeclarationIdentity, ProviderCandidateConformance, ProviderRefinement,
        ProviderSignature, TerminalIdentityIndex, TerminalModule, UnoptimizedBehaviorOperation,
        UnoptimizedMachineBehavior,
    };

    #[test]
    fn root_attribution_uses_retained_edges_without_source_or_live_bodies() {
        let entry = MachineId::new(1).unwrap();
        let helper = MachineId::new(2).unwrap();
        let cleanup = MachineId::new(3).unwrap();
        let other = MachineId::new(4).unwrap();
        let block = BlockId::new(1).unwrap();
        let site = InvocationSite::Operation(OperationId::new(1).unwrap());
        let mut module = TerminalModule::declarations();
        module.execution.unoptimized_behavior = vec![
            UnoptimizedMachineBehavior {
                machine: entry,
                operations: vec![UnoptimizedBehaviorOperation::Invocation {
                    block,
                    site,
                    callee: helper,
                }],
            },
            UnoptimizedMachineBehavior {
                machine: helper,
                operations: vec![
                    UnoptimizedBehaviorOperation::Invocation {
                        block,
                        site,
                        callee: entry,
                    },
                    UnoptimizedBehaviorOperation::NominalCleanup {
                        block,
                        callee: cleanup,
                    },
                ],
            },
            UnoptimizedMachineBehavior {
                machine: other,
                operations: Vec::new(),
            },
        ];
        let mut names = TerminalMachineProvenance::default();
        names.name(entry, "generic declaration label", None);
        let rooted = names.for_root(&module, entry, Some(("selected application", None)));
        assert!(rooted.label(cleanup).contains("selected application"));
        assert!(!rooted.label(other).contains("selected application"));
        let another = names.for_root(&module, other, Some(("other application", None)));
        assert!(!another.label(cleanup).contains("selected application"));
        assert!(!another.label(cleanup).contains("other application"));
        assert!(
            names.label(entry).contains("generic declaration label"),
            "rooting mutated shared names"
        );
    }

    #[test]
    fn boundary_invocation_reaches_provider_candidates_across_sorted_and_unsorted_tables() {
        let entry = MachineId::new(1).unwrap();
        let target_boundary = BoundaryMachineId::new(10).unwrap();
        let selected_candidate = MachineId::new(200).unwrap();
        let unrelated_candidate = MachineId::new(201).unwrap();
        let block = BlockId::new(1).unwrap();
        let site = InvocationSite::Operation(OperationId::new(1).unwrap());
        let mut module = TerminalModule::declarations();
        module.execution.unoptimized_behavior = vec![UnoptimizedMachineBehavior {
            machine: entry,
            operations: vec![UnoptimizedBehaviorOperation::BoundaryInvocation {
                block,
                site,
                boundary: target_boundary,
            }],
        }];
        let make_candidate = |boundary: u64, candidate: u64| ProviderCandidateConformance {
            boundary: BoundaryMachineId::new(boundary).unwrap(),
            requirement_identity: TerminalIdentityIndex(1),
            source_requirement_identity: TerminalIdentityIndex(1),
            declaration_application: TerminalIdentityIndex(1),
            receiving_application: TerminalIdentityIndex(1),
            receiving_region_arguments: Vec::new(),
            provider_identity: TerminalIdentityIndex(1),
            provider_declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            candidate_identity: TerminalIdentityIndex(1),
            source_candidate_identity: TerminalIdentityIndex(1),
            source_candidate_package_identity: None,
            candidate: MachineId::new(candidate).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        };
        let mut candidates: Vec<_> = (20u64..40)
            .map(|boundary_raw| make_candidate(boundary_raw, 300 + boundary_raw))
            .collect();
        candidates.push(make_candidate(
            target_boundary.get(),
            selected_candidate.get(),
        ));
        candidates.push(make_candidate(99, unrelated_candidate.get()));
        module.interfaces.provider_candidates = candidates.clone();
        let unsorted_rooted = TerminalMachineProvenance::default().for_root(
            &module,
            entry,
            Some(("boundary entry", None)),
        );
        assert!(
            unsorted_rooted
                .label(selected_candidate)
                .contains("boundary entry")
        );
        assert!(
            !unsorted_rooted
                .label(unrelated_candidate)
                .contains("boundary entry")
        );

        candidates.sort_by_key(|candidate| candidate.boundary);
        module.interfaces.provider_candidates = candidates;
        let sorted_rooted = TerminalMachineProvenance::default().for_root(
            &module,
            entry,
            Some(("boundary entry", None)),
        );
        assert!(
            sorted_rooted
                .label(selected_candidate)
                .contains("boundary entry")
        );
        assert!(
            !sorted_rooted
                .label(unrelated_candidate)
                .contains("boundary entry")
        );
    }

    #[test]
    fn publication_checks_names_and_both_ends_of_retained_caller_edges() {
        let entry = MachineId::new(1).unwrap();
        let helper = MachineId::new(17).unwrap();
        let unknown = MachineId::new(0xffff_ffff_0000_0001).unwrap();
        let mut module = TerminalModule::declarations();
        module.execution.unoptimized_behavior = vec![
            UnoptimizedMachineBehavior {
                machine: entry,
                operations: vec![UnoptimizedBehaviorOperation::Invocation {
                    block: BlockId::new(1).unwrap(),
                    site: InvocationSite::Operation(OperationId::new(1).unwrap()),
                    callee: helper,
                }],
            },
            UnoptimizedMachineBehavior {
                machine: helper,
                operations: Vec::new(),
            },
        ];
        let valid =
            TerminalMachineProvenance::default().for_root(&module, entry, Some(("entry", None)));
        let accepts = |provenance| {
            crate::PublishedEntryMetadata::new(provenance, false, vec![], Ok(vec![]), vec![])
                .validate_declarations(&module)
        };
        assert!(accepts(valid.clone()));
        for edge in [(helper, unknown), (unknown, entry)] {
            let mut invalid = valid.clone();
            invalid.callers[0] = edge;
            assert!(!accepts(invalid));
        }
        let mut invalid = valid;
        invalid.name(unknown, "missing", None);
        assert!(!accepts(invalid));
    }

    #[test]
    fn provenance_round_trips_sparse_ids_and_callers_without_labels() {
        let label = MachineId::new(2).unwrap();
        for (maximum, layout) in [
            (255, 132),
            (256, 133),
            (65535, 133),
            (65536, 134),
            (u32::MAX as u64 + 1, 135),
            (u64::MAX, 135),
        ] {
            let mut value = TerminalMachineProvenance::default();
            value.name(label, "helper", None);
            value
                .callers
                .push((label, MachineId::new(maximum).unwrap()));
            let bytes = record_storage::encode(&value, Default::default()).unwrap();
            assert_eq!(bytes[0], layout);
            assert_eq!(
                record_storage::decode::<TerminalMachineProvenance>(&bytes, Default::default())
                    .unwrap(),
                value
            );
        }
        for bad in [
            &[128, 0, 0, 1, 0, 1][..],   // zero callee
            &[129, 0, 0, 1, 1, 0, 2, 0], // unnecessary width
            &[132, 0, 1, 1, 0, 0, 0],    // explicit dense name
            &[0, 0],                     // obsolete empty tables
            &[136, 0, 0, 0],             // unknown layout
            &[128, 0, 0, 1, 1],          // missing caller
        ] {
            assert!(
                record_storage::decode::<TerminalMachineProvenance>(bad, Default::default())
                    .is_err()
            );
        }
    }

    #[test]
    fn provenance_wire_omits_dense_ids_and_rejects_malformed_tables() {
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_3 = MachineId::new(3).unwrap();

        let mut valid = TerminalMachineProvenance::default();
        valid.name(machine_2, "helper", None);
        valid.name(machine_1, "entry", None);
        let valid_bytes = record_storage::encode(&valid, Default::default()).unwrap();
        assert_eq!(&valid_bytes, b"\x80\x00\x02\x05entry\x00\x06helper\x00\x00");
        let decoded: TerminalMachineProvenance =
            record_storage::decode(&valid_bytes, Default::default()).unwrap();
        assert_eq!(decoded, valid);
        assert_eq!(decoded.exact_name(machine_1), Some("entry"));
        assert_eq!(decoded.exact_name(machine_2), Some("helper"));

        let forged_cases: &[(&str, TerminalMachineProvenance)] = &[
            (
                "unsorted machine names",
                TerminalMachineProvenance {
                    machines: vec![
                        (machine_2, ("helper".into(), None)),
                        (machine_1, ("entry".into(), None)),
                    ],
                    callers: Vec::new(),
                },
            ),
            (
                "duplicate machine ID",
                TerminalMachineProvenance {
                    machines: vec![
                        (machine_1, ("entry".into(), None)),
                        (machine_1, ("duplicate".into(), None)),
                    ],
                    callers: Vec::new(),
                },
            ),
            (
                "unsorted callers",
                TerminalMachineProvenance {
                    machines: vec![(machine_1, ("entry".into(), None))],
                    callers: vec![(machine_3, machine_2), (machine_2, machine_1)],
                },
            ),
            (
                "duplicate caller callee ID",
                TerminalMachineProvenance {
                    machines: vec![(machine_1, ("entry".into(), None))],
                    callers: vec![(machine_2, machine_1), (machine_2, machine_3)],
                },
            ),
            (
                "self-referential caller edge",
                TerminalMachineProvenance {
                    machines: vec![(machine_1, ("entry".into(), None))],
                    callers: vec![(machine_2, machine_2)],
                },
            ),
        ];
        for (label, raw) in forged_cases {
            let bytes = record_storage::encode(raw, Default::default()).unwrap();
            assert!(
                record_storage::decode::<TerminalMachineProvenance>(&bytes, Default::default())
                    .is_err(),
                "malformed provenance must be rejected on decode: {label}"
            );
        }
    }
}
