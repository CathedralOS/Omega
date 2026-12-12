//! Trace a loaded integer to the version the read actually observed. Whole
//! aggregate transfers take their source at the transfer's own instruction.

use semantic_vocabulary::{MachineId, ScalarTerm, ScalarType, ValueId};
use terminal_psi::{TerminalMachine, TerminalModule};

use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPosition};
use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorSlotKind, ResidentValueCapture, TerminalScalarCaptures,
    projected_stored_sources_in, terminal_resident_value_transfers,
};
use crate::descriptors::row_source::DescriptorRowSource;
use crate::module_analyses::DescriptorRows;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Stored {
    Scalar(DescriptorPosition, ScalarTerm),
    Copy(DescriptorPosition, DescriptorLocation),
}

pub(super) struct StorageValues<'r> {
    graph: DescriptorRows<'r>,
    writes: Vec<(DescriptorPosition, Vec<(DescriptorLocation, Stored)>)>,
}

impl<'r> StorageValues<'r> {
    pub(super) fn new(
        rows: &'r DescriptorRowSource<'_, '_>,
        machine: &TerminalMachine,
    ) -> Option<Self> {
        let graph = rows
            .closure(DescriptorSlotKind::BorrowedStorage, [machine.id])
            .ok()?;
        let row = graph.machine(machine.id)?;
        let scalar_writes = TerminalScalarCaptures::new_indexed(rows.type_index(), machine)
            .ok()?
            .writes;
        let mut writes: Vec<(DescriptorPosition, Vec<(DescriptorLocation, Stored)>)> =
            Vec::with_capacity(scalar_writes.len());
        for (at, captured) in scalar_writes {
            if let Ok(values) = captured {
                let entries: Vec<(DescriptorLocation, Stored)> = values
                    .into_iter()
                    .map(|(place, term)| (place, Stored::Scalar(at, term)))
                    .collect();
                writes.push((at, entries));
            }
        }
        for (at, captured) in terminal_resident_value_transfers(machine, row).ok()? {
            if let ResidentValueCapture::Complete(values) = captured {
                let entries = values
                    .into_iter()
                    .map(|value| (value.destination, Stored::Copy(at, value.source)));
                match find_write_slot(&writes, at) {
                    Ok(index) => writes[index].1.extend(entries),
                    Err(index) if index == writes.len() => writes.push((at, entries.collect())),
                    Err(index) => writes.insert(index, (at, entries.collect())),
                }
            }
        }
        Some(Self { graph, writes })
    }

    pub(super) fn sources(
        &self,
        module: &TerminalModule,
        machine: MachineId,
        at: DescriptorPosition,
        value: ValueId,
        ty: ScalarType,
    ) -> Option<Vec<(DescriptorPosition, ScalarTerm)>> {
        let row = self.graph.machine(machine)?;
        let mut reads = row
            .scalar_payload_reads
            .get(&at)?
            .iter()
            .filter(|(_, term)| *term == ScalarTerm::value(value, ty));
        let (location, _) = reads.next()?;
        if reads.next().is_some() {
            return None;
        }
        let types = &module.types.structural_types;
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots(types, &self.graph);
        let mut pending = vec![(at, location.clone())];
        let mut visited: Vec<(DescriptorPosition, DescriptorLocation)> = Vec::new();
        let mut values = Vec::new();
        while let Some((at, location)) = pending.pop() {
            let Err(visit_index) = find_visited_slot(&visited, at, &location) else {
                // A loop-carried storage value needs an inductive proof.
                return None;
            };
            if visit_index == visited.len() {
                visited.push((at, location.clone()));
            } else {
                visited.insert(visit_index, (at, location.clone()));
            }
            if visited.len() > 64 {
                return None;
            }
            let sources = projected_stored_sources_in(
                types,
                &self.graph,
                &mut analysis,
                machine,
                at,
                &location,
                |at| {
                    find_write_slot(&self.writes, at)
                        .ok()
                        .map(|index| self.writes[index].1.clone())
                        .unwrap_or_default()
                },
                |source, suffix| match source {
                    Stored::Copy(at, mut from) => {
                        from.path.extend_from_slice(suffix);
                        Some(Stored::Copy(at, from))
                    }
                    Stored::Scalar(..) if suffix.is_empty() => Some(source),
                    _ => None,
                },
            )?;
            for source in sources {
                match source {
                    Stored::Scalar(at, term) => values.push((at, term)),
                    Stored::Copy(at, from) => pending.push((at, from)),
                }
            }
        }
        if values.len() > 1 {
            if !values.is_sorted() {
                values.sort_unstable();
            }
            values.dedup();
        }
        (!values.is_empty()).then_some(values)
    }
}

fn find_write_slot<V>(
    writes: &[(DescriptorPosition, V)],
    at: DescriptorPosition,
) -> Result<usize, usize> {
    let Some(&(last, _)) = writes.last() else {
        return Err(0);
    };
    let last_index = writes.len() - 1;
    match last.cmp(&at) {
        std::cmp::Ordering::Less => return Err(writes.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    match at.cmp(&writes[0].0) {
        std::cmp::Ordering::Less => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match writes[1..last_index].binary_search_by_key(&at, |&(position, _)| position) {
        Ok(offset) => Ok(1 + offset),
        Err(offset) => Err(1 + offset),
    }
}

fn find_visited_slot(
    visited: &[(DescriptorPosition, DescriptorLocation)],
    at: DescriptorPosition,
    location: &DescriptorLocation,
) -> Result<usize, usize> {
    let cmp = |(existing_at, existing_loc): &(DescriptorPosition, DescriptorLocation)| {
        existing_at
            .cmp(&at)
            .then_with(|| existing_loc.cmp(location))
    };
    let Some(last) = visited.last() else {
        return Err(0);
    };
    let last_index = visited.len() - 1;
    match cmp(last) {
        std::cmp::Ordering::Less => return Err(visited.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    match cmp(&visited[0]) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match visited[1..last_index].binary_search_by(cmp) {
        Ok(offset) => Ok(1 + offset),
        Err(offset) => Err(1 + offset),
    }
}
