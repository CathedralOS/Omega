//! Compose admitted arrival domains over the measured handler and bridge resources.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArrivalCompositionError {
    Mismatch(&'static str),
    Overflow,
}
impl std::fmt::Display for ArrivalCompositionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) => formatter.write_str(reason),
            Self::Overflow => {
                formatter.write_str("shared object coordinate exceeds supported size")
            }
        }
    }
}
impl std::error::Error for ArrivalCompositionError {}
use ArrivalCompositionError as Error;
use calling_conventions::EntryStack;
use installation_conditions::InstalledPhysicalStackRoot;
use installation_conditions::{InstalledArrivalStackDemand, InstalledInterruptStackRequirement};
use provider_cohorts::{AdmittedInstalledInterruptEntry, AdmittedInstalledInterruptScope};

struct Entry {
    placement: usize,
    vector: u16,
    domain: Option<u16>,
    bytes: u64,
    alignment: u32,
}

pub fn compose(
    scope: &AdmittedInstalledInterruptScope,
    entries: &[&AdmittedInstalledInterruptEntry],
    requirements: &mut [InstalledInterruptStackRequirement],
    physical_entry: Option<InstalledPhysicalStackRoot>,
) -> Result<(), Error> {
    if scope.fatal_entries().is_empty() {
        if requirements.iter().any(|row| row.arrival.is_some()) {
            return Err(Error::Mismatch(
                "single timer demand has an unrelated arrival composition",
            ));
        }
        return Ok(());
    }
    let delivery = scope
        .interrupt_delivery_assumption()
        .ok_or(Error::Mismatch(
            "fatal arrival composition lacks its explicit delivery condition",
        ))?;
    if entries.len() != scope.fatal_entries().len() + scope.acknowledgement_entries().len()
        || requirements.len() != entries.len()
    {
        return Err(Error::Mismatch(
            "fatal arrival composition lost part of its entry roster",
        ));
    }
    let _anchor = scope.context_anchor().ok_or(Error::Mismatch(
        "arrival composition has no exact timer anchor",
    ))?;
    let mut inputs = Vec::with_capacity(entries.len());
    for entry in entries {
        let mut matching = requirements
            .iter()
            .filter(|row| row.placement_index == entry.placement_index);
        let Some(row) = matching.next() else {
            return Err(Error::Mismatch("arrival entry has no measured body"));
        };
        if matching.next().is_some()
            || row.installation_machine != scope.machine()
            || row.operation != scope.operation()
            || entry.machine != scope.machine()
            || entry.operation != scope.operation()
            || row.psi != entry.entry().psi()
            || row.target != entry.entry().target()
            || row.entry != entry.entry().machine()
            || row.fault_exclusion.is_none()
            || delivery.psi != row.psi
            || delivery.installation != row.operation
        {
            return Err(Error::Mismatch(
                "arrival entry changed its body, installation or fault premises",
            ));
        }
        let gate = if let Some(ack) = scope.acknowledgement_entries().iter().find(|ack| {
            ack.application() == entry.placement.application_index && ack.machine() == row.entry
        }) {
            ack.gate_byte_offset()
        } else {
            let mut matching = scope.fatal_entries().iter().filter(|fatal| {
                fatal.application() == entry.placement.application_index
                    && fatal.machine() == row.entry
            });
            let Some(fatal) = matching.next() else {
                return Err(Error::Mismatch(
                    "arrival entry has no admitted fatal identity",
                ));
            };
            if matching.next().is_some() {
                return Err(Error::Mismatch("fatal arrival identity is duplicated"));
            }
            fatal.gate_byte_offset()
        };
        if gate % 16 != 0 || gate / 16 > 255 {
            return Err(Error::Mismatch(
                "arrival vector is outside its exact x86 gate",
            ));
        }
        let domain = match entry.entry().inbound().state.stack {
            EntryStack::Interrupted => None,
            EntryStack::Dedicated { class } => Some(class),
            EntryStack::ProviderSelected => {
                return Err(Error::Mismatch("arrival stack domain is unresolved"));
            }
        };
        inputs.push(Entry {
            placement: row.placement_index,
            vector: (gate / 16) as u16,
            domain,
            bytes: row.own_bytes().ok_or(Error::Overflow)?,
            alignment: row.alignment,
        });
    }
    if inputs.len() > 1 {
        if !inputs.is_sorted_by_key(|entry| entry.placement) {
            inputs.sort_unstable_by_key(|entry| entry.placement);
        }
        if inputs
            .windows(2)
            .any(|pair| pair[0].placement == pair[1].placement)
        {
            return Err(Error::Mismatch("arrival placement is duplicated"));
        }
    }
    let mut seen_vectors = [false; 256];
    let mut arch_mask: u32 = 0;
    let mut nmi_index = None;
    let mut mc_index = None;
    for (index, entry) in inputs.iter().enumerate() {
        let slot = &mut seen_vectors[usize::from(entry.vector)];
        if *slot {
            return Err(Error::Mismatch("arrival vector is duplicated"));
        }
        *slot = true;
        if entry.vector < 32 {
            arch_mask |= 1u32 << entry.vector;
        }
        if entry.vector == 2 {
            nmi_index = Some(index);
        } else if entry.vector == 18 {
            mc_index = Some(index);
        }
    }
    if arch_mask != u32::MAX {
        return Err(Error::Mismatch(
            "fatal installation does not cover every architectural exception destination",
        ));
    }
    let physical_entry = physical_entry
        .filter(|root| root.semantic_entry == delivery.entry)
        .ok_or(Error::Mismatch(
            "fatal arrival has no matching physical entry stack provision",
        ))?;
    let mut peaks = vec![0; inputs.len()];
    let mut simultaneous = vec![Vec::new(); inputs.len()];
    let mut root_peak = 0;
    let mut history = Vec::with_capacity(3);
    for first in 0..inputs.len() {
        history.clear();
        history.push(first);
        histories(
            &inputs,
            [nmi_index, mc_index],
            &mut history,
            &mut peaks,
            &mut simultaneous,
            &mut root_peak,
        )?;
    }
    for row in requirements {
        let index = inputs
            .binary_search_by_key(&row.placement_index, |entry| entry.placement)
            .map_err(|_| Error::Mismatch("arrival requirement is outside its complete roster"))?;
        if simultaneous[index].len() > 1 {
            if !simultaneous[index].is_sorted() {
                simultaneous[index].sort_unstable();
            }
            simultaneous[index].dedup();
        }
        row.arrival = Some(InstalledArrivalStackDemand {
            physical_entry,
            root_reserve_bytes: root_peak,
            domain_bytes: peaks[index],
            simultaneous_placements: std::mem::take(&mut simultaneous[index]),
        });
    }
    Ok(())
}

fn histories(
    entries: &[Entry],
    nested_targets: [Option<usize>; 2],
    history: &mut Vec<usize>,
    peaks: &mut [u64],
    simultaneous: &mut [Vec<usize>],
    root_peak: &mut u64,
) -> Result<(), Error> {
    let mut active = None;
    let mut occupancy = [(None, 0u64); 4];
    let mut occupancy_len = 1usize;
    for &index in history.iter() {
        let entry = &entries[index];
        if let Some(domain) = entry.domain {
            active = Some(domain);
        }
        let position = occupancy[..occupancy_len]
            .iter()
            .position(|(domain, _)| *domain == active)
            .unwrap_or_else(|| {
                let pos = occupancy_len;
                occupancy[pos] = (active, 0);
                occupancy_len += 1;
                pos
            });
        let alignment = u64::from(entry.alignment);
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(Error::Mismatch("arrival alignment is invalid"));
        }
        let bytes = occupancy[position]
            .1
            .checked_add(alignment - 1)
            .map(|bytes| bytes & !(alignment - 1))
            .and_then(|bytes| bytes.checked_add(entry.bytes))
            .ok_or(Error::Overflow)?;
        occupancy[position].1 = bytes;
    }
    for &(domain, bytes) in &occupancy[..occupancy_len] {
        if domain.is_none() {
            *root_peak = (*root_peak).max(bytes);
        }
        for (index, entry) in entries.iter().enumerate() {
            if entry.domain == domain {
                peaks[index] = peaks[index].max(bytes);
            }
        }
    }
    for (position, &left) in history.iter().enumerate() {
        if entries[left].domain.is_none() {
            continue;
        }
        for &right in &history[position + 1..] {
            if entries[right].domain.is_none() {
                continue;
            }
            if entries[left].domain == entries[right].domain {
                return Err(Error::Mismatch(
                    "simultaneous arrivals reload one dedicated stack top",
                ));
            }
            simultaneous[left].push(entries[right].placement);
            simultaneous[right].push(entries[left].placement);
        }
    }
    for next in nested_targets.into_iter().flatten() {
        if history.contains(&next) {
            continue;
        }
        history.push(next);
        histories(
            entries,
            nested_targets,
            history,
            peaks,
            simultaneous,
            root_peak,
        )?;
        history.pop();
    }
    Ok(())
}
