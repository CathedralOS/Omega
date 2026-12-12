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
    let req_index =
        if requirements.len() > 1 && !requirements.is_sorted_by_key(|row| row.placement_index) {
            let mut rows: Vec<(usize, usize)> = requirements
                .iter()
                .enumerate()
                .map(|(index, row)| (row.placement_index, index))
                .collect();
            rows.sort_unstable_by_key(|row| row.0);
            Some(rows)
        } else {
            None
        };
    let acks = scope.acknowledgement_entries();
    let ack_index =
        if acks.len() > 1 && !acks.is_sorted_by_key(|ack| (ack.application(), ack.machine())) {
            let mut rows: Vec<((u32, semantic_vocabulary::MachineId), usize)> = acks
                .iter()
                .enumerate()
                .map(|(index, ack)| ((ack.application(), ack.machine()), index))
                .collect();
            rows.sort_unstable();
            Some(rows)
        } else {
            None
        };
    let fatals = scope.fatal_entries();
    let fatal_index = if fatals.len() > 1
        && !fatals.is_sorted_by_key(|fatal| (fatal.application(), fatal.machine()))
    {
        let mut rows: Vec<((u32, semantic_vocabulary::MachineId), usize)> = fatals
            .iter()
            .enumerate()
            .map(|(index, fatal)| ((fatal.application(), fatal.machine()), index))
            .collect();
        rows.sort_unstable_by_key(|row| row.0);
        Some(rows)
    } else {
        None
    };
    let mut inputs = Vec::with_capacity(entries.len());
    for entry in entries {
        let (row, duplicate_req) = if let Some(indexed) = &req_index {
            let req_pos = indexed.partition_point(|row| row.0 < entry.placement_index);
            let Some(&(placement, req_idx)) = indexed
                .get(req_pos)
                .filter(|row| row.0 == entry.placement_index)
            else {
                return Err(Error::Mismatch("arrival entry has no measured body"));
            };
            let duplicate = indexed
                .get(req_pos + 1)
                .is_some_and(|next| next.0 == placement);
            (&requirements[req_idx], duplicate)
        } else {
            let req_pos =
                requirements.partition_point(|row| row.placement_index < entry.placement_index);
            let Some(row) = requirements
                .get(req_pos)
                .filter(|row| row.placement_index == entry.placement_index)
            else {
                return Err(Error::Mismatch("arrival entry has no measured body"));
            };
            let duplicate = requirements
                .get(req_pos + 1)
                .is_some_and(|next| next.placement_index == entry.placement_index);
            (row, duplicate)
        };
        if duplicate_req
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
        let key = (entry.placement.application_index, row.entry);
        let ack_gate = if let Some(indexed) = &ack_index {
            let ack_pos = indexed.partition_point(|row| row.0 < key);
            indexed
                .get(ack_pos)
                .filter(|row| row.0 == key)
                .map(|&(_, ack_idx)| acks[ack_idx].gate_byte_offset())
        } else {
            let ack_pos = acks.partition_point(|ack| (ack.application(), ack.machine()) < key);
            acks.get(ack_pos)
                .filter(|ack| (ack.application(), ack.machine()) == key)
                .map(|ack| ack.gate_byte_offset())
        };
        let gate = if let Some(gate) = ack_gate {
            gate
        } else if let Some(indexed) = &fatal_index {
            let fatal_pos = indexed.partition_point(|row| row.0 < key);
            let Some(&(_, fatal_idx)) = indexed.get(fatal_pos).filter(|row| row.0 == key) else {
                return Err(Error::Mismatch(
                    "arrival entry has no admitted fatal identity",
                ));
            };
            if indexed.get(fatal_pos + 1).is_some_and(|next| next.0 == key) {
                return Err(Error::Mismatch("fatal arrival identity is duplicated"));
            }
            fatals[fatal_idx].gate_byte_offset()
        } else {
            let fatal_pos =
                fatals.partition_point(|fatal| (fatal.application(), fatal.machine()) < key);
            let Some(fatal) = fatals
                .get(fatal_pos)
                .filter(|fatal| (fatal.application(), fatal.machine()) == key)
            else {
                return Err(Error::Mismatch(
                    "arrival entry has no admitted fatal identity",
                ));
            };
            if fatals
                .get(fatal_pos + 1)
                .is_some_and(|next| (next.application(), next.machine()) == key)
            {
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
    let mut domain_peaks: Vec<(Option<u16>, u64)> = Vec::new();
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
            &mut domain_peaks,
            &mut simultaneous,
            &mut root_peak,
        )?;
    }
    for row in requirements {
        let index = inputs
            .binary_search_by_key(&row.placement_index, |entry| entry.placement)
            .map_err(|_| Error::Mismatch("arrival requirement is outside its complete roster"))?;
        if simultaneous[index].len() > 1
            && !simultaneous[index].windows(2).all(|pair| pair[0] < pair[1])
        {
            if !simultaneous[index].is_sorted() {
                simultaneous[index].sort_unstable();
            }
            simultaneous[index].dedup();
        }
        let domain_bytes = domain_peaks
            .binary_search_by_key(&inputs[index].domain, |&(domain, _)| domain)
            .map(|pos| domain_peaks[pos].1)
            .unwrap_or(0);
        row.arrival = Some(InstalledArrivalStackDemand {
            physical_entry,
            root_reserve_bytes: root_peak,
            domain_bytes,
            simultaneous_placements: std::mem::take(&mut simultaneous[index]),
        });
    }
    Ok(())
}

fn histories(
    entries: &[Entry],
    nested_targets: [Option<usize>; 2],
    history: &mut Vec<usize>,
    domain_peaks: &mut Vec<(Option<u16>, u64)>,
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
        match domain_peaks.binary_search_by_key(&domain, |&(d, _)| d) {
            Ok(pos) => domain_peaks[pos].1 = domain_peaks[pos].1.max(bytes),
            Err(pos) => domain_peaks.insert(pos, (domain, bytes)),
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
            domain_peaks,
            simultaneous,
            root_peak,
        )?;
        history.pop();
    }
    Ok(())
}
