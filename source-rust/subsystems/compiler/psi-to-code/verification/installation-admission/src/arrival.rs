// Support module for installation-admission: composes peak stack demands and
// simultaneous-liveness sets across x86-64 architectural exception and NMI/MCE
// arrival histories.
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

const INLINE_DEDICATED_DOMAINS: usize = 16;
const EMPTY_DOMAIN_BUCKET: u32 = u32::MAX;

struct DomainPeakTable {
    root_peak: u64, // Peak bytes on the interrupted (non-dedicated) stack.
    inline_peaks: [u64; INLINE_DEDICATED_DOMAINS], // Direct-indexed peaks for dedicated domain classes 0..16.
    overflow_entries: Vec<(u16, u64)>,             // (domain_class, peak_bytes) for classes >= 16.
    overflow_buckets: Vec<u32>, // Power-of-two open-addressed indices into `overflow_entries` (EMPTY_DOMAIN_BUCKET = empty).
}

impl DomainPeakTable {
    fn new() -> Self {
        Self {
            root_peak: 0,
            inline_peaks: [0; INLINE_DEDICATED_DOMAINS],
            overflow_entries: Vec::new(),
            overflow_buckets: Vec::new(),
        }
    }

    #[inline]
    fn overflow_bucket(domain_class: u16, mask: usize) -> usize {
        let folded = u64::from(domain_class);
        let mixed = folded ^ (folded >> 5) ^ (folded >> 11);
        (mixed as usize) & mask
    }

    #[inline]
    fn root_peak(&self) -> u64 {
        self.root_peak
    }

    #[inline]
    fn record(&mut self, domain: Option<u16>, bytes: u64) {
        match domain {
            None => {
                self.root_peak = self.root_peak.max(bytes);
            }
            Some(domain_class) if usize::from(domain_class) < INLINE_DEDICATED_DOMAINS => {
                let slot = &mut self.inline_peaks[usize::from(domain_class)];
                *slot = (*slot).max(bytes);
            }
            Some(domain_class) => self.record_overflow(domain_class, bytes),
        }
    }

    #[inline]
    fn get(&self, domain: Option<u16>) -> u64 {
        match domain {
            None => self.root_peak,
            Some(domain_class) if usize::from(domain_class) < INLINE_DEDICATED_DOMAINS => {
                self.inline_peaks[usize::from(domain_class)]
            }
            Some(domain_class) => self.get_overflow(domain_class),
        }
    }

    fn grow_overflow(&mut self) {
        let next_bucket_count = if self.overflow_buckets.is_empty() {
            32
        } else {
            self.overflow_buckets.len() * 2
        };
        let mask = next_bucket_count - 1;
        let mut buckets = vec![EMPTY_DOMAIN_BUCKET; next_bucket_count];
        for (entry_index, &(domain_class, _)) in self.overflow_entries.iter().enumerate() {
            let mut bucket_index = Self::overflow_bucket(domain_class, mask);
            while buckets[bucket_index] != EMPTY_DOMAIN_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            buckets[bucket_index] = entry_index as u32;
        }
        self.overflow_buckets = buckets;
    }

    fn record_overflow(&mut self, domain_class: u16, bytes: u64) {
        if self.overflow_buckets.is_empty()
            || (self.overflow_entries.len() + 1) * 2 > self.overflow_buckets.len()
        {
            self.grow_overflow();
        }
        let mask = self.overflow_buckets.len() - 1;
        let mut bucket_index = Self::overflow_bucket(domain_class, mask);
        loop {
            let slot = self.overflow_buckets[bucket_index];
            if slot == EMPTY_DOMAIN_BUCKET {
                let entry_index = self.overflow_entries.len() as u32;
                self.overflow_entries.push((domain_class, bytes));
                self.overflow_buckets[bucket_index] = entry_index;
                return;
            }
            let entry = &mut self.overflow_entries[slot as usize];
            if entry.0 == domain_class {
                entry.1 = entry.1.max(bytes);
                return;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn get_overflow(&self, domain_class: u16) -> u64 {
        if self.overflow_buckets.is_empty() {
            return 0;
        }
        let mask = self.overflow_buckets.len() - 1;
        let mut bucket_index = Self::overflow_bucket(domain_class, mask);
        loop {
            let slot = self.overflow_buckets[bucket_index];
            if slot == EMPTY_DOMAIN_BUCKET {
                return 0;
            }
            let entry = self.overflow_entries[slot as usize];
            if entry.0 == domain_class {
                return entry.1;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}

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
    let delivery = scope
        .interrupt_delivery_assumption()
        .ok_or(Error::Mismatch(
            "arrival composition lacks its explicit delivery condition",
        ))?;
    if entries.len() != scope.fatal_entries().len() + scope.acknowledgement_entries().len()
        || requirements.len() != entries.len()
    {
        return Err(Error::Mismatch(
            "arrival composition lost part of its entry roster",
        ));
    }
    let _anchor = scope.context_anchor().ok_or(Error::Mismatch(
        "arrival composition has no exact context recovery gate",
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
    let ack_index = build_identity_index(acks, |ack| (ack.application(), ack.machine()));
    let fatals = scope.fatal_entries();
    let fatal_index = build_identity_index(fatals, |fatal| (fatal.application(), fatal.machine()));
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
        let gate = resolve_arrival_gate(
            key,
            GateTable::new(
                acks,
                ack_index.as_deref(),
                |ack| (ack.application(), ack.machine()),
                |ack| ack.gate_byte_offset(),
            ),
            GateTable::new(
                fatals,
                fatal_index.as_deref(),
                |fatal| (fatal.application(), fatal.machine()),
                |fatal| fatal.gate_byte_offset(),
            ),
        )?;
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
            "installed delivery profile does not cover every architectural exception destination",
        ));
    }
    let physical_entry = physical_entry
        .filter(|root| root.semantic_entry == delivery.entry)
        .ok_or(Error::Mismatch(
            "arrival has no matching physical entry stack provision",
        ))?;
    let mut domain_peaks = DomainPeakTable::new();
    let mut history = [0usize; 3];
    for first in 0..inputs.len() {
        history[0] = first;
        histories(
            &inputs,
            [nmi_index, mc_index],
            &mut history,
            1,
            &mut domain_peaks,
        )?;
    }
    let simultaneous_plan = SimultaneousPlacementPlan::new(&inputs, nmi_index, mc_index);
    let root_peak = domain_peaks.root_peak();
    for row in requirements {
        let index = inputs
            .binary_search_by_key(&row.placement_index, |entry| entry.placement)
            .map_err(|_| Error::Mismatch("arrival requirement is outside its complete roster"))?;
        let domain_bytes = domain_peaks.get(inputs[index].domain);
        row.arrival = Some(InstalledArrivalStackDemand {
            physical_entry,
            root_reserve_bytes: root_peak,
            domain_bytes,
            simultaneous_placements: simultaneous_plan.for_entry(&inputs, index),
        });
    }
    Ok(())
}

type ArrivalIdentityKey = (u32, semantic_vocabulary::MachineId);

fn build_identity_index<T, F>(entries: &[T], key_of: F) -> Option<Vec<(ArrivalIdentityKey, usize)>>
where
    F: Fn(&T) -> ArrivalIdentityKey,
{
    if entries.len() > 1 && !entries.is_sorted_by_key(&key_of) {
        let mut rows: Vec<(ArrivalIdentityKey, usize)> = entries
            .iter()
            .enumerate()
            .map(|(index, entry)| (key_of(entry), index))
            .collect();
        rows.sort_unstable_by_key(|row| row.0);
        Some(rows)
    } else {
        None
    }
}

fn lookup_unique_gate<T, K, G>(
    entries: &[T],
    indexed: Option<&[(ArrivalIdentityKey, usize)]>,
    key: ArrivalIdentityKey,
    key_of: K,
    gate_of: G,
    duplicate_error: &'static str,
) -> Result<Option<u32>, Error>
where
    K: Fn(&T) -> ArrivalIdentityKey,
    G: Fn(&T) -> u32,
{
    if let Some(rows) = indexed {
        let position = rows.partition_point(|row| row.0 < key);
        let Some(&(_, entry_index)) = rows.get(position).filter(|row| row.0 == key) else {
            return Ok(None);
        };
        if rows.get(position + 1).is_some_and(|next| next.0 == key) {
            return Err(Error::Mismatch(duplicate_error));
        }
        Ok(Some(gate_of(&entries[entry_index])))
    } else {
        let position = entries.partition_point(|entry| key_of(entry) < key);
        let Some(entry) = entries.get(position).filter(|entry| key_of(entry) == key) else {
            return Ok(None);
        };
        if entries
            .get(position + 1)
            .is_some_and(|next| key_of(next) == key)
        {
            return Err(Error::Mismatch(duplicate_error));
        }
        Ok(Some(gate_of(entry)))
    }
}

struct GateTable<'a, T, K, G> {
    entries: &'a [T],
    index: Option<&'a [(ArrivalIdentityKey, usize)]>,
    key_of: K,
    gate_of: G,
}

impl<'a, T, K, G> GateTable<'a, T, K, G>
where
    K: Fn(&T) -> ArrivalIdentityKey,
    G: Fn(&T) -> u32,
{
    fn new(
        entries: &'a [T],
        index: Option<&'a [(ArrivalIdentityKey, usize)]>,
        key_of: K,
        gate_of: G,
    ) -> Self {
        Self {
            entries,
            index,
            key_of,
            gate_of,
        }
    }
}

fn resolve_arrival_gate<A, F, KA, GA, KF, GF>(
    key: ArrivalIdentityKey,
    acks: GateTable<'_, A, KA, GA>,
    fatals: GateTable<'_, F, KF, GF>,
) -> Result<u32, Error>
where
    KA: Fn(&A) -> ArrivalIdentityKey,
    GA: Fn(&A) -> u32,
    KF: Fn(&F) -> ArrivalIdentityKey,
    GF: Fn(&F) -> u32,
{
    let resolved_ack = lookup_unique_gate(
        acks.entries,
        acks.index,
        key,
        acks.key_of,
        acks.gate_of,
        "acknowledgement arrival identity is duplicated",
    )?;
    let resolved_fatal = lookup_unique_gate(
        fatals.entries,
        fatals.index,
        key,
        fatals.key_of,
        fatals.gate_of,
        "fatal arrival identity is duplicated",
    )?;
    match (resolved_ack, resolved_fatal) {
        (Some(_), Some(_)) => Err(Error::Mismatch(
            "arrival identity is admitted as both acknowledgement and fatal",
        )),
        (Some(gate), None) | (None, Some(gate)) => Ok(gate),
        (None, None) => Err(Error::Mismatch(
            "arrival entry has no admitted fatal identity",
        )),
    }
}

struct SimultaneousPlacementPlan {
    nmi_index: Option<usize>,         // Index into `inputs` for vector 2 (NMI).
    mc_index: Option<usize>,          // Index into `inputs` for vector 18 (MCE).
    dedicated_placements: Vec<usize>, // Sorted placement indices of all entries using a dedicated stack domain.
    nested_dedicated: [usize; 2], // Sorted placement indices of whichever of NMI/MCE use a dedicated stack.
    nested_dedicated_len: usize,  // Active prefix length of `nested_dedicated` (0..=2).
}

impl SimultaneousPlacementPlan {
    fn new(inputs: &[Entry], nmi_index: Option<usize>, mc_index: Option<usize>) -> Self {
        let dedicated_placements: Vec<usize> = inputs
            .iter()
            .filter(|entry| entry.domain.is_some())
            .map(|entry| entry.placement)
            .collect();
        let mut nested_dedicated = [0usize; 2];
        let mut nested_dedicated_len = 0usize;
        for nested in [nmi_index, mc_index].into_iter().flatten() {
            if inputs[nested].domain.is_some() {
                nested_dedicated[nested_dedicated_len] = inputs[nested].placement;
                nested_dedicated_len += 1;
            }
        }
        if nested_dedicated_len == 2 && nested_dedicated[0] > nested_dedicated[1] {
            nested_dedicated.swap(0, 1);
        }
        Self {
            nmi_index,
            mc_index,
            dedicated_placements,
            nested_dedicated,
            nested_dedicated_len,
        }
    }

    fn for_entry(&self, inputs: &[Entry], index: usize) -> Vec<usize> {
        if inputs[index].domain.is_none() {
            return Vec::new();
        }
        if Some(index) == self.nmi_index || Some(index) == self.mc_index {
            let own = inputs[index].placement;
            let mut result = Vec::with_capacity(self.dedicated_placements.len().saturating_sub(1));
            for &placement in &self.dedicated_placements {
                if placement != own {
                    result.push(placement);
                }
            }
            result
        } else {
            self.nested_dedicated[..self.nested_dedicated_len].to_vec()
        }
    }
}

// Enumerates feasible arrival nesting histories up to depth 3 (one initial
// arrival plus at most NMI and MCE, since architectural blocking prevents
// re-entering the same NMI/MCE vector). Rejects any history where two
// simultaneously live arrivals share a dedicated stack class, because the
// second arrival would reload the same IST stack top over the first.
fn histories(
    entries: &[Entry],
    nested_targets: [Option<usize>; 2],
    history: &mut [usize; 3],
    history_len: usize,
    domain_peaks: &mut DomainPeakTable,
) -> Result<(), Error> {
    let active_history = &history[..history_len];
    let mut active = None;
    let mut occupancy = [(None, 0u64); 4];
    let mut occupancy_len = 1usize;
    for &index in active_history {
        let entry = &entries[index];
        if let Some(domain) = entry.domain {
            active = Some(domain);
        }
        let position = occupancy[..occupancy_len]
            .iter()
            .position(|(domain, _)| *domain == active)
            .unwrap_or_else(|| {
                let write_position = occupancy_len;
                occupancy[write_position] = (active, 0);
                occupancy_len += 1;
                write_position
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
        domain_peaks.record(domain, bytes);
    }
    for (position, &left) in active_history.iter().enumerate() {
        if entries[left].domain.is_none() {
            continue;
        }
        for &right in &active_history[position + 1..] {
            if entries[right].domain.is_none() {
                continue;
            }
            if entries[left].domain == entries[right].domain {
                return Err(Error::Mismatch(
                    "simultaneous arrivals reload one dedicated stack top",
                ));
            }
        }
    }
    if history_len < history.len() {
        for next in nested_targets.into_iter().flatten() {
            if history[..history_len].contains(&next) {
                continue;
            }
            history[history_len] = next;
            histories(
                entries,
                nested_targets,
                history,
                history_len + 1,
                domain_peaks,
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        ArrivalCompositionError, DomainPeakTable, Entry, GateTable, SimultaneousPlacementPlan,
        build_identity_index, resolve_arrival_gate,
    };
    use semantic_vocabulary::MachineId;

    fn machine(raw: u64) -> MachineId {
        MachineId::new(raw).unwrap()
    }

    #[test]
    fn a_returning_handler_cannot_share_a_reloaded_stack_top_with_a_nested_arrival() {
        let entry = |vector, domain| Entry {
            placement: usize::from(vector),
            vector,
            domain: Some(domain),
            bytes: 64,
            alignment: 16,
        };
        let check = |nested_domain| {
            super::histories(
                &[entry(32, 1), entry(2, nested_domain)],
                [Some(1), None],
                &mut [0; 3],
                1,
                &mut DomainPeakTable::new(),
            )
        };
        assert!(check(2).is_ok());
        assert!(matches!(
            check(1),
            Err(ArrivalCompositionError::Mismatch(
                "simultaneous arrivals reload one dedicated stack top"
            ))
        ));
    }

    #[test]
    fn resolve_arrival_gate_rejects_duplicate_ack_fatal_and_overlap_across_orderings() {
        let resolve = |key: (u32, MachineId),
                       acks: &[(u32, MachineId, u32)],
                       fatals: &[(u32, MachineId, u32)]| {
            let ack_index = build_identity_index(acks, |row| (row.0, row.1));
            let fatal_index = build_identity_index(fatals, |row| (row.0, row.1));
            resolve_arrival_gate(
                key,
                GateTable::new(
                    acks,
                    ack_index.as_deref(),
                    |row| (row.0, row.1),
                    |row| row.2,
                ),
                GateTable::new(
                    fatals,
                    fatal_index.as_deref(),
                    |row| (row.0, row.1),
                    |row| row.2,
                ),
            )
        };

        // Sorted and unsorted disjoint entries resolve cleanly.
        let acks_sorted = [(0, machine(1), 512), (1, machine(2), 528)];
        let acks_unsorted = [(1, machine(2), 528), (0, machine(1), 512)];
        let fatals_sorted = [(2, machine(3), 32), (3, machine(4), 48)];
        let fatals_unsorted = [(3, machine(4), 48), (2, machine(3), 32)];
        for (acks, fatals) in [
            (&acks_sorted[..], &fatals_sorted[..]),
            (&acks_unsorted[..], &fatals_unsorted[..]),
        ] {
            assert_eq!(resolve((0, machine(1)), acks, fatals), Ok(512));
            assert_eq!(resolve((3, machine(4)), acks, fatals), Ok(48));
            assert_eq!(
                resolve((9, machine(9)), acks, fatals),
                Err(ArrivalCompositionError::Mismatch(
                    "arrival entry has no admitted fatal identity",
                ))
            );
        }

        // Duplicate acknowledgement identity fails closed whether sorted or unsorted.
        let dup_acks_sorted = [(0, machine(1), 512), (0, machine(1), 544)];
        let dup_acks_unsorted = [
            (2, machine(2), 528),
            (0, machine(1), 512),
            (0, machine(1), 544),
        ];
        for acks in [&dup_acks_sorted[..], &dup_acks_unsorted[..]] {
            assert_eq!(
                resolve((0, machine(1)), acks, &fatals_sorted),
                Err(ArrivalCompositionError::Mismatch(
                    "acknowledgement arrival identity is duplicated",
                ))
            );
        }

        // Duplicate fatal identity fails closed whether sorted or unsorted.
        let dup_fatals_sorted = [(2, machine(3), 32), (2, machine(3), 64)];
        let dup_fatals_unsorted = [
            (5, machine(5), 80),
            (2, machine(3), 32),
            (2, machine(3), 64),
        ];
        for fatals in [&dup_fatals_sorted[..], &dup_fatals_unsorted[..]] {
            assert_eq!(
                resolve((2, machine(3)), &acks_sorted, fatals),
                Err(ArrivalCompositionError::Mismatch(
                    "fatal arrival identity is duplicated",
                ))
            );
        }

        // Identity admitted as both acknowledgement and fatal fails closed.
        let overlapping_fatals = [(0, machine(1), 32), (2, machine(3), 48)];
        assert_eq!(
            resolve((0, machine(1)), &acks_unsorted, &overlapping_fatals),
            Err(ArrivalCompositionError::Mismatch(
                "arrival identity is admitted as both acknowledgement and fatal",
            ))
        );
    }

    #[test]
    fn simultaneous_placement_plan_matches_recursive_histories_across_modes() {
        for (nmi_dom, mc_dom) in [
            (None, None),
            (Some(1u16), None),
            (None, Some(2u16)),
            (Some(1u16), Some(2u16)),
        ] {
            // 72 entries sorted by placement_index, with NMI at placement 40 (index 40)
            // and MC at placement 10 (index 10) to verify out-of-order nested placement sorting.
            let mut inputs = Vec::with_capacity(72);
            for input_index in 0..72usize {
                let vector = match input_index {
                    10 => 18u16,
                    40 => 2u16,
                    2 => 10u16,
                    18 => 40u16,
                    _ => input_index as u16,
                };
                let domain = match vector {
                    2 => nmi_dom,
                    18 => mc_dom,
                    v if v % 7 == 0 => Some(3u16),
                    _ => None,
                };
                inputs.push(Entry {
                    placement: input_index * 10 + 5,
                    vector,
                    domain,
                    bytes: 64,
                    alignment: 16,
                });
            }
            let nmi_index = inputs.iter().position(|entry| entry.vector == 2);
            let mc_index = inputs.iter().position(|entry| entry.vector == 18);

            // Reference recursive traversal collecting simultaneous pairs.
            fn ref_histories(
                entries: &[Entry],
                nested: [Option<usize>; 2],
                hist: &mut Vec<usize>,
                sim: &mut [Vec<usize>],
            ) {
                for (pos, &left) in hist.iter().enumerate() {
                    if entries[left].domain.is_none() {
                        continue;
                    }
                    for &right in &hist[pos + 1..] {
                        if entries[right].domain.is_none() {
                            continue;
                        }
                        sim[left].push(entries[right].placement);
                        sim[right].push(entries[left].placement);
                    }
                }
                for next in nested.into_iter().flatten() {
                    if !hist.contains(&next) {
                        hist.push(next);
                        ref_histories(entries, nested, hist, sim);
                        hist.pop();
                    }
                }
            }
            let mut expected = vec![Vec::new(); inputs.len()];
            let mut hist = Vec::with_capacity(3);
            for first in 0..inputs.len() {
                hist.clear();
                hist.push(first);
                ref_histories(&inputs, [nmi_index, mc_index], &mut hist, &mut expected);
            }
            for row in &mut expected {
                row.sort_unstable();
                row.dedup();
            }

            let plan = SimultaneousPlacementPlan::new(&inputs, nmi_index, mc_index);
            for (idx, exp) in expected.iter().enumerate() {
                assert_eq!(&plan.for_entry(&inputs, idx), exp);
            }
        }
    }

    #[test]
    fn domain_peak_table_tracks_root_inline_and_overflow_domains() {
        let mut peaks = DomainPeakTable::new();
        assert_eq!(peaks.root_peak(), 0);
        assert_eq!(peaks.get(None), 0);
        assert_eq!(peaks.get(Some(0)), 0);
        assert_eq!(peaks.get(Some(200)), 0);

        peaks.record(None, 128);
        peaks.record(None, 64);
        peaks.record(None, 256);
        assert_eq!(peaks.root_peak(), 256);
        assert_eq!(peaks.get(None), 256);

        for domain_class in 0u16..16u16 {
            let base = u64::from(domain_class + 1) * 32;
            peaks.record(Some(domain_class), base);
            peaks.record(Some(domain_class), base / 2);
            peaks.record(Some(domain_class), base + 16);
        }
        assert!(peaks.overflow_entries.is_empty());

        for offset in 0u16..48u16 {
            let domain_class = 16u16 + offset * 37u16;
            let expected = u64::from(offset + 1) * 64;
            peaks.record(Some(domain_class), expected - 16);
            peaks.record(Some(domain_class), expected);
            peaks.record(Some(domain_class), expected - 32);
        }

        for domain_class in 0u16..16u16 {
            let expected = u64::from(domain_class + 1) * 32 + 16;
            assert_eq!(peaks.get(Some(domain_class)), expected);
        }
        for offset in 0u16..48u16 {
            let domain_class = 16u16 + offset * 37u16;
            let expected = u64::from(offset + 1) * 64;
            assert_eq!(peaks.get(Some(domain_class)), expected);
        }
        assert_eq!(peaks.get(Some(60_000)), 0);
    }
}
