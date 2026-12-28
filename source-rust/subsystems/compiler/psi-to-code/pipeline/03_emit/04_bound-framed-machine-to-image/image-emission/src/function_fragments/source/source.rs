// Read-only accessors and flat lookup indexes over `ObjectEmissionInput`
// shared by `production` and `validation`: function facts, frame layouts,
// callable invocations, publication contracts, ABIs, temporary stack peaks
// (carried, decoded from readback, and replayed from `FragmentReplay`), and
// call-stack edges (delegated to `stack_calls`).
//
// `MachineRowIndex` avoids heap allocation when rows arrive strictly sorted by
// `MachineId`: `unique()` probes `machine.get() - 1` first for dense 1-based
// IDs and falls back to binary search. When unsorted, it builds a sorted
// `(MachineId, row_index)` indirection table and rejects duplicate IDs.
// `FunctionRosters` holds one such index per physical roster, built once per
// object and shared by every function's projection.
//
// `FlatUniqueSet` stays table-free while instruction IDs arrive in strictly
// ascending order, switching to an open-addressed linear-probing table
// (SplitMix64 mixing via `mix_u64`, <= 50% load factor, 1-based bucket slots
// with 0 as empty) only if an out-of-order key appears.
//
// Temporary stack replay tests live in tests/temporary_stack.rs.
// `machine_row_index_tests` at the bottom covers `MachineRowIndex`.

pub(super) fn profile(
    source: &crate::object_input::ObjectEmissionInput,
) -> Option<target::TargetProfile> {
    source.emission_facts().physical.contracts.profile()
}

use super::Error;
use crate::object_input::ObjectEmissionInput;
use machine_code::boundary_settlements::{
    PhysicalBoundarySettlement, PhysicalBoundarySettlementFunction,
};
use machine_code::call_origins::PhysicalFunctionCallOrigins;
use machine_code::function_metadata::FunctionTemporaryStack;
use machine_code::internal_call_plans::PhysicalFunctionInternalCalls;
use machine_code::{FunctionFragment, FunctionTargetFrameLayout};
use semantic_vocabulary::MachineId;

mod stack_calls;

pub(super) use stack_calls::{CallStackEdge, InternalCallIndex, stack_calls_indexed};

pub(super) struct MachineRowIndex<'input, T> {
    rows: &'input [T],
    machine_of: fn(&T) -> MachineId,
    sorted_order: Option<Vec<(MachineId, usize)>>, // `None` when `rows` is already strictly sorted by `MachineId`.
}

impl<'input, T> MachineRowIndex<'input, T> {
    fn build(rows: &'input [T], machine_of: fn(&T) -> MachineId) -> Self {
        let strictly_sorted = rows
            .windows(2)
            .all(|pair| machine_of(&pair[0]) < machine_of(&pair[1]));
        let sorted_order = if strictly_sorted {
            None
        } else {
            let mut order: Vec<(MachineId, usize)> = rows
                .iter()
                .enumerate()
                .map(|(row_index, row)| (machine_of(row), row_index))
                .collect();
            order.sort_unstable();
            Some(order)
        };
        Self {
            rows,
            machine_of,
            sorted_order,
        }
    }

    fn locate(&self, machine: MachineId) -> MachineRows<'input, T> {
        let Some(order) = self.sorted_order.as_deref() else {
            let probe_index = machine.get().saturating_sub(1) as usize;
            if let Some(row) = self.rows.get(probe_index)
                && (self.machine_of)(row) == machine
            {
                return MachineRows::One(row);
            }
            return match self.rows.binary_search_by_key(&machine, self.machine_of) {
                Ok(row_index) => MachineRows::One(&self.rows[row_index]),
                Err(_) => MachineRows::Absent,
            };
        };
        let position = order.partition_point(|&(candidate, _)| candidate < machine);
        let Some(&(_, row_index)) = order
            .get(position)
            .filter(|&&(candidate, _)| candidate == machine)
        else {
            return MachineRows::Absent;
        };
        // Equal machines sort by row index, so the first entry is the first row.
        let first = &self.rows[row_index];
        if order
            .get(position + 1)
            .is_some_and(|&(next_machine, _)| next_machine == machine)
        {
            MachineRows::Repeated { first }
        } else {
            MachineRows::One(first)
        }
    }

    pub(super) fn unique(
        &self,
        machine: MachineId,
        mismatch: &'static str,
    ) -> Result<&'input T, Error> {
        match self.locate(machine) {
            MachineRows::One(row) => Ok(row),
            MachineRows::Absent | MachineRows::Repeated { .. } => Err(Error::Mismatch(mismatch)),
        }
    }
}

/// The rows a roster holds for one machine. Callers decide whether a repeated
/// machine is refused.
enum MachineRows<'input, T> {
    Absent,
    One(&'input T),
    Repeated { first: &'input T },
}

/// Machine lookups shared by every function projected from one object. The
/// physical rosters check uniqueness on each call by scanning every row, which
/// costs one full scan per function; these indexes answer the same questions
/// without repeating that scan.
pub(super) struct FunctionRosters<'input> {
    fragments: MachineRowIndex<'input, FunctionFragment>,
    call_origins: MachineRowIndex<'input, PhysicalFunctionCallOrigins>,
    internal_calls: MachineRowIndex<'input, PhysicalFunctionInternalCalls>,
    boundary_settlements: MachineRowIndex<'input, PhysicalBoundarySettlementFunction>,
}

impl<'input> FunctionRosters<'input> {
    pub(super) fn build(source: &'input ObjectEmissionInput) -> Self {
        let physical = &source.emission_facts().physical;
        Self {
            fragments: MachineRowIndex::build(&source.fragments().functions, |row| row.machine),
            call_origins: MachineRowIndex::build(&physical.calls.functions, |row| row.machine),
            internal_calls: MachineRowIndex::build(&physical.internal_calls.functions, |row| {
                row.machine
            }),
            boundary_settlements: MachineRowIndex::build(
                &physical.boundary_settlements.functions,
                |row| row.machine,
            ),
        }
    }

    pub(super) fn fragment(&self, machine: MachineId) -> Option<&'input FunctionFragment> {
        match self.fragments.locate(machine) {
            MachineRows::One(fragment) | MachineRows::Repeated { first: fragment } => {
                Some(fragment)
            }
            MachineRows::Absent => None,
        }
    }

    fn call_origins(&self, machine: MachineId) -> Option<&'input PhysicalFunctionCallOrigins> {
        match self.call_origins.locate(machine) {
            MachineRows::One(origins) => Some(origins),
            MachineRows::Absent | MachineRows::Repeated { .. } => None,
        }
    }

    pub(super) fn internal_calls(
        &self,
        machine: MachineId,
    ) -> Result<&'input PhysicalFunctionInternalCalls, Error> {
        match self.internal_calls.locate(machine) {
            MachineRows::One(calls) => Ok(calls),
            MachineRows::Absent => Err(Error::Mismatch("calls have no physical function")),
            MachineRows::Repeated { .. } => {
                Err(Error::Mismatch("calls have duplicate physical functions"))
            }
        }
    }

    pub(super) fn boundary_settlements(
        &self,
        machine: MachineId,
    ) -> Result<&'input [PhysicalBoundarySettlement], Error> {
        match self.boundary_settlements.locate(machine) {
            MachineRows::One(function) => function
                .rows
                .as_deref()
                .map_err(|reason| Error::Mismatch(reason)),
            MachineRows::Absent => Err(Error::Mismatch("settlements have no physical function")),
            MachineRows::Repeated { .. } => Err(Error::Mismatch(
                "settlements have duplicate physical functions",
            )),
        }
    }
}

pub(super) fn function_facts_index(
    source: &ObjectEmissionInput,
) -> MachineRowIndex<'_, target_vocabulary::publication::EmissionFunctionFacts> {
    MachineRowIndex::build(&source.emission_facts().semantic.program.functions, |row| {
        row.machine
    })
}

pub(super) fn frame_index(
    source: &ObjectEmissionInput,
) -> MachineRowIndex<'_, FunctionTargetFrameLayout> {
    MachineRowIndex::build(&source.frame_layout().functions, |row| row.machine)
}

/// Callable reach was evaluated during preparation against the exact optimized
/// program and invocation roots; the driver carried the program entry's summary.
pub(super) fn callable_invocations(
    source: &ObjectEmissionInput,
) -> Result<&terminal_semantics::callable_values::ReachableCallableInvocations, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .execution()
        .map(target_vocabulary::NativeExecutionFacts::callable_invocations)
        .ok_or(Error::Mismatch(
            "current program has no prepared callable invocation context",
        ))
}

pub(super) fn publication_function(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::NativeFunctionPublication, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .publication()
        .function(machine)
        .ok_or(Error::Mismatch("current function has no publication facts"))
}

/// The target calling contract retained by the current physical program.
pub(super) fn function_abi(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::function_abi::LegalizedFunctionAbi, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch(
            "shared function has no current calling contract",
        ))
}

pub(super) fn temporary_stack_index(
    rows: &[FunctionTemporaryStack],
    machine: MachineId,
) -> Result<usize, Error> {
    let probe_index = machine.get().saturating_sub(1) as usize;
    if let Some(row) = rows.get(probe_index)
        && row.machine == machine
    {
        return Ok(probe_index);
    }
    rows.binary_search_by_key(&machine, |row| row.machine)
        .map_err(|_| Error::Mismatch("missing selected function for temporary stack replay"))
}

fn ordered_temporary_stack_rows(
    mut rows: Vec<FunctionTemporaryStack>,
    duplicate: &'static str,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    if !rows.is_sorted_by_key(|row| row.machine) {
        rows.sort_unstable_by_key(|row| row.machine);
    }
    if rows
        .windows(2)
        .any(|pair| pair[0].machine == pair[1].machine)
    {
        return Err(Error::Mismatch(duplicate));
    }
    Ok(rows)
}

pub(super) fn temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<std::borrow::Cow<'_, [FunctionTemporaryStack]>, Error> {
    let rows = source.emission_facts().physical.temporary_stack.as_slice();
    if rows
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine)
    {
        return Ok(std::borrow::Cow::Borrowed(rows));
    }
    ordered_temporary_stack_rows(rows.to_vec(), "temporary stack plan repeats a function")
        .map(std::borrow::Cow::Owned)
}

// SplitMix64 finalizer used to scatter packed `(MachineId, SelectedInstructionId)`
// keys for `FlatUniqueSet` open addressing.
fn mix_u64(raw: u64) -> usize {
    let mut mixed = raw.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

struct FlatUniqueSet<K> {
    entries: Vec<K>,     // Inserted keys; strictly ascending while `sorted` is true.
    buckets: Vec<usize>, // Power-of-two open-addressed table storing `entry_index + 1` (0 = empty); empty while `sorted` is true.
    sorted: bool,        // Fast path: avoids hashing until an out-of-order key arrives.
}

impl<K: Copy + Ord> FlatUniqueSet<K> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
            sorted: true,
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
        self.buckets.clear();
        self.sorted = true;
    }

    fn insert(&mut self, key: K, hash_of: impl Fn(K) -> usize) -> bool {
        if self.sorted {
            match self.entries.last() {
                None => {
                    self.entries.push(key);
                    return true;
                }
                Some(&last) if last < key => {
                    self.entries.push(key);
                    return true;
                }
                Some(&last) if last == key => return false,
                Some(_) => {
                    if self.entries.binary_search(&key).is_ok() {
                        return false;
                    }
                    self.sorted = false;
                    let bucket_count = ((self.entries.len() + 1) * 2).next_power_of_two().max(16);
                    self.rehash(bucket_count, &hash_of);
                }
            }
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let next_count = (self.buckets.len() * 2).max(16);
            self.rehash(next_count, &hash_of);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = hash_of(key) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push(key);
                self.buckets[slot] = self.entries.len();
                return true;
            }
            if self.entries[entry - 1] == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash(&mut self, bucket_count: usize, hash_of: &impl Fn(K) -> usize) {
        let mask = bucket_count - 1;
        let mut buckets = vec![0usize; bucket_count];
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot = hash_of(entry_key) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = entry_index + 1;
        }
        self.buckets = buckets;
    }
}

pub(super) fn decoded_temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut peaks = ordered_temporary_stack_rows(
        source
            .emission_facts()
            .physical
            .cpu
            .functions
            .iter()
            .map(|function| FunctionTemporaryStack {
                machine: function.machine,
                byte_count: 0,
            })
            .collect(),
        "encoding instruction roster changed for temporary stack replay",
    )?;
    let mut rows = source.readback().instruction_effects.iter();
    let roster = &source.emission_facts().physical.cpu.instruction_roster;
    let mut seen: FlatUniqueSet<(MachineId, selected_instructions::SelectedInstructionId)> =
        FlatUniqueSet::new();
    let mut last_peak: Option<(MachineId, usize)> = None;
    for &(machine, instruction) in roster {
        let row = rows.next().ok_or(Error::Mismatch(
            "missing encoding row for temporary stack replay",
        ))?;
        if row.machine != machine
            || row.instruction != instruction
            || !seen.insert((machine, instruction), |(machine_id, instruction_id)| {
                mix_u64(machine_id.get().rotate_left(32) ^ u64::from(instruction_id.0))
            })
        {
            return Err(Error::Mismatch(
                "encoding instruction roster changed for temporary stack replay",
            ));
        }
        let peak_index = match last_peak {
            Some((cached_machine, cached_index)) if cached_machine == machine => cached_index,
            _ => {
                let resolved = temporary_stack_index(&peaks, machine)?;
                last_peak = Some((machine, resolved));
                resolved
            }
        };
        if let Some(effects) = row.effects() {
            let peak = &mut peaks[peak_index].byte_count;
            *peak = (*peak).max(stack_temporary_bytes(effects));
        }
    }
    if rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    Ok(peaks)
}

pub(super) fn replayed_temporary_stack_bytes_by_function(
    replay: &crate::FragmentReplay,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let originals = replay.original_encoding().ok_or(Error::Mismatch(
        "original physical instructions were not retained (ReplayUnavailable)",
    ))?;
    let encoding = &originals.encoding;
    temporary_stack_bytes_for_selected_functions(
        originals.physical.functions.iter(),
        encoding.rows(),
        encoding.encoded(),
    )
}

#[cfg(test)]
fn temporary_stack_bytes_for_function(
    machine: MachineId,
    selected: &selected_instructions::SelectedFunctions,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<u32, Error> {
    selected.function(machine).ok_or(Error::Mismatch(
        "missing selected function for temporary stack replay",
    ))?;
    let peaks = temporary_stack_bytes_for_selected_functions(selected.iter(), rows, encoded)?;
    Ok(peaks[temporary_stack_index(&peaks, machine)?].byte_count)
}

fn temporary_stack_bytes_for_selected_functions<'function>(
    selected: impl IntoIterator<Item = &'function selected_instructions::SelectedFunction>,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut encoded_rows = rows.iter();
    let mut peaks = Vec::new();
    let mut identities: FlatUniqueSet<selected_instructions::SelectedInstructionId> =
        FlatUniqueSet::new();
    for function in selected {
        identities.clear();
        let mut function_peak = 0u32;
        for block in &function.blocks {
            for instruction in block.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            )) {
                let row = encoded_rows.next().ok_or(Error::Mismatch(
                    "missing encoding row for temporary stack replay",
                ))?;
                if row.instruction != instruction.id
                    || !identities.insert(row.instruction, |instruction_id| {
                        mix_u64(u64::from(instruction_id.0))
                    })
                {
                    return Err(Error::Mismatch(
                        "encoding instruction roster changed for temporary stack replay",
                    ));
                }
                if let Some(footprint) = encoded.footprint(row.footprint) {
                    function_peak = function_peak.max(stack_temporary_bytes(&footprint.encoded));
                }
            }
        }
        peaks.push(FunctionTemporaryStack {
            machine: function.machine,
            byte_count: function_peak,
        });
    }
    if encoded_rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    ordered_temporary_stack_rows(
        peaks,
        "encoding instruction roster changed for temporary stack replay",
    )
}

fn stack_temporary_bytes(effects: &selected_instructions::MachineEncodedEffects) -> u32 {
    match effects.stack {
        selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
            byte_count, ..
        } => u32::from(byte_count),
        selected_instructions::MachineEncodedStackEffect::UnchangedV1
        | selected_instructions::MachineEncodedStackEffect::PopBytesV1 { .. }
        | selected_instructions::MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            ..
        } => 0,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod machine_row_index_tests {
    use super::*;

    #[test]
    fn machine_row_index_uses_zero_alloc_fast_path_when_strictly_sorted_and_rejects_duplicates() {
        let dense: Vec<MachineId> = (1..=10)
            .map(|machine_number| MachineId::new(machine_number).unwrap())
            .collect();
        let dense_index = MachineRowIndex::build(&dense, |&id| id);
        assert!(dense_index.sorted_order.is_none());
        assert_eq!(
            *dense_index
                .unique(MachineId::new(7).unwrap(), "dup")
                .unwrap(),
            MachineId::new(7).unwrap()
        );
        assert!(
            dense_index
                .unique(MachineId::new(99).unwrap(), "miss")
                .is_err()
        );

        let sparse = vec![
            MachineId::new(2).unwrap(),
            MachineId::new(10).unwrap(),
            MachineId::new(40).unwrap(),
        ];
        let sparse_index = MachineRowIndex::build(&sparse, |&id| id);
        assert!(sparse_index.sorted_order.is_none());
        assert_eq!(
            *sparse_index
                .unique(MachineId::new(10).unwrap(), "dup")
                .unwrap(),
            MachineId::new(10).unwrap()
        );

        let unsorted_dup = vec![
            MachineId::new(5).unwrap(),
            MachineId::new(2).unwrap(),
            MachineId::new(5).unwrap(),
        ];
        let dup_index = MachineRowIndex::build(&unsorted_dup, |&id| id);
        assert!(dup_index.sorted_order.is_some());
        assert_eq!(
            *dup_index.unique(MachineId::new(2).unwrap(), "dup").unwrap(),
            MachineId::new(2).unwrap()
        );
        let repeated = MachineId::new(5).unwrap();
        assert!(dup_index.unique(repeated, "dup").is_err());
        assert!(matches!(
            dup_index.locate(repeated),
            MachineRows::Repeated { first } if std::ptr::eq(first, &unsorted_dup[0])
        ));
        assert!(matches!(
            dup_index.locate(MachineId::new(3).unwrap()),
            MachineRows::Absent
        ));
    }
}
