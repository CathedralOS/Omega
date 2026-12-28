// Sealed callable-reach summaries and preparation roots (`NativeExecutionFacts`) shared across
// native stages with a domain-separated content identity.

use std::sync::Arc;

use ::wire::digest_encoder::DomainDigestEncoder;
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationUnitIdentity, OptimizationWorkBudget,
};
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;
pub use terminal_psi::execution::callable_reach::ReachableCallableInvocations;
use terminal_psi::execution::callable_reach::{CallableValuePossibilities, ReachedCallableTarget};

pub const NATIVE_EXECUTION_FACTS_DOMAIN: &[u8] = b"omega.native-execution-facts.v2\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NativeExecutionRoots {
    pub psi: TerminalPsiIdentity,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub selection: OptimizationSelectionIdentity,
    pub budget_per_pass: OptimizationWorkBudget,
    pub entry: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeExecutionFactsError {
    Invalid(&'static str),
    Wire(psi_declaration_encoding::CodecError),
}

impl std::fmt::Display for NativeExecutionFactsError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(reason) => formatter.write_str(reason),
            Self::Wire(cause) => write!(formatter, "callable result cannot be encoded: {cause}"),
        }
    }
}

impl std::error::Error for NativeExecutionFactsError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeExecutionFacts {
    rows: Arc<ExecutionRows>,
    identity: [u8; 32],
}

#[derive(Debug, PartialEq, Eq)]
struct ExecutionRows {
    roots: NativeExecutionRoots,
    main: Arc<ReachableCallableInvocations>,
    entries: Vec<(MachineId, Arc<ReachableCallableInvocations>)>, // Strictly sorted by `MachineId`; matches `main.roots` minus `roots.entry`.
    main_bytes: Vec<u8>,
    entry_byte_offsets: Vec<usize>, // Length `entries.len() + 1`; prefix-sum slices into `entry_bytes`.
    entry_bytes: Vec<u8>,
}

impl NativeExecutionFacts {
    /// Freeze query output, checking its readable ordering and exact entry roster.
    /// This is not authority to execute: source correspondence still checks the
    /// results against the independently retained source and registrar roots.
    pub fn seal(
        roots: NativeExecutionRoots,
        main: Arc<ReachableCallableInvocations>,
        entries: Vec<(MachineId, Arc<ReachableCallableInvocations>)>,
    ) -> Result<Self, NativeExecutionFactsError> {
        validate_summary(&main)?;
        if main.roots.binary_search(&roots.entry).is_err() {
            return Err(NativeExecutionFactsError::Invalid(
                "callable main summary omits its entry",
            ));
        }
        if entries.windows(2).any(|rows| rows[0].0 >= rows[1].0)
            || !main
                .roots
                .iter()
                .copied()
                .filter(|entry| *entry != roots.entry)
                .eq(entries.iter().map(|row| row.0))
        {
            return Err(NativeExecutionFactsError::Invalid(
                "callable entry summaries differ from the activated roots",
            ));
        }
        let main_bytes = psi_declaration_encoding::invocations::encode_callable_invocations(&main)
            .map_err(NativeExecutionFactsError::Wire)?;
        let mut entry_byte_offsets = Vec::with_capacity(entries.len() + 1);
        entry_byte_offsets.push(0);
        let mut entry_bytes = Vec::new();
        for (entry, summary) in &entries {
            validate_summary(summary)?;
            if summary.roots.binary_search(entry).is_err() {
                return Err(NativeExecutionFactsError::Invalid(
                    "callable entry summary omits its own entry",
                ));
            }
            let encoded =
                psi_declaration_encoding::invocations::encode_callable_invocations(summary)
                    .map_err(NativeExecutionFactsError::Wire)?;
            entry_bytes.extend_from_slice(&encoded);
            entry_byte_offsets.push(entry_bytes.len());
        }
        let rows = ExecutionRows {
            roots,
            main,
            entries,
            main_bytes,
            entry_byte_offsets,
            entry_bytes,
        };
        let mut digest = DomainDigestEncoder::new(b"");
        encode(&rows, |bytes| digest.raw(bytes));
        Ok(Self {
            rows: Arc::new(rows),
            identity: digest.finish(),
        })
    }

    pub fn roots(&self) -> NativeExecutionRoots {
        self.rows.roots
    }

    pub fn callable_invocations(&self) -> &ReachableCallableInvocations {
        &self.rows.main
    }

    pub fn entry_callable_invocations(&self) -> &[(MachineId, Arc<ReachableCallableInvocations>)] {
        &self.rows.entries
    }

    pub fn callable_invocations_from(
        &self,
        entry: MachineId,
    ) -> Option<&ReachableCallableInvocations> {
        if entry == self.rows.roots.entry {
            return Some(&self.rows.main);
        }
        let position = self
            .rows
            .entries
            .binary_search_by_key(&entry, |row| row.0)
            .ok()?;
        Some(&self.rows.entries[position].1)
    }

    pub const fn identity_bytes(&self) -> [u8; 32] {
        self.identity
    }

    pub fn encode(&self, bytes: &mut Vec<u8>) {
        bytes.reserve(encoded_len(&self.rows));
        encode(&self.rows, |part| bytes.extend_from_slice(part));
    }
}

fn ordered<T: Ord>(rows: &[T]) -> bool {
    rows.windows(2).all(|pair| pair[0] < pair[1])
}

fn is_sorted_subset<T: Ord>(subset: &[T], superset: &[T]) -> bool {
    let mut sup_index = 0usize;
    for item in subset {
        while sup_index < superset.len() && &superset[sup_index] < item {
            sup_index += 1;
        }
        if sup_index >= superset.len() || &superset[sup_index] != item {
            return false;
        }
        sup_index += 1;
    }
    true
}

fn validate_values(values: &CallableValuePossibilities) -> Result<(), NativeExecutionFactsError> {
    if !ordered(&values.descriptors)
        || !ordered(&values.inputs)
        || !ordered(&values.unresolved_ceilings)
    {
        return Err(NativeExecutionFactsError::Invalid(
            "callable value possibilities are unordered or repeated",
        ));
    }
    Ok(())
}

fn validate_summary(
    summary: &ReachableCallableInvocations,
) -> Result<(), NativeExecutionFactsError> {
    if !ordered(&summary.roots)
        || !ordered(&summary.reached_machines)
        || !is_sorted_subset(&summary.roots, &summary.reached_machines)
        || summary.invocations.windows(2).any(|rows| {
            (rows[0].caller, rows[0].invocation.site) >= (rows[1].caller, rows[1].invocation.site)
        })
        || summary.inputs.windows(2).any(|rows| rows[0].0 >= rows[1].0)
    {
        return Err(NativeExecutionFactsError::Invalid(
            "callable summary roots or rows are unordered, missing or repeated",
        ));
    }
    for row in &summary.invocations {
        if summary.reached_machines.binary_search(&row.caller).is_err()
            || !ordered(&row.selected_machines)
        {
            return Err(NativeExecutionFactsError::Invalid(
                "callable invocation has a foreign caller or repeated targets",
            ));
        }
        if let ReachedCallableTarget::Callable(values) = &row.target {
            validate_values(values)?;
        }
    }
    for (_, values) in &summary.inputs {
        validate_values(values)?;
    }
    Ok(())
}

// @Volatile: byte layout is hashed directly into `NativeExecutionFacts::identity` under
// `NATIVE_EXECUTION_FACTS_DOMAIN`; keep `encoded_len` and `encode` in lockstep.
fn encoded_len(rows: &ExecutionRows) -> usize {
    let entries_bytes = rows.entries.len() * (8 + 8) + rows.entry_bytes.len();
    NATIVE_EXECUTION_FACTS_DOMAIN.len()
        + 32
        + 2
        + 32
        + 4
        + 32
        + 40
        + 8
        + 8
        + rows.main_bytes.len()
        + 8
        + entries_bytes
}

fn encode(rows: &ExecutionRows, mut write: impl FnMut(&[u8])) {
    write(NATIVE_EXECUTION_FACTS_DOMAIN);
    write(rows.roots.psi.program_fingerprint.as_bytes());
    write(&rows.roots.psi.vocabulary_marker.get().to_le_bytes());
    write(&rows.roots.optimization_unit.bytes());
    write(&rows.roots.work_schedule.marker().to_le_bytes());
    write(&rows.roots.selection.bytes());
    write(&rows.roots.budget_per_pass.encode());
    write(&rows.roots.entry.get().to_le_bytes());
    write(&(rows.main_bytes.len() as u64).to_le_bytes());
    write(&rows.main_bytes);
    write(&(rows.entries.len() as u64).to_le_bytes());
    for (entry_index, (entry, _)) in rows.entries.iter().enumerate() {
        let byte_start = rows.entry_byte_offsets[entry_index];
        let byte_end = rows.entry_byte_offsets[entry_index + 1];
        let bytes = &rows.entry_bytes[byte_start..byte_end];
        write(&entry.get().to_le_bytes());
        write(&(bytes.len() as u64).to_le_bytes());
        write(bytes);
    }
}

#[cfg(test)]
mod tests;
