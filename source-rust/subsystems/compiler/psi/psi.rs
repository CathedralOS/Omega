// `Psi` is the top-level in-memory program shared across source publication,
// interpretation, and native lowering. Every declaration family lives in a flat
// table on `Psi` (machines, types, scalars, interfaces, access, execution,
// proofs, layouts) and cross-references other declarations through interned IDs
// stored in `identities` rather than raw strings or nested trees.
//
// `position_by_identity` serves both finished artifacts and half-built modules:
// decoded artifacts guarantee strictly ascending IDs, so `partition_point` finds
// the first matching row in O(log n) while still returning the first duplicate
// if an unchecked table has them; a miss falls back to a linear scan for
// builders that haven't sorted their tables yet.

// Scope boundary: this crate owns only the target-neutral in-memory IR and its
// structural queries. Wire encoding, artifact envelopes, and receiving
// authorization live in separate crates so producers and consumers do not drag
// codec or host-policy code into every IR pass.

//! The portable Psi program shared by source publication, interpretation and native lowering.
//! The wire format, artifact envelope and receiving authorization have separate owners.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub use machines::effect_contracts;

/// A concrete program, its declared boundaries, and the evidence carried in its canonical encoding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Psi {
    /// The instruction and type vocabulary used to interpret these records.
    pub vocabulary_marker: VocabularyMarker,
    /// Interned names and identities used by declarations throughout the program.
    pub identities: TerminalIdentityTable,
    /// The default executable entry, when the publication selects one.
    pub entry: Option<TargetMachineCallable>,
    /// Executable bodies, each containing its blocks, operations and terminators.
    pub machines: Vec<TerminalMachine>,
    /// Structural types, domains, qualifications and quotient declarations.
    pub types: TypeDeclarations,
    /// Scalar applications, folded constants and predicate definitions.
    pub scalars: ScalarDeclarations,
    /// Declared services, calling conventions, providers and boundary demands.
    pub interfaces: ProgramInterfaces,
    /// Access views and the plans that govern loans and their restoration.
    pub access: AccessDeclarations,
    /// Callable declarations, dispatch, suspension and task activation.
    pub execution: ExecutionDeclarations,
    /// Propositions, evidence, proof outputs and checked operation obligations.
    pub proofs: ProgramProofs,
    /// Declared layout applications and their retained target descriptions.
    pub layouts: LayoutDeclarations,
}

pub mod access;
pub mod execution;
pub mod identities;
pub mod interfaces;
pub mod layouts;
pub mod machines;
pub mod proofs;
pub mod scalars;
pub mod types;

mod exports;
pub use exports::*;

pub(crate) fn find_by_identity<Row, Id: Ord + Copy>(
    rows: &[Row],
    id: Id,
    identity: impl Fn(&Row) -> Id,
) -> Option<&Row> {
    position_by_identity(rows, id, identity).map(|position| &rows[position])
}

/// Finds the position of `id` in a declaration table.
///
/// The decoder refuses an artifact unless its machines, structural types and
/// domains are in strictly ascending identity order, so a binary search finds
/// the row. A module that is still being built may be in any order, so a miss
/// falls back to the scan.
pub(crate) fn position_by_identity<Row, Id: Ord + Copy>(
    rows: &[Row],
    id: Id,
    identity: impl Fn(&Row) -> Id,
) -> Option<usize> {
    let first = rows.first()?;
    if identity(first) == id {
        return Some(0);
    }
    if rows.len() == 1 {
        return None;
    }
    // In ascending rows, the first with this identity, as the scan finds
    // it. A binary search may land on any of several duplicates, and a table
    // still being built may hold duplicates until it is checked.
    let position = rows.partition_point(|row| identity(row) < id);
    match rows.get(position) {
        Some(row) if identity(row) == id => Some(position),
        _ => rows.iter().position(|row| identity(row) == id),
    }
}

impl Psi {
    pub fn for_entry(entry: semantic_vocabulary::MachineId) -> Self {
        Self {
            entry: Some(TargetMachineCallable::Machine(entry)),
            ..Self::declarations()
        }
    }

    pub fn declarations() -> Self {
        Self {
            vocabulary_marker: VocabularyMarker::CURRENT,
            identities: Default::default(),
            entry: None,
            machines: Vec::new(),
            types: Default::default(),
            scalars: Default::default(),
            interfaces: Default::default(),
            access: Default::default(),
            execution: Default::default(),
            proofs: Default::default(),
            layouts: Default::default(),
        }
    }

    /// Total operations across every block in the module, summed from existing vector lengths.
    pub fn operation_count(&self) -> u64 {
        self.machines
            .iter()
            .flat_map(|machine| &machine.blocks)
            .map(|block| block.operations.len() as u64)
            .sum()
    }
}

/// Release thread-local proof-node iterative drop scratch on this thread.
pub fn purge_thread_local_scratch() {
    proofs::purge_thread_local_scratch();
}
