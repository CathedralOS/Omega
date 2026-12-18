/*
What a place holds when an operation uses it, answered once for reads, copies
and the initialization judgment by one walk over three things: the stores the
lowered operations make (`log`), the one overlap relation over the segments of
two places (`overlap`), and the lowered graph.

The stores are derived here from the operations and not read from
elaboration's write log, because every goal over a field is stated over the
value its leaf holds: a log that names another value would prove another
goal. The tables' own log, place table and entry content values are checked
against the lowered form before anything is asked of them (`log`).

The walk (`Storage::reaching`). From the point before a use of one scalar
leaf, go back over the graph. The last overlapping store met on a path is the
one that reaches along it. Three things can supply a path:

- a store of the value `v` into exactly the leaf supplies `v`;
- a store into the leaf or a place above it that moves storage whole (a whole
  copy, a record operand of a literal, a record stored into a field) supplies
  what the matching leaf of its source held just before it, and the walk
  continues from there. The exact declared call producing a root supplies
  that leaf's initial logical identity when retained; other overlapping
  stores supply contents without one;
- a path that meets no store before the machine's entry is supplied by the
  place's entry content when its root is a formal ("a valid initialized
  ordinary storage place at entry may supply its exact reaching value
  version", fact_validity.md), and by nothing otherwise.

A local declared without an initializer is one more supplier: a data
local's zero establishment stores a zero constant into each scalar leaf of
the zero value and establishes the first declared case of each sum; a scalar
local's establishment stores its zero constant into its home.

Two judgments read the answer, and so do the goal of a data type's
`requires` clause (`Storage::domain_goal`: what each field the clause names
holds once the owing operation completes) and the clauses a read learns from
its type (`Storage::read_premises`).

The read equation. fact_validity.md: "A primitive read may introduce an
equality between its copied SSA result and an exact reaching stored SSA
value. Every actual predecessor must supply that same value". A read gets
`read == v`, justified by the read operation's own semantics, exactly when
every path supplies the one value `v`. Different values on different paths,
or contents with no value identity, give no equation: the read is still well
formed, it just says nothing. control_flow.md: "A fact from one arm does not
survive the join."

Initialization (`Storage::uses`). Every operation and terminator that reads
storage (a field read, a whole copy, a record operand, a call argument, a
return) gets one verdict: each scalar leaf at or beneath the place it uses
must be supplied with an established value on every path. A path that
supplies nothing is a refusal with reason `Unestablished`. A local declared
without an initializer is zero-constructed (`local-without-initializer`), so
its zeros supply every leaf. Zeroed storage of a gated type is not yet a
value: its declaration opens an invariant window, and a use that observes a
zeroed leaf while it is open is `Unestablished` (`Storage::consumptions`).
dependent_values.md: "If zero satisfies the default domain, the value is
zero-constructible. Otherwise the type is gated: construction or checked
qualification must establish the domain before observation." This is a
structural judgment, not a proposition: it has no obligation row and no
proof_evidence.

Invariant windows (`Storage::consumptions`). The same walk, asked which of
three writes a path meets last: the one that opened the window, a store
that proved the same clause of the same place, or a whole write to the
place. The first leaves it open, the others close it. Each use of storage
that consumes the place's domain and that the window reaches open is a
consumption point, where the clause is stated again over what the place
holds there.

Knowledge names values only. No row here states a proposition about a place,
and `semantic_vocabulary::Proposition`'s structural variants are not used.
*/

use arena::NumericId;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, EdgeId, InvocationSite, MachineId, ObligationId,
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_check_tables::bindings::{PlaceOrigin, PlaceRow, Segment};
use terminal_check_tables::edges::Actual;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, IdTable, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    Block, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
    TerminalMachineResult, Terminator, ValueDeclaration,
};

use crate::graph::Graph;
use crate::{CaseAnswer, StorageUse, refusal};

#[path = "bindings/bindings.rs"]
mod bindings;
mod bitset;
mod establishment;
mod lifecycle;
mod lineage;
#[path = "loans/loans.rs"]
mod loans;
#[path = "log/log.rs"]
mod log;
mod omission;
#[path = "reaching/reaching.rs"]
mod reaching;
mod reads;
mod structure;
mod views;

use reads::read_selectors::{index_literal, index_segment, indexed_place};
use views::Backing;

pub(crate) use bindings::{AtCall, InputPlaces, clause_input};
use bindings::{Held, Observed, extended, position_of};
use bitset::CrossedEntries;
pub(crate) use bitset::{InlineBitset, SumTagMask};
pub(crate) use lineage::overlap;
use lineage::{
    CallWriteAccess, StorageEffect, asked_root, is_shared_view, is_stored_view,
    provider_value_scalar,
};
pub(crate) use lineage::{Lineage, StorageAddresses, StorageBoundaries, lineage};
#[cfg(test)]
pub(crate) use loans::reference_graph;
pub(crate) use loans::reference_graph_with_generic_calls;
pub use loans::{ConflictingLoan, LoanConflict};
pub(crate) use loans::{IndexOracle, IndexRelation};
use log::{Logged, MutationSource, Stored};
use reaching::{
    Asked, BlockObservations, BoundaryDepth, BytePredicateState, EntryFallback, Initialization,
    Observations, ObservedRead, QueryKind, Reached, ReachingKey, Shape, SolvedInitialization,
    Supply, case_selection,
};
pub(crate) use reaching::{Reaching, ReachingPool};
use terminal_semantics::descriptor_results::DescriptorAnalysis;

fn index(raw: u64) -> usize {
    usize::try_from(raw - 1).unwrap_or(usize::MAX)
}

/// The Boolean that names whether one sum place holds one case at a
/// storage boundary (`ValueOrigin::StorageCase`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CaseName {
    place: ExactPlaceId,
    case: StructuralCaseId,
    value: ValueId,
}

/// A payload access whose sum keeps the case it held at a storage boundary:
/// it is sound where each of `names` is proved true at `point` from what is
/// known there (structural_access.md: "Each `Case` step requires the
/// lowered-form checker to establish the selected case"). `requires x in
/// S::C` assumes `C`'s name true at entry, a callee's `ensures` assumes it
/// after the call, and a test or a disjunction over the names decides it on
/// the edges below them.
#[derive(Debug)]
pub(crate) struct CaseGoal {
    pub(crate) at: Construct,
    pub(crate) point: ProgramPoint,
    pub(crate) names: Vec<ValueId>,
}

/// The refusal of a payload access whose case is not established.
pub(crate) fn unproved_payload_case(machine: MachineId, concerns: Construct) -> Refusal {
    refusal(
        RefusalReason::Unestablished,
        machine,
        concerns,
        "cannot prove selected case for payload access: a path to this access does not establish the case",
    )
}

/// The name of `case` of `place` among one boundary's names, which are in
/// place and then case order.
fn case_name(names: &[CaseName], place: ExactPlaceId, case: StructuralCaseId) -> Option<ValueId> {
    names
        .binary_search_by(|name| (name.place, name.case).cmp(&(place, case)))
        .ok()
        .map(|found| names[found].value)
}

/// The names of one sum arrive in increasing value order from `StorageBoundaries::form`.
/// Both the disjunction and every exclusion therefore have canonical operand order.
fn sum_case_premises(names: &[CaseName]) -> impl Iterator<Item = Proposition> {
    let holds = |name: &CaseName, value| {
        Proposition::Equal(
            ScalarTerm::value(name.value, ScalarType::Boolean),
            ScalarTerm::Boolean(value),
        )
    };
    let some = match names {
        [only] => holds(only, true),
        _ => Proposition::Disjunction(names.iter().map(|name| holds(name, true)).collect()),
    };
    let exclusions = (0..names.len()).filter_map(move |chosen| {
        let conclusion = match names {
            [_] => return None,
            [_, _] => holds(&names[1 - chosen], false),
            _ => {
                let others = names[..chosen].iter().chain(&names[chosen + 1..]);
                Proposition::Conjunction(others.map(|name| holds(name, false)).collect())
            }
        };
        Some(Proposition::Implication {
            premise: Box::new(holds(&names[chosen], true)),
            conclusion: Box::new(conclusion),
        })
    });
    std::iter::once(some).chain(exclusions)
}

/// The declaration says which entry binds the snapshot. Joins apply that
/// entry's scope; storage validation independently checks the owner and leaf.
pub(crate) fn content_root_kind(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    place: ExactPlaceId,
) -> Option<StructuralPlaceKind> {
    content_root(lowered, tables, place).map(|root| root.kind)
}

pub(crate) fn content_root<'a>(
    lowered: &'a TerminalMachine,
    tables: &MachineTables,
    place: ExactPlaceId,
) -> Option<&'a terminal_psi::StructuralPlaceDeclaration> {
    lineage(lowered.id, &tables.places, place)
        .ok()
        .and_then(|source| {
            lowered
                .structural_places
                .get(index(source.root.get()))
                .filter(|root| root.id == source.root)
        })
}

/// Whether a `@mutable` input still holds what it held at entry where an
/// entry read is asked for. A shared input always does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntryContents {
    /// Every path to this point reaches the input with no write to it:
    /// the machine's entry, or a call the whole input reaches unchanged.
    Unwritten,
    /// Some path may have written the input, or the point is not traced.
    MaybeWritten,
}

/// One clause of a data type's `requires` on one place of that type: what a
/// `DataDomain` obligation is about.
#[derive(Debug, Clone)]
pub(crate) struct Owner {
    /// Operation-local until `capture_owner` freezes its backing for later
    /// restoration matching and window traversal.
    place: Lineage,
    requirement: terminal_semantics::structural_qualifications::DefaultRequirement,
}

impl PartialEq for Owner {
    fn eq(&self, other: &Self) -> bool {
        self.place == other.place && self.requirement.same_clause(&other.requirement)
    }
}
impl Eq for Owner {}

/// A mutable literal must be complete when released. A temporary used to
/// initialize a destination transfers this responsibility at the named store.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WindowOrigin {
    Mutation,
    RawStorage,
    DeferredRecast,
    MutableLiteral,
    InitializationOperand(OperationId),
}

/// One invariant window: a `DataDomain` clause that the store or zero
/// establishment owing it was not shown to keep. The obligation is the
/// window's identity. dependent_values.md, "Invariant windows": "An
/// invariant window is compiler-derived proof debt, not a source `relax`
/// mode, runtime poison flag, or mutable truth bit."
#[derive(Debug, Clone)]
pub(crate) struct Window {
    pub(crate) obligation: ObligationId,
    /// The store or zero establishment that opened it.
    pub(crate) opened_by: OperationId,
    pub(crate) owner: Owner,
    pub(crate) backing: Backing,
    pub(crate) origin: WindowOrigin,
    /// The stores that proved this clause of this place where they wrote.
    pub(crate) restored: Vec<OperationId>,
}

/// One consumption point that an open window reaches, with the window's
/// clause stated over what its place holds there.
pub(crate) struct Consumption {
    /// The window, by position in the list `consumptions` was given.
    pub(crate) window: usize,
    /// The operation, or for a terminator its edge or block.
    pub(crate) at: Construct,
    /// The point the clause is proved at: before the operation, or on the
    /// edge.
    pub(crate) point: ProgramPoint,
    pub(crate) goal: Checked<Proposition>,
}

/// How an operation or terminator touches the storage it names.
#[derive(Clone, Copy)]
enum Touching<'a> {
    /// The normal cleanup edge releases a root or its remaining fields.
    Retirement,
    /// It passes a whole value on: a whole copy, a record operand, a record
    /// stored into a field, a call's record argument, a return, a transfer
    /// on an edge.
    Whole,
    /// It reads one scalar leaf.
    Leaf,
    /// It tests which case a sum holds.
    Membership,
    /// It dispatches on a sum; the roster is judged with it.
    Dispatch(&'a [terminal_psi::StructuralCaseSuccessorEdge]),
    /// It observes an actual value or case payload whose declaration proves
    /// that no initialized value can inhabit it; no transfer occurs.
    Empty {
        source: PlaceId,
        path: &'a [StructuralPathSegment],
    },
}

struct BackingAccess {
    storage: Backing,
    pointers: Vec<Backing>,
}

struct TouchBackings {
    used: Vec<Backing>,
    relied: Vec<Backing>,
}

/// One operation or terminator that reads storage or names a case payload.
struct Touch<'a> {
    cleanup: Option<(EdgeId, u32)>,
    /// The operation, or for a terminator its edge or block.
    at: Construct,
    block: BlockId,
    /// The point before it, as `Graph::locate` orders points.
    up_to: usize,
    /// The places it reads, whole or by one leaf.
    used: Vec<Lineage>,
    /// Those and the place it stores into.
    named: Vec<Lineage>,
    /// The scalar leaves whose clauses it takes as premises: a read's leaf
    /// (`Storage::read_premises`) or a dispatch's bound payload leaves
    /// (`Storage::payload_premises`). Each relies on the domain of every
    /// place it lies in.
    relied: Vec<Lineage>,
    how: Touching<'a>,
    /// Whether it is a use of storage the initialization and payload
    /// judgments see. A call or exit that names no storage is not one.
    judged: bool,
    /// A call, or a terminator that leaves the machine: it may observe, or
    /// it ends the scope of, every place of this machine, so it consumes
    /// every window open there (`Storage::consumes`).
    releases: bool,
}

/// One payload parameter a dispatch binds (`Storage::bound_payloads`).
struct BoundPayload<'a> {
    edge: EdgeId,
    case: StructuralCaseId,
    /// The arm's block, which declares the parameter.
    target: BlockId,
    /// The payload leaf of the subject it is bound from.
    leaf: Lineage,
    parameter: &'a ValueDeclaration,
}

fn backing_index_selector(
    segment: &Segment,
) -> Option<terminal_semantics::plain_affine::IndexSelector> {
    match segment {
        Segment::FixedIndex(index) => Some(terminal_semantics::plain_affine::IndexSelector::Fixed(
            *index,
        )),
        Segment::RuntimeIndex { selector } => Some(
            terminal_semantics::plain_affine::IndexSelector::Runtime(*selector),
        ),
        _ => None,
    }
}

fn single_inline_regions<'l, 'r>(
    left: &'l Backing,
    right: &'r Backing,
) -> Option<(&'l Lineage, &'r Lineage)> {
    left.single_inline_pair(right)
}

/// One machine's storage as the checker reads it: the stores its operations
/// make, located in the graph, the entry contents, and the lowered
/// declarations that say what lies beneath a place. Derived once per
/// machine; the tables do not change beneath it, because discharge only
/// appends knowledge.
pub(crate) struct Storage<'a> {
    pub(crate) formed: Option<crate::formation::FormedModule<'a>>,
    machine: MachineId,
    lowered: &'a TerminalMachine,
    nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    module: &'a terminal_psi::TerminalModule,
    read_selectors:
        std::cell::OnceCell<terminal_semantics::descriptor_results::TerminalScalarExpressions<'a>>,
    native_write_services: std::cell::OnceCell<[Option<semantic_vocabulary::ServiceId>; 2]>,
    float_meanings: std::cell::OnceCell<
        Result<terminal_semantics::float_meaning_sources::Sources, &'static str>,
    >,
    index_relations: std::cell::OnceCell<terminal_semantics::plain_affine::IndexRelations>,
    types: &'a [StructuralTypeDeclaration],
    /// The same declarations by identity. Path walks read a declaration at
    /// every step, and a scan of the list costs its whole length each time.
    type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    /// Pass-1 precomputed structural layout property bitmasks for O(1) recast
    /// and borrowed-storage checks when supplied by `ModuleAnalyses`.
    pub(crate) layout_properties: Option<&'a terminal_semantics::StructuralLayoutProperties>,
    graph: &'a Graph,
    plan: std::sync::Arc<StoragePlan>,
    arrival_offsets: Vec<u32>,
    arrivals: Vec<structure::arrivals::Arrival>,
}

/// Flat sorted table mapping `(BlockId, PlaceId)` to the last whole-root
/// replacing write position in `StoragePlan::log` (replaces `BTreeMap`).
struct LastRootWrites {
    entries: Vec<((BlockId, PlaceId), usize)>,
}

impl LastRootWrites {
    fn build(log: &[Logged]) -> Self {
        let mut entries: Vec<((BlockId, PlaceId), usize)> = Vec::new();
        for row in log {
            if row.destination.segments.is_empty() && !matches!(row.stored, Stored::Vacated) {
                entries.push(((row.block, row.destination.root), row.position));
            }
        }
        if entries.len() > 1 {
            // Stable sort preserves log order within identical `(block, root)` keys;
            // keeping the last entry yields the maximum write position.
            entries.sort_by_key(|&(key, _)| key);
            let mut write = 0usize;
            for read in 0..entries.len() {
                if read + 1 == entries.len() || entries[read].0 != entries[read + 1].0 {
                    entries[write] = entries[read];
                    write += 1;
                }
            }
            entries.truncate(write);
        }
        Self { entries }
    }

    #[inline]
    fn get(&self, key: &(BlockId, PlaceId)) -> Option<&usize> {
        if self.entries.len() <= 8 {
            self.entries
                .iter()
                .find(|(entry_key, _)| entry_key == key)
                .map(|(_, position)| position)
        } else {
            self.entries
                .binary_search_by_key(key, |&(entry_key, _)| entry_key)
                .ok()
                .map(|index| &self.entries[index].1)
        }
    }
}

/// All indices depend on instructions, places, write frames and layout.
/// Scalar entry requirements and result guarantees can change between phases.
pub(crate) struct StoragePlan {
    field_overlaps: terminal_psi::OverlappingFields,
    boundaries: std::sync::Arc<StorageBoundaries>,
    log: Vec<Logged>,
    /// Captured write selectors whose SSA definitions identify one fixed cell.
    fixed_write_indices: IdTable<ValueId, Option<u64>>,
    /// Per-block write indices grouped by physical root in a flat two-level CSR
    /// so `reaching_writes_rev` indexes by block and root in O(1)/O(log R).
    writes_by_block: log::BlockWriteIndex,
    /// Physical roots that appear in at least one row of `self.log`.
    written_roots: InlineBitset,
    /// Per-block `[begin..end)` ranges in `self.log` for multi-root queries.
    block_log_ranges: Vec<std::ops::Range<usize>>,
    /// Only the completed log can cache the last write to each logical root.
    last_root_writes: Option<std::sync::OnceLock<LastRootWrites>>,
    cleanup_writes: Vec<crate::owned_cleanup::Write>,
    observations: Vec<BlockObservations>,
    default_operations: IdTable<
        OperationId,
        Vec<terminal_semantics::structural_qualifications::DefaultRequirement>,
    >,
}

impl std::ops::Deref for Storage<'_> {
    type Target = StoragePlan;
    fn deref(&self) -> &Self::Target {
        &self.plan
    }
}

#[cfg(test)]
impl std::ops::DerefMut for Storage<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.forming()
    }
}

impl<'a> Storage<'a> {
    /// The control-flow graph these places are laid out over.
    pub(crate) fn graph(&self) -> &'a Graph {
        self.graph
    }

    pub(crate) fn module(&self) -> &'a terminal_psi::TerminalModule {
        self.module
    }

    fn forming(&mut self) -> &mut StoragePlan {
        std::sync::Arc::get_mut(&mut self.plan)
            .expect("only the constructing storage view writes its plan")
    }

    pub(crate) fn for_plan(
        machine: MachineId,
        lowered: &'a TerminalMachine,
        module: &'a terminal_psi::TerminalModule,
        nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
        graph: &'a Graph,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        plan: std::sync::Arc<StoragePlan>,
    ) -> Self {
        let total_params: usize = lowered
            .blocks
            .iter()
            .map(|block| block.structural_parameters.len())
            .sum();
        let (arrival_offsets, arrivals) = if total_params == 0 {
            (Vec::new(), Vec::new())
        } else {
            let mut offsets = Vec::with_capacity(lowered.blocks.len());
            let mut running = 0u32;
            for block in &lowered.blocks {
                offsets.push(running);
                running = running
                    .checked_add(block.structural_parameters.len() as u32)
                    .expect("structural block parameter count exceeds u32");
            }
            let mut flat = Vec::with_capacity(total_params);
            flat.resize_with(total_params, structure::arrivals::Arrival::default);
            (offsets, flat)
        };
        Self {
            machine,
            lowered,
            module,
            nominal_calls,
            graph,
            type_index,
            layout_properties: None,
            plan,
            formed: None,
            types: &module.types.structural_types,
            read_selectors: Default::default(),
            native_write_services: Default::default(),
            float_meanings: Default::default(),
            index_relations: Default::default(),
            arrival_offsets,
            arrivals,
        }
    }

    #[inline]
    pub(in crate::storage::places) fn arrival_slot(
        &self,
        block: BlockId,
        position: usize,
    ) -> &structure::arrivals::Arrival {
        let base = self.arrival_offsets[index(block.get())] as usize;
        &self.arrivals[base + position]
    }

    pub(crate) fn shared_plan(&self) -> std::sync::Arc<StoragePlan> {
        self.plan.clone()
    }

    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn new(
        machine: MachineId,
        lowered: &'a TerminalMachine,
        module: &'a terminal_psi::TerminalModule,
        nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
        graph: &'a Graph,
        tables: &MachineTables,
        value_types: &IdTable<ValueId, ScalarType>,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        references: &mut DescriptorAnalysis<'a>,
    ) -> Checked<Self> {
        let boundaries = StorageBoundaries::form(machine, lowered, tables, graph)?;
        Self::from_boundaries(
            machine,
            lowered,
            module,
            nominal_calls,
            graph,
            tables,
            value_types,
            type_index,
            references,
            boundaries,
        )
    }

    pub(crate) fn from_boundaries(
        machine: MachineId,
        lowered: &'a TerminalMachine,
        module: &'a terminal_psi::TerminalModule,
        nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
        graph: &'a Graph,
        tables: &MachineTables,
        value_types: &IdTable<ValueId, ScalarType>,
        type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
        references: &mut DescriptorAnalysis<'a>,
        boundaries: std::sync::Arc<StorageBoundaries>,
    ) -> Checked<Self> {
        let defaults =
            terminal_semantics::structural_qualifications::DefaultRequirements::with_type_index(
                type_index,
                &module.types.structural_domains,
                lowered,
            )
            .map_err(|error| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    error.detail,
                )
            })?;
        let mut default_operations = IdTable::default();
        for _ in 0..graph.operation_count() {
            default_operations.push(Vec::new());
        }
        for block in &lowered.blocks {
            for (before, operation) in block.operations.iter().enumerate() {
                let before = u32::try_from(before).map_err(|_| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Operation(operation.id),
                        "default restoration position exceeds the descriptor graph",
                    )
                })?;
                let required = defaults
                    .operation(module, operation, (block.id, before), references)
                    .map_err(|error| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine,
                            Construct::Operation(operation.id),
                            error.detail,
                        )
                    })?;
                *default_operations.get_mut(operation.id).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Operation(operation.id),
                        "default restoration has no operation row",
                    )
                })? = required;
            }
        }
        let field_overlaps = terminal_psi::OverlappingFields::from_applications(
            &module.layouts.target_layout_applications,
        )
        .map_err(|reason| {
            refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                reason,
            )
        })?;
        let plan = StoragePlan {
            field_overlaps,
            boundaries,
            log: Vec::new(),
            fixed_write_indices: IdTable::default(),
            writes_by_block: log::BlockWriteIndex::default(),
            written_roots: InlineBitset::new(),
            block_log_ranges: Vec::new(),
            last_root_writes: None,
            cleanup_writes: Vec::new(),
            observations: (0..graph.block_count())
                .map(|_| BlockObservations::default())
                .collect(),
            default_operations,
        };
        let mut storage = Self::for_plan(
            machine,
            lowered,
            module,
            nominal_calls,
            graph,
            type_index,
            std::sync::Arc::new(plan),
        );
        storage.initial_contents_are_declared(references, tables)?;
        storage.forming().log = storage.stores(references, tables, value_types)?;
        let mut cleanup_writes =
            crate::owned_cleanup::writes(module, lowered, type_index, references)?;
        if cleanup_writes.len() > 1
            && !cleanup_writes.is_sorted_by_key(|write| (write.edge, write.action_ordinal))
        {
            cleanup_writes.sort_by_key(|write| (write.edge, write.action_ordinal));
        }
        storage.forming().cleanup_writes = cleanup_writes;
        // All writes have been authenticated against their operations. Keep the
        // writes to original guest addresses for reaching-value queries. Provider
        // scalar cells have no captured guest address, including when lent to a
        // call. Their permission is checked and each read observes fresh contents.
        let relocated = storage
            .log
            .iter()
            .map(|row| {
                let concerns = Construct::Operation(row.operation);
                let before = row
                    .position
                    .checked_sub(1)
                    .ok_or_else(|| storage.foreign(concerns, "a write has no formation point"))?;
                let operation_kind = &storage.operation(row.operation, concerns)?.kind;
                let shared_atomic =
                    matches!(row.stored, Stored::MayChange(MutationSource::SharedAtomic));
                let call_write = (shared_atomic
                    || matches!(
                        row.stored,
                        Stored::Established | Stored::IdentityTransfer(_)
                    ))
                    && (operation_kind.declared_invocation().is_some()
                        || operation_kind.callable_invocation().is_some());
                let atomic_write = shared_atomic
                    || (matches!(row.stored, Stored::Established)
                        && matches!(operation_kind, OperationKind::AtomicAccess { .. }));
                if (call_write || atomic_write || matches!(row.stored, Stored::Value(_)))
                    && let Some(at) = storage.descriptor_position((row.block, before))
                    && matches!(
                        storage.provider_referent(references, &row.destination, at, concerns)?,
                        Some((_, access))
                            if access == StructuralAccess::MutableBorrow
                                || (!atomic_write && access == StructuralAccess::WriteOnlyBorrow)
                                || (atomic_write && access == StructuralAccess::SharedBorrow)
                    )
                    && storage.provider_scalar_contents(&row.destination, concerns, call_write)?
                {
                    return Ok(None);
                }
                let backing =
                    if let Stored::MayChange(MutationSource::NativeAddress((block, cut))) =
                        row.stored
                    {
                        // A scalar write frame identifies the allocation, without
                        // promising a byte offset or a particular access width.
                        storage
                            .backing(references, &row.destination, block, cut as usize, concerns)?
                            .enclosing_allocation()
                    } else if call_write {
                        let Some(backing) = storage.optional_backing(
                            references,
                            &row.destination,
                            row.block,
                            before,
                            concerns,
                            true,
                        )?
                        else {
                            return Ok(None);
                        };
                        backing
                    } else {
                        storage.backing(
                            references,
                            &row.destination,
                            row.block,
                            before,
                            concerns,
                        )?
                    };
                if let Stored::Moved(source) = &row.stored {
                    storage.backing(references, source, row.block, before, concerns)?;
                }
                Ok(Some(backing))
            })
            .collect::<Checked<Vec<_>>>()?;
        storage.forming().log = std::mem::take(&mut storage.forming().log)
            .into_iter()
            .zip(relocated)
            .filter_map(|(mut row, backing)| {
                row.backing = backing?;
                Some(row)
            })
            .collect();
        storage.record_view_writes(references, tables)?;
        storage.record_retained_mutable_loan_writes(references)?;
        storage.index_reaching_writes();
        storage.record_reads(references, tables)?;
        storage.forming().fixed_write_indices =
            storage.resolve_write_indices(references, tables, value_types)?;
        Ok(storage)
    }

    fn validate_float_meaning_source(&self, source: &ScalarTerm) -> Result<(), crate::Unbound> {
        let sources = self
            .float_meanings
            .get_or_init(|| {
                if self.lowered.id != self.machine {
                    return Err("float meaning source owner differs from the checked machine");
                }
                terminal_semantics::float_meaning_sources::Sources::for_machine(self.lowered)
            })
            .as_ref()
            .map_err(|detail| crate::Unbound::Refused(self.foreign(Construct::Machine, detail)))?;
        sources
            .source(source)
            .map(|_| ())
            .map_err(|detail| crate::Unbound::Refused(self.foreign(Construct::Machine, detail)))
    }

    pub(in crate::storage::places) fn cleanup_writes_for_edge(
        &self,
        edge: EdgeId,
    ) -> &[crate::owned_cleanup::Write] {
        if self.cleanup_writes.is_empty() {
            return &[];
        }
        let start = self
            .cleanup_writes
            .partition_point(|write| write.edge < edge);
        if start == self.cleanup_writes.len() || self.cleanup_writes[start].edge != edge {
            return &[];
        }
        let end = start + self.cleanup_writes[start..].partition_point(|write| write.edge == edge);
        &self.cleanup_writes[start..end]
    }

    pub(in crate::storage::places) fn cleanup_writes_for_edge_ordinal(
        &self,
        edge: EdgeId,
        action_ordinal: u32,
    ) -> &[crate::owned_cleanup::Write] {
        let edge_writes = self.cleanup_writes_for_edge(edge);
        if edge_writes.is_empty() {
            return &[];
        }
        let start = edge_writes.partition_point(|write| write.action_ordinal < action_ordinal);
        if start == edge_writes.len() || edge_writes[start].action_ordinal != action_ordinal {
            return &[];
        }
        let end = start
            + edge_writes[start..].partition_point(|write| write.action_ordinal == action_ordinal);
        &edge_writes[start..end]
    }

    pub(in crate::storage::places) fn cleanup_writes_on_edge_up_to(
        &self,
        edge: EdgeId,
        action_ordinal: u32,
        inclusive: bool,
    ) -> &[crate::owned_cleanup::Write] {
        let edge_writes = self.cleanup_writes_for_edge(edge);
        if edge_writes.is_empty() {
            return &[];
        }
        let end = if inclusive {
            edge_writes.partition_point(|write| write.action_ordinal <= action_ordinal)
        } else {
            edge_writes.partition_point(|write| write.action_ordinal < action_ordinal)
        };
        &edge_writes[..end]
    }
}

#[cfg(test)]
mod observation_tests;
