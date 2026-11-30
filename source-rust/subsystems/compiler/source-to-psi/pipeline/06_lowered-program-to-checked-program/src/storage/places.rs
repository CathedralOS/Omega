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
certificate.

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

mod alignment;
mod array_extents;
mod arrivals;
mod backing;
use backing::Backing;

mod byte_views;
mod cleanup;
mod contents;
mod goal_observations;
mod leaves;
mod loans;
mod log;
mod read_observations;
mod read_selectors;
mod view_cells;
use read_selectors::{index_literal, index_segment, indexed_place};
mod view_payloads;
mod view_writes;

#[cfg(test)]
pub(crate) use loans::reference_graph;
pub(crate) use loans::reference_graph_with_generic_calls;
pub use loans::{ConflictingLoan, LoanConflict};
use log::{Logged, Stored};
use std::collections::BTreeMap;
use terminal_semantics::descriptor_results::{DescriptorAnalysis, DescriptorCallOrigin};

fn index(raw: u64) -> usize {
    usize::try_from(raw - 1).unwrap_or(usize::MAX)
}

/// A place as its root and the segments from the root down to it. A place
/// the table has not interned (a leaf beneath a place used whole) has a
/// lineage too, which is why the walk works on lineages.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lineage {
    root: PlaceId,
    segments: Vec<Segment>,
}

/// A complete storage-address family, sorted by root and then path.
/// Unknown or empty captured families are refused before this interface.
pub(crate) trait StorageAddresses {
    fn native_storage(&self, _index: usize) -> bool {
        false
    }
    fn address_count(&self) -> usize;
    fn address(&self, index: usize) -> &Lineage;
}

impl StorageAddresses for Lineage {
    fn address_count(&self) -> usize {
        1
    }

    fn address(&self, index: usize) -> &Lineage {
        &std::slice::from_ref(self)[index]
    }
}

/// Descriptor storage and the payload it permits access to are different
/// places. Initializing or replacing a descriptor does not write payload bytes.
enum StorageEffect {
    /// Retain the lender resolved while recording this call's possible write.
    CallWrite {
        place: Lineage,
        backing: Backing,
        may_upgrade: bool,
    },
    NativeWrite(Lineage, Backing),
    Storage(Lineage),
    Payload(Lineage),
}

impl Lineage {
    pub(crate) fn descriptor_location(
        &self,
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation> {
        use terminal_semantics::descriptor_lifetimes::DescriptorLocation;
        DescriptorLocation::captured(self.root, &self.segments)
    }
}

pub(crate) fn lineage(
    machine: MachineId,
    places: &IdTable<ExactPlaceId, PlaceRow>,
    place: ExactPlaceId,
) -> Checked<Lineage> {
    let mut segments = Vec::new();
    let mut at = place;
    for _ in 0..places.len() {
        let row = terminal_check_tables::row(places, at, machine, Construct::Place(at))?;
        match row.origin {
            PlaceOrigin::Root(root) => {
                segments.reverse();
                return Ok(Lineage { root, segments });
            }
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
                at = parent;
            }
        }
    }
    Err(refusal(
        RefusalReason::ForeignIdentity,
        machine,
        Construct::Place(place),
        "a structural place lineage does not reach an owning root",
    ))
}

/// The shared conservative comparison for storage addresses.
///
/// Different roots, record fields and fixed indices are disjoint. A place
/// shares storage with its ancestors and descendants. Variant payloads can
/// overlay, and different runtime selectors alone do not prove disjointness
/// (structural_access.md). The semantic path comparison owns these rules.
///
/// This operation accepts a single lineage or a complete captured-address
/// family, including leaves the place table has not interned.
pub(crate) fn overlap(left: &impl StorageAddresses, right: &impl StorageAddresses) -> bool {
    // The admitted families are complete, nonempty and sorted by root/path.
    // Partition them by common prefixes rather than multiplying arrivals.
    fn partition(
        addresses: &impl StorageAddresses,
        range: std::ops::Range<usize>,
        mut same: impl FnMut(&Lineage, usize) -> bool,
    ) -> usize {
        let mut start = range.start;
        let mut end = range.end;
        while start < end {
            let middle = start + (end - start) / 2;
            if same(addresses.address(middle), middle) {
                start = middle + 1;
            } else {
                end = middle;
            }
        }
        start
    }

    fn paths(
        left: &impl StorageAddresses,
        left_range: std::ops::Range<usize>,
        right: &impl StorageAddresses,
        right_range: std::ops::Range<usize>,
        depth: usize,
    ) -> bool {
        if left_range.len() == 1 && right_range.len() == 1 {
            return terminal_semantics::storage::place_paths::may_overlap(
                &left.address(left_range.start).segments[depth..],
                &right.address(right_range.start).segments[depth..],
            );
        }
        if left_range
            .clone()
            .any(|index| left.address(index).segments.len() == depth)
            || right_range
                .clone()
                .any(|index| right.address(index).segments.len() == depth)
        {
            return true;
        }
        let first = left.address(left_range.start).segments[depth];
        let mut differing = false;
        for segment in left_range
            .clone()
            .map(|index| left.address(index).segments[depth])
            .chain(
                right_range
                    .clone()
                    .map(|index| right.address(index).segments[depth]),
            )
        {
            if segment != first {
                differing = true;
                if terminal_semantics::storage::place_paths::may_overlap(&[first], &[segment]) {
                    return true;
                }
            }
        }
        if !differing {
            return paths(left, left_range, right, right_range, depth + 1);
        }
        let mut left_index = left_range.start;
        let mut right_index = right_range.start;
        while left_index < left_range.end && right_index < right_range.end {
            let a = left.address(left_index).segments[depth];
            let b = right.address(right_index).segments[depth];
            let left_end = partition(left, left_index..left_range.end, |place, _| {
                place.segments[depth] == a
            });
            let right_end = partition(right, right_index..right_range.end, |place, _| {
                place.segments[depth] == b
            });
            match a.cmp(&b) {
                std::cmp::Ordering::Less => left_index = left_end,
                std::cmp::Ordering::Greater => right_index = right_end,
                std::cmp::Ordering::Equal => {
                    if paths(
                        left,
                        left_index..left_end,
                        right,
                        right_index..right_end,
                        depth + 1,
                    ) {
                        return true;
                    }
                    left_index = left_end;
                    right_index = right_end;
                }
            }
        }
        false
    }

    let mut left_index = 0;
    let mut right_index = 0;
    while left_index < left.address_count() && right_index < right.address_count() {
        let a = (
            left.address(left_index).root,
            left.native_storage(left_index),
        );
        let b = (
            right.address(right_index).root,
            right.native_storage(right_index),
        );
        let left_end = partition(left, left_index..left.address_count(), |place, i| {
            (place.root, left.native_storage(i)) == a
        });
        let right_end = partition(right, right_index..right.address_count(), |place, i| {
            (place.root, right.native_storage(i)) == b
        });
        match a.cmp(&b) {
            std::cmp::Ordering::Less => left_index = left_end,
            std::cmp::Ordering::Greater => right_index = right_end,
            std::cmp::Ordering::Equal => {
                if paths(left, left_index..left_end, right, right_index..right_end, 0) {
                    return true;
                }
                left_index = left_end;
                right_index = right_end;
            }
        }
    }
    false
}

/// Whether a field stores a shared byte view, the one view a record holds:
/// structural_access.md, "`StructuralByteViewFieldStore` replaces the
/// descriptor of one shared borrowed-view field"; "Qualified mutable,
/// write-only, and access-unspecified view fields remain unsupported". A
/// predicate-bearing view owes proofs this route does not state yet, so it
/// is not one of these.
///
/// A shared view whose field type carries primitive byte predicates is one
/// too, when the empty view, its zero, satisfies them: a record holding it is
/// then zero-constructible like any other, and each store into the field is
/// judged against the predicates (`Storage::byte_predicate_establishments`). One the
/// empty view does not satisfy would make its owner gated, which this route
/// does not judge.
fn is_stored_view(field_type: &StructuralFieldType) -> bool {
    let shared = |carrier: &terminal_psi::ByteSequenceCarrier| {
        matches!(
            carrier,
            terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            }
        )
    };
    match field_type {
        StructuralFieldType::ByteSequence(carrier) => shared(carrier),
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => shared(carrier) && predicates.holds_for(&[]),
        _ => false,
    }
}

// A shared view is one established descriptor. Its backing is supplied by
// construction or borrowing; checking a whole value does not project elements
// or invent a fixed extent. Mutable views still need their separate custody.
fn is_shared_view(shape: &StructuralTypeShape) -> bool {
    shape.is_shared_readable_byte_view()
        || matches!(
            shape,
            StructuralTypeShape::ElementView {
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                ..
            }
        )
}

fn provider_value_scalar(scalar: ScalarType) -> bool {
    !matches!(scalar, ScalarType::Callable(_))
        && matches!(
            terminal_semantics::reference_storage_byte_width(scalar),
            Some(1..=8)
        )
}

fn asked_root(asked: Asked<'_>) -> PlaceId {
    asked.place().root
}

/// Lowering fixes the snapshot names and control-flow shape before inference
/// can publish contracts. Each proof phase reads the same boundary indices.
pub(crate) struct StorageBoundaries {
    entry: Vec<Option<ValueId>>,
    calls: Vec<Vec<(ExactPlaceId, ValueId)>>,
    entry_cases: Vec<CaseName>,
    call_cases: Vec<Vec<CaseName>>,
    reaching_budget: usize,
}

impl StorageBoundaries {
    pub(crate) fn form(
        machine: MachineId,
        lowered: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
    ) -> Checked<std::sync::Arc<Self>> {
        // First, because every lineage below is read through the place
        // table's parent links.
        log::places_are_interned(machine, tables)?;
        let reaching_budget = lowered
            .blocks
            .iter()
            .map(|block| {
                block.operations.len()
                    + block
                        .terminator
                        .successor_block_arguments()
                        .iter()
                        .map(|arguments| arguments.len())
                        .sum::<usize>()
            })
            .sum::<usize>()
            + 1;
        let mut contents = Self {
            reaching_budget,
            entry: vec![None; tables.places.len()],
            calls: vec![Vec::new(); graph.operation_count()],
            entry_cases: Vec::new(),
            call_cases: vec![Vec::new(); graph.operation_count()],
        };
        let mut previous = None;
        let mut previous_case = None;
        for (value, row) in tables.values.iter() {
            if let ValueOrigin::StorageCase { place, case, after } = row.origin {
                let key = (place, after, case);
                if previous_case.is_some_and(|previous| previous >= key) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "storage case values are not in the order of their places, boundaries and cases",
                    ));
                }
                previous_case = Some(key);
                if index(place.get()) >= tables.places.len() {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "case of a place past the end of this machine",
                    ));
                }
                let name = CaseName { place, case, value };
                match after {
                    None => contents.entry_cases.push(name),
                    Some(call) => contents
                        .call_cases
                        .get_mut(index(call.get()))
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Value(value),
                                "storage case names a call past the end of this machine",
                            )
                        })?
                        .push(name),
                }
                continue;
            }
            let ValueOrigin::StorageContent { place, after } = row.origin else {
                continue;
            };
            let key = (place, after);
            if previous.is_some_and(|previous| previous >= key) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Value(value),
                    "storage content values are not in the order of their leaves and call boundaries",
                ));
            }
            previous = Some(key);
            let entry = contents.entry.get_mut(index(place.get())).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Value(value),
                    "content of a place past the end of this machine",
                )
            })?;
            if let Some(call) = after {
                let returned = contents.calls.get_mut(index(call.get())).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "storage content names a call past the end of this machine",
                    )
                })?;
                returned.push((place, value));
            } else {
                *entry = Some(value);
            }
        }
        Ok(std::sync::Arc::new(contents))
    }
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

/// What one scalar leaf holds on every path to a point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reached {
    /// The complete inline value supplied by this invocation parameter.
    Input(PlaceId),
    /// The structural value of this exact projection of an input, preserved
    /// through transfers into a callee's by-value argument.
    InputProjection(ExactPlaceId),
    /// No real arrival supplies this equation yet. A cycle of copies has
    /// no contents of its own.
    Cycle,
    /// The one value every path supplies.
    Value(ValueId),
    /// An erased scalar field term from `MachineTables::erased_field_terms`.
    ErasedTerm(usize),
    /// An authenticated zero establishment supplies this scalar's zero,
    /// without inventing a scalar identity or structural availability.
    Zero(ScalarType),
    /// An extent defined by this exact reaching descriptor producer.
    Extent(OperationId),
    /// The observed byte predicate has this value on every incoming path.
    BytePredicate(bool),
    /// Asked of a sum: the one case every path establishes it as.
    Case(StructuralCaseId),
    /// Every path rules out the case asked about.
    ExcludedCase,
    /// Every path supplies part of an established value without naming one
    /// scalar identity. The depth counts ancestors the leaf still shares
    /// with that value. A transfer can retain the field's own type evidence
    /// without lending it to a record that now encloses it.
    Established(usize),
    /// Asked of a sum: every path keeps the case it held at one storage
    /// boundary, which is named there per case (`ValueOrigin::StorageCase`):
    /// at entry (`after: None`) or at the normal return of `after`.
    NamedCase {
        place: ExactPlaceId,
        after: Option<OperationId>,
    },
    /// Every path supplies contents, but not one same named value or case.
    Unknown,
    /// Some path supplies nothing: no store reaches the use along it and the
    /// place held nothing at entry.
    Unestablished,
    /// Asked of a window: some path arrives from the write that opened it
    /// with nothing since that closed it.
    Open,
    /// Asked of a window: every path closed it, or never passed its opening
    /// write.
    Closed,
}

impl Reached {
    fn within(self, depth: usize) -> Self {
        match self {
            Self::Established(established) => Self::Established(established.min(depth)),
            reached => reached,
        }
    }

    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Cycle, supply) | (supply, Self::Cycle) => supply,
            (Self::Unestablished, _) | (_, Self::Unestablished) => Self::Unestablished,
            (Self::Open, _) | (_, Self::Open) => Self::Open,
            (Self::Established(left), Self::Established(right)) => {
                Self::Established(left.min(right))
            }
            (left, right) if left == right => left,
            _ => Self::Unknown,
        }
    }

    fn without_identity(self) -> Self {
        match self {
            Self::Cycle | Self::Unestablished => self,
            _ => Self::Unknown,
        }
    }
}

/// A block entry has one fallback value per backing place. Later reads are
/// ordered by their position so a write can invalidate an earlier read.
#[derive(Default)]
struct BlockObservations {
    at_entry: BTreeMap<Lineage, ValueId>,
    reads: BTreeMap<read_selectors::ReadCell, Vec<ObservedRead>>,
}

struct ObservedRead {
    payloads: Vec<Backing>,
    operation: OperationId,
    position: usize,
    value: ValueId,
}

/// Local to one requested byte predicate; declarations provide its dense IDs.
enum BytePredicateState {
    Unseen,
    Visiting,
    Resolved(ScalarTerm),
}

/// A storage trace must retain which block entries it crossed. A descriptor
/// saved on an earlier loop iteration cannot use today's endpoint SSA values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum QueryKind {
    Contents,
    Case(Option<StructuralCaseId>),
}

/// A selected case answers the discriminator query directly, or rules out
/// a different case when the query asks for an exclusion.
fn case_selection(selected: StructuralCaseId, excluded: Option<StructuralCaseId>) -> Reached {
    match excluded {
        None => Reached::Case(selected),
        Some(case) if case != selected => Reached::ExcludedCase,
        Some(_) => Reached::Unknown,
    }
}

/// What reaches one equation: a real store, entry, or case selection, or
/// the result of another equation before a copy or block argument transfer.
/// How many enclosing path segments were established together at a call or
/// invocation boundary on every arriving path.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundaryDepth {
    Cycle,
    Established(usize),
    Local,
}

impl BoundaryDepth {
    fn within(self, limit: usize) -> Self {
        match self {
            Self::Established(depth) => Self::Established(depth.min(limit)),
            other => other,
        }
    }

    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Cycle, supply) | (supply, Self::Cycle) => supply,
            (Self::Established(left), Self::Established(right)) => {
                Self::Established(left.min(right))
            }
            (Self::Local, _) | (_, Self::Local) => Self::Local,
        }
    }
}

#[derive(Clone, Copy)]
enum Supply {
    Direct(Reached),
    Boundary {
        value: ValueId,
        depth: usize,
    },
    Transfer {
        source: usize,
        depth: usize,
        loses_identity: bool,
    },
}

impl Supply {
    fn transfer(source: usize) -> Self {
        Self::Transfer {
            source,
            depth: usize::MAX,
            loses_identity: false,
        }
    }

    fn within(self, limit: usize) -> Self {
        match self {
            Self::Direct(reached) => Self::Direct(reached.within(limit)),
            Self::Boundary { value, depth } => Self::Boundary {
                value,
                depth: depth.min(limit),
            },
            Self::Transfer {
                source,
                depth,
                loses_identity,
            } => Self::Transfer {
                source,
                depth: depth.min(limit),
                loses_identity,
            },
        }
    }

    fn without_identity(self) -> Self {
        match self {
            Self::Direct(reached) => Self::Direct(reached.without_identity()),
            Self::Boundary { .. } => Self::Direct(Reached::Unknown),
            Self::Transfer { source, depth, .. } => Self::Transfer {
                source,
                depth,
                loses_identity: true,
            },
        }
    }
}

#[derive(Clone, Copy)]
struct Transfer {
    destination: usize,
    depth: usize,
    loses_identity: bool,
}

#[derive(Clone, Copy)]
struct EntryFallback {
    upstream: usize,
    destination: usize,
    value: ValueId,
}

struct ReachingEquation {
    seed: Reached,
    seed_boundary: BoundaryDepth,
    direct: Reached,
    boundary: BoundaryDepth,
    transfers: Vec<Transfer>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Observations {
    None,
    BytePredicate(semantic_vocabulary::ByteSequencePredicate),
    WholeInput,
    Boundary,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Initialization {
    NotAsked,
    Leaf,
    Discriminant,
    WholeArray,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ReachingKey {
    point: (BlockId, usize),
    place: Lineage,
    query: QueryKind,
    window: Option<Box<DescriptorCallOrigin>>,
}

pub(crate) struct Reaching {
    keys: BTreeMap<ReachingKey, usize>,
    equations: Vec<ReachingEquation>,
    fallbacks: Vec<EntryFallback>,
    boundary: BoundaryDepth,
    initialization: Initialization,
    observations: Observations,
    /// Only an actual selected dispatch payload may condition type provenance.
    /// Ordinary reads, value equations and initialization leave this absent.
    selected_payload_case: Option<StructuralCaseId>,
    /// A join may forget which case was selected while still observing the
    /// same storage boundary on every arrival.
    use_case_edges: bool,
    remaining: usize,
    crossed_entries: Vec<bool>,
    // Entries whose current selector evaluations justify a reaching store.
    // A later-discovered backedge retires this correspondence too.
    selector_entries: Vec<BlockId>,
    used: Option<ProgramPoint>,
    origin_point: Option<(BlockId, usize)>,
    checking_vacancy_closure: bool,
    #[cfg(test)]
    scanned_rows: usize,
}

impl Reaching {
    fn add_equation(&mut self) -> usize {
        let address = self.equations.len();
        self.equations.push(ReachingEquation {
            seed: Reached::Cycle,
            seed_boundary: BoundaryDepth::Cycle,
            direct: Reached::Cycle,
            boundary: BoundaryDepth::Cycle,
            transfers: Vec::new(),
        });
        address
    }

    fn add_supply(&mut self, destination: usize, supply: Supply) {
        match supply {
            Supply::Direct(reached) => {
                let boundary = match reached {
                    Reached::Cycle => BoundaryDepth::Cycle,
                    Reached::Established(depth)
                        if self.initialization == Initialization::NotAsked =>
                    {
                        BoundaryDepth::Established(depth)
                    }
                    _ => BoundaryDepth::Local,
                };
                let equation = &mut self.equations[destination];
                equation.seed =
                    equation
                        .seed
                        .merge(if self.initialization != Initialization::NotAsked {
                            reached.without_identity()
                        } else {
                            reached
                        });
                equation.seed_boundary = equation.seed_boundary.merge(boundary);
            }
            Supply::Boundary { value, depth } => {
                let equation = &mut self.equations[destination];
                if self.initialization != Initialization::NotAsked {
                    equation.seed = equation.seed.merge(Reached::Unknown);
                    equation.seed_boundary = equation.seed_boundary.merge(BoundaryDepth::Local);
                } else {
                    equation.seed = equation.seed.merge(Reached::Value(value));
                    equation.seed_boundary = equation
                        .seed_boundary
                        .merge(BoundaryDepth::Established(depth));
                }
            }
            Supply::Transfer {
                source,
                depth,
                loses_identity,
            } => {
                self.equations[source].transfers.push(Transfer {
                    destination,
                    depth,
                    loses_identity,
                });
            }
        }
    }

    fn solve(&mut self, root: usize) -> Reached {
        let mut pending = Vec::new();
        let mut queued = vec![false; self.equations.len()];
        for (address, row) in self.equations.iter_mut().enumerate() {
            row.direct = row.seed;
            row.boundary = row.seed_boundary;
            if row.direct != Reached::Cycle || row.boundary != BoundaryDepth::Cycle {
                queued[address] = true;
                pending.push(address);
            }
        }
        // Copies have no independent contents. Propagate real arrivals until
        // every equation agrees with its predecessors. A cycle with no real
        // supply remains empty, including one with projected copies.
        while let Some(source) = pending.pop() {
            queued[source] = false;
            let previous = self.equations[source].direct;
            let previous_boundary = self.equations[source].boundary;
            for position in 0..self.equations[source].transfers.len() {
                let transfer = self.equations[source].transfers[position];
                let (reached, boundary) = if transfer.loses_identity {
                    (previous.without_identity(), BoundaryDepth::Local)
                } else {
                    (
                        previous.within(transfer.depth),
                        previous_boundary.within(transfer.depth),
                    )
                };
                let destination = &mut self.equations[transfer.destination];
                let merged = destination.direct.merge(reached);
                let merged_boundary = destination.boundary.merge(boundary);
                if merged != destination.direct || merged_boundary != destination.boundary {
                    destination.direct = merged;
                    destination.boundary = merged_boundary;
                    if !std::mem::replace(&mut queued[transfer.destination], true) {
                        pending.push(transfer.destination);
                    }
                }
            }
        }
        self.equations[root].direct
    }
}

/// What a place is, by the lowered form's own declarations.
enum Shape<'a> {
    Scalar(ScalarType),
    Atomic(semantic_vocabulary::AtomicCellType),
    Typed(StructuralTypeId),
    /// A shared byte view stored in a field: the descriptor is the field's
    /// own contents, with no structural type of its own (structural_access.md,
    /// `StructuralByteViewFieldStore`). It is one leaf, as a view held whole
    /// is (`leaves_of`), and nothing lies beneath it.
    View,
    /// The payload namespace of one case of a sum: a `Case` segment, which
    /// holds no storage of its own and is followed by a payload field.
    Payload(&'a StructuralCaseDeclaration),
}

/// What the walk is asked about a place.
#[derive(Clone, Copy)]
enum Asked<'q> {
    /// What this scalar leaf, or this sum's discriminator, holds.
    Contents(&'q Lineage),
    /// The selected case, or whether the given case is excluded.
    Case(&'q Lineage, Option<StructuralCaseId>),
    /// Whether the invariant window that the operation `by` opened on
    /// `place` is still open: dependent_values.md, "Otherwise the write
    /// opens a window on the place ... The domain must be proved again at
    /// the next consumption point". `restored` are the stores that proved
    /// the window's clause of that place where they wrote
    /// (data_and_literals.md: "Construction and every restoring write prove
    /// the owning default-domain clauses.").
    Window {
        /// The backing captured when the window opened, independent of the
        /// descriptor names that may later be moved, rebound or retired.
        backing: &'q Backing,
        by: OperationId,
        restored: &'q [OperationId],
    },
}

impl<'q> Asked<'q> {
    fn place(self) -> &'q Lineage {
        match self {
            Self::Contents(place) | Self::Case(place, _) => place,
            Self::Window { backing, .. } => &backing.place,
        }
    }

    fn at<'p>(self, place: &'p Lineage) -> Asked<'p>
    where
        'q: 'p,
    {
        match self {
            Self::Contents(_) => Asked::Contents(place),
            Self::Case(_, excluded) => Asked::Case(place, excluded),
            Self::Window {
                backing,
                by,
                restored,
            } => Asked::Window {
                backing,
                by,
                restored,
            },
        }
    }

    /// A write beneath the sum changes its payload without replacing its tag.
    fn observed_storage(self, initialization: Initialization) -> Self {
        match (self, initialization) {
            (Self::Contents(sum), Initialization::Discriminant) => Self::Case(sum, None),
            _ => self,
        }
    }

    /// Whether a logged row ends a path of the walk. For contents, any
    /// write to an overlapping place. For a case, any write that may
    /// overlap the sum except one beneath it: a write to the sum or to a
    /// place above it (structural_access.md: "A write to the sum or any
    /// prefix retires these facts"), and a write that may reach it through
    /// another path, such as a store to `items[j]` while the case of
    /// `items[0]` is known (a store crossing a runtime element "overlaps
    /// every element of that array"). A store beneath the sum changes a
    /// payload and not the case. Both questions use the one `overlap`
    /// relation, so a refinement of it reaches case facts too. For a window, the write that opened it, a
    /// write that replaces the place whole (to it or to a place above it:
    /// the new contents arrived as an established value) and a restoring
    /// store; any other store beneath the place only changes the contents
    /// of a window that stays open.
    fn ended_by(self, watched: &Backing, row: &Logged, crossed: &[bool]) -> bool {
        if matches!(row.stored, Stored::ViewPayload) {
            let view = &row.backing.place;
            return watched.possible_regions().any(|place| {
                overlap(view, place)
                    && matches!(
                        place.segments.get(view.segments.len()),
                        Some(Segment::FixedIndex(_) | Segment::RuntimeIndex { .. })
                    )
            });
        }
        if let Stored::UnknownPayloadWrite {
            receiving,
            contents,
        } = &row.stored
        {
            debug_assert_eq!(contents.location.root, row.destination.root);
            // The ordinary call row establishes the receiving subtree. Other
            // possible aliases still lose facts through this pending effect.
            return !receiving.definitely_contains(watched)
                && !receiving.current_subject_contains(watched, crossed)
                && overlap(&row.backing, watched);
        }
        if !overlap(&row.backing, watched) {
            return false;
        }
        match self {
            Self::Contents(_) => true,
            Self::Case(..) => {
                !watched.strictly_contains(&row.backing)
                    && !watched.current_subject_strictly_contains(&row.backing, crossed)
            }
            Self::Window { by, restored, .. } => {
                row.operation == by
                    || row.backing.definitely_contains(watched)
                    || row.backing.current_subject_contains(watched, crossed)
                    || restored.contains(&row.operation)
                        && (watched.definitely_contains(&row.backing)
                            || watched.current_subject_contains(&row.backing, crossed))
            }
        }
    }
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

pub(crate) struct CapturedOwner {
    pub(crate) owner: Owner,
    pub(crate) backing: Backing,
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
    /// Opened by a zero establishment: the storage was zeroed and no valid
    /// value exists yet (dependent_values.md: "initial target-establishment
    /// debt before a valid target value exists"). Otherwise a store broke
    /// the domain of a value that was established.
    pub(crate) initial: bool,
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
    graph: &'a Graph,
    plan: std::sync::Arc<StoragePlan>,
    arrivals: Vec<Vec<arrivals::Arrival>>,
}

/// All indices depend on instructions, places, write frames and layout.
/// Scalar entry requirements and result guarantees can change between phases.
pub(crate) struct StoragePlan {
    boundaries: std::sync::Arc<StorageBoundaries>,
    log: Vec<Logged>,
    /// Captured write selectors whose SSA definitions identify one fixed cell.
    fixed_write_indices: IdTable<ValueId, Option<u64>>,
    /// Per-block write indices grouped by physical root (sorted by `PlaceId`
    /// within each block) so `reaching_writes_rev` indexes by block in O(1).
    writes_by_block: Vec<Vec<(PlaceId, Vec<usize>)>>,
    /// Per-block `[begin..end)` ranges in `self.log` for multi-root queries.
    block_log_ranges: Vec<std::ops::Range<usize>>,
    cleanup_writes: Vec<crate::owned_cleanup::Write>,
    observations: Vec<BlockObservations>,
    default_operations: IdTable<
        OperationId,
        Vec<terminal_semantics::structural_qualifications::DefaultRequirement>,
    >,
    /// The first operation that changes part of a value carrying a routed
    /// domain in a machine none of that domain's routes names.
    routed_write: Option<(OperationId, semantic_vocabulary::StructuralDomainId)>,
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
        Self {
            machine,
            lowered,
            module,
            nominal_calls,
            graph,
            type_index,
            plan,
            formed: None,
            types: &module.types.structural_types,
            read_selectors: Default::default(),
            native_write_services: Default::default(),
            float_meanings: Default::default(),
            index_relations: Default::default(),
            arrivals: lowered
                .blocks
                .iter()
                .map(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .map(|_| arrivals::Arrival::default())
                        .collect()
                })
                .collect(),
        }
    }

    pub(crate) fn shared_plan(&self) -> std::sync::Arc<StoragePlan> {
        self.plan.clone()
    }

    /// A write that would keep a routed domain on a value it changes, in a
    /// machine that may not establish that domain. The caller refuses the
    /// machine; this model only finds the operation and the domain.
    pub(crate) fn unauthorized_routed_write(
        &self,
    ) -> Option<(OperationId, semantic_vocabulary::StructuralDomainId)> {
        self.routed_write
    }

    #[cfg(any(test, feature = "test-support"))]
    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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
        let defaults = terminal_semantics::structural_qualifications::DefaultRequirements::new(
            &module.types.structural_types,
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
        let mut routed_write = None;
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
                if routed_write.is_none() {
                    routed_write = defaults
                        .unauthorized_routed_write(
                            module,
                            operation,
                            (block.id, before),
                            references,
                        )
                        .map_err(|error| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Operation(operation.id),
                                error.detail,
                            )
                        })?
                        .map(|owner| (operation.id, owner.domain));
                }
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
        let plan = StoragePlan {
            boundaries,
            log: Vec::new(),
            fixed_write_indices: IdTable::default(),
            writes_by_block: Vec::new(),
            block_log_ranges: Vec::new(),
            cleanup_writes: Vec::new(),
            observations: (0..graph.block_count())
                .map(|_| BlockObservations::default())
                .collect(),
            default_operations,
            routed_write,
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
        storage.forming().cleanup_writes =
            crate::owned_cleanup::writes(module, lowered, references)?;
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
                let call_write = matches!(row.stored, Stored::Established)
                    && (operation_kind.declared_invocation().is_some()
                        || operation_kind.callable_invocation().is_some());
                let atomic_write = matches!(row.stored, Stored::Established)
                    && matches!(operation_kind, OperationKind::AtomicAccess { .. });
                if (call_write || atomic_write || matches!(row.stored, Stored::Value(_)))
                    && let Some(at) = storage.descriptor_position((row.block, before))
                    && matches!(
                        storage.provider_referent(references, &row.destination, at, concerns)?,
                        Some((_, access))
                            if access == StructuralAccess::MutableBorrow
                                || (atomic_write && access == StructuralAccess::SharedBorrow)
                    )
                    && storage.provider_scalar_contents(&row.destination, concerns, call_write)?
                {
                    return Ok(None);
                }
                let backing = if let Stored::MayChange {
                    exposed_at: Some((block, cut)),
                } = row.stored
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
                    storage.backing(references, &row.destination, row.block, before, concerns)?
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
            .map_err(|detail| crate::Unbound::Unsupported(detail))?;
        sources
            .source(source)
            .map(|_| ())
            .map_err(crate::Unbound::Unsupported)
    }

    /// Whether `operation` writes into storage that already holds a value: a
    /// scalar field store or a replacement of a field. A construction and a
    /// zero establishment make a value; they do not write into one.
    /// A call that borrows a place exclusively writes into the value above
    /// that place the same way.
    pub(crate) fn store(&self, operation: OperationId) -> Checked<bool> {
        let kind = &self
            .operation(operation, Construct::Operation(operation))?
            .kind;
        Ok(terminal_semantics::structural_qualifications::operation_writes_default_storage(kind))
    }

    pub(crate) fn zero_establishment(&self, operation: OperationId) -> Checked<bool> {
        Ok(matches!(
            self.operation(operation, Construct::Operation(operation))?
                .kind,
            OperationKind::EstablishZeroedStructural {}
        ))
    }

    /// The `requires` clauses a structural type's declaration states, in
    /// authored order. These are the goals of every `DataDomain` obligation,
    /// read from the module itself rather than from a table beside it.
    fn clauses_of(
        &self,
        structural_type: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<&'a [Proposition]> {
        Ok(self
            .declaration(structural_type, concerns)?
            .requires
            .as_slice())
    }

    /// The `requires` clauses of a declared structural type, or `None` when
    /// the module declares no such type.
    fn declared_requires(&self, structural_type: StructuralTypeId) -> Option<&'a [Proposition]> {
        self.types
            .get(index(structural_type.get()))
            .filter(|declaration| declaration.id == structural_type)
            .map(|declaration| declaration.requires.as_slice())
    }

    /// The first declared case of the sum a zero value holds at `beneath`
    /// its root, when `beneath` is a path of the zero value: every case it
    /// passes through is the first declared case of its sum.
    /// data_and_literals.md: "The ordinary zero representation of a sum
    /// selects the first declared case and a recursively zeroed payload."
    fn zero_case(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<StructuralCaseId>> {
        let first = |storage: &Self, length: usize| -> Checked<Option<StructuralCaseId>> {
            let prefix = Lineage {
                root,
                segments: beneath[..length].to_vec(),
            };
            let Shape::Typed(sum) = storage.shape(&prefix, concerns)? else {
                return Ok(None);
            };
            Ok(match &storage.declaration(sum, concerns)?.shape {
                StructuralTypeShape::Sum { cases } => cases.first().map(|case| case.id),
                _ => None,
            })
        };
        for (length, segment) in beneath.iter().enumerate() {
            if let Segment::Case(case) = segment
                && first(self, length)? != Some(*case)
            {
                return Ok(None);
            }
        }
        first(self, beneath.len())
    }

    /// Only runtime scalar storage is zero. Extents, reference crossings and
    /// representation views have their own meanings, even when shape() gives
    /// them a scalar type. Every sum prefix must select its zero case.
    fn zero_scalar(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<ScalarType>> {
        let shape = self.shape_with(root, beneath, concerns, |at, segment| {
            Ok(match (at, segment) {
                (_, Segment::Field(_)) => true,
                (Shape::Typed(owner), Segment::Case(case)) => {
                    matches!(&self.declaration(*owner, concerns)?.shape,
                        StructuralTypeShape::Sum { cases } if cases.first().is_some_and(|first| first.id == *case))
                }
                (Shape::Typed(owner), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }) => {
                    matches!(self.declaration(*owner, concerns)?.shape, StructuralTypeShape::FixedArray { .. })
                }
                _ => false,
            })
        })?;
        Ok(match shape {
            Some(Shape::Scalar(scalar_type)) if !matches!(scalar_type, ScalarType::Callable(_)) => {
                Some(scalar_type)
            }
            _ => None,
        })
    }

    /// Translate only an already established scalar result. This supplies
    /// literal facts, never a made-up ValueId for custody or backing queries.
    fn reached_scalar_term(
        &self,
        tables: &MachineTables,
        reached: Reached,
        concerns: Construct,
    ) -> Checked<Option<(ScalarTerm, ScalarType)>> {
        Ok(match reached {
            Reached::Value(value) => {
                let scalar_type = tables
                    .values
                    .checked(value, self.machine, concerns)?
                    .scalar_type;
                Some((ScalarTerm::value(value, scalar_type), scalar_type))
            }
            Reached::ErasedTerm(index) => {
                let term = tables
                    .erased_field_terms
                    .get(index)
                    .ok_or_else(|| self.foreign(concerns, "erased field term out of range"))?
                    .term
                    .clone();
                let scalar_type = term.scalar_type();
                Some((term, scalar_type))
            }
            Reached::Zero(scalar_type) => {
                let term = match scalar_type {
                    ScalarType::Boolean => ScalarTerm::Boolean(false),
                    ScalarType::Integer(integer) => ScalarTerm::Integer {
                        scalar_type: integer,
                        value: semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                            .map_err(|_| self.foreign(concerns, "zero has no integer carrier"))?,
                    },
                    ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatLiteral(match format {
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                            semantic_vocabulary::IeeeFloatValue::Binary32(0)
                        }
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                            semantic_vocabulary::IeeeFloatValue::Binary64(0)
                        }
                    }),
                    ScalarType::Callable(_) => return Ok(None),
                };
                Some((term, scalar_type))
            }
            _ => None,
        })
    }

    /// Checks that every operation's owed clauses each have exactly one
    /// `DataDomain` row: a clause no row names would be dropped in silence.
    pub(crate) fn owed_are_minted(&self, tables: &MachineTables) -> Checked<()> {
        let mut data_domain: Vec<(OperationId, ObligationId, u32)> = tables
            .obligations
            .iter()
            .filter_map(|(id, row)| match row.kind {
                ObligationKind::DataDomain { operation, clause } => Some((operation, id, clause)),
                _ => None,
            })
            .collect();
        data_domain.sort_unstable_by_key(|&(operation, id, _)| (operation, id));
        let mut named = Vec::new();
        for block in &self.lowered.blocks {
            for operation in &block.operations {
                let concerns = Construct::Operation(operation.id);
                let owed = self
                    .default_operations
                    .get(operation.id)
                    .ok_or_else(|| {
                        self.foreign(concerns, "default restoration has no operation row")
                    })?
                    .len();
                named.clear();
                named.resize(owed, false);
                let start = data_domain.partition_point(|&(owner, _, _)| owner < operation.id);
                let end = start
                    + data_domain[start..].partition_point(|&(owner, _, _)| owner == operation.id);
                for &(_, _, clause) in &data_domain[start..end] {
                    let slot = usize::try_from(clause)
                        .ok()
                        .and_then(|clause| named.get_mut(clause))
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "a data requires obligation names no owed clause",
                            )
                        })?;
                    if std::mem::replace(slot, true) {
                        return Err(
                            self.foreign(concerns, "two obligations name one data requires clause")
                        );
                    }
                }
                if named.contains(&false) {
                    return Err(self.foreign(
                        concerns,
                        "an operation owes a data requires clause no obligation names",
                    ));
                }
            }
        }
        Ok(())
    }

    /// The read of an input's cell stated over that input as it arrived:
    /// `items[i]` for the cell `i` of a formal `items: @[u64; 2]`.
    /// The machine cannot write through a shared loan, so the cell holds its
    /// entry contents throughout the body, and a clause may name it even if
    /// no operation captures its index. A cell of a `@mutable` input holds
    /// its entry contents too wherever no write has reached the input
    /// (`EntryContents::Unwritten`): a forwarder that only passes the loan
    /// on reads at the call what its own entry clause named. `actual` is
    /// the input itself or a static or selected path below it; `path`
    /// continues from there.
    pub(crate) fn entry_read(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
        contents: EntryContents,
    ) -> Option<ScalarTerm> {
        use semantic_vocabulary::ScalarReadProjection as Projection;
        let input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.lowered.structural_parameters,
            actual.root,
        )?;
        let shared_view = self
            .declaration(input.structural_type, Construct::Machine)
            .ok()
            .is_some_and(|declared| {
                matches!(
                    declared.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }
                    ) | StructuralTypeShape::ElementView {
                        access: Some(StructuralAccess::SharedBorrow),
                        ..
                    }
                )
            });
        let held = match input.access {
            StructuralAccess::SharedBorrow => true,
            StructuralAccess::Owned if shared_view && !self.storage_ever_written(actual.root) => {
                true
            }
            StructuralAccess::MutableBorrow => contents == EntryContents::Unwritten,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => false,
        };
        if !held || path.contains(&Projection::Extent) {
            return None;
        }
        let mut rebased = Vec::with_capacity(actual.segments.len() + path.len());
        for segment in &actual.segments {
            rebased.push(match *segment {
                Segment::Field(field) => {
                    Projection::from(CanonicalStructuralPathSegment::Field(field))
                }
                Segment::Case(case) => Projection::from(CanonicalStructuralPathSegment::Case(case)),
                Segment::FixedIndex(index) => {
                    Projection::from(CanonicalStructuralPathSegment::FixedIndex(index))
                }
                Segment::RuntimeIndex { selector } => Projection::Index(Box::new(
                    ScalarTerm::value(selector, tables.values.get(selector)?.scalar_type),
                )),
                _ => return None,
            });
        }
        rebased.extend_from_slice(path);
        let mut runtime_extents = Vec::new();
        let mut exclusive_crossing = false;
        let mut frozen_from = usize::MAX;
        let actual_type = terminal_semantics::structural_read_type_with_crossings(
            self.types.iter(),
            input.structural_type,
            &rebased,
            |position, extent| {
                if extent.is_none() {
                    runtime_extents.push(position);
                }
            },
            |position, access| {
                if access == StructuralAccess::SharedBorrow {
                    frozen_from = frozen_from.min(position);
                } else {
                    exclusive_crossing = true;
                }
            },
        )?;
        let shared_input = input.access == StructuralAccess::SharedBorrow
            || (shared_view && !self.storage_ever_written(actual.root));
        // A referent behind an exclusive stored reference may be written
        // through that reference without writing the input's own storage,
        // so it holds its entry contents only behind a shared input loan.
        if exclusive_crossing && !shared_input {
            return None;
        }
        // Storage of a runtime extent, such as a slice's elements, is named
        // here behind a shared loan. Behind a `@mutable` one, a callee lent
        // the view may write its elements without writing the descriptor
        // this input holds, so `held` cannot vouch for them: they are named
        // only when no write anywhere in the machine may reach the input's
        // storage, directly or through any captured backing.
        // Past a shared stored reference, the referent is held by that
        // reference's own loan: neither the body nor a callee can write it
        // while the carrier stands, so only the carrier's storage, before
        // that crossing, needs the input's stability. Whether the element
        // exists is the clause's own formation obligation, not something
        // this name asserts.
        let stable = shared_input
            || runtime_extents
                .iter()
                .all(|position| *position > frozen_from)
            || !self.storage_ever_written(actual.root);
        if actual_type != ty || !stable {
            return None;
        }
        ScalarTerm::structural_read(actual.root, rebased, ty).ok()
    }

    /// Whether any logged write in this machine, a call's write through a
    /// lent view included, may reach storage of `root`: its destination or
    /// any address its backing may select.
    fn storage_ever_written(&self, root: PlaceId) -> bool {
        self.writes_reaching_root(root).next().is_some()
    }

    fn writes_reaching_root(&self, root: PlaceId) -> impl Iterator<Item = &Logged> {
        self.log.iter().filter(move |row| {
            row.destination.root == root
                || row.backing.place.root == root
                || row
                    .backing
                    .possible_regions()
                    .any(|region| region.root == root)
        })
    }

    /// A readable reborrow observes the same cells through the descriptor's
    /// canonical or access-qualified presentation. The invocation establishes
    /// its permission separately from this comparison of read projections.
    fn reads_as_lent_view(&self, actual: StructuralTypeId, formal: StructuralTypeId) -> bool {
        terminal_semantics::descriptor_reborrow_matches(
            self.types.iter(),
            actual,
            StructuralAccess::SharedBorrow,
            Some(StructuralAccess::SharedBorrow),
            formal,
            StructuralAccess::SharedBorrow,
        )
    }

    /// The names of this machine's own entry clause: a scalar formal is its
    /// value, and a field of a record formal is the value that field held
    /// at entry. fact_validity.md: "a valid initialized ordinary storage
    /// place at entry may supply its exact reaching value version; it need
    /// not have a store inside the current body."
    pub(crate) fn at_entry<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
    ) -> AtEntry<'s, 'a> {
        AtEntry {
            storage: self,
            references,
            tables,
            over_shared_inputs: false,
        }
    }

    /// The same names as `at_entry`, except that a cell of a shared input is
    /// read over that input (`entry_read`) even when an operation
    /// captured it. A clause over `items[index]` is then stated in the form a
    /// call gives a cell it selects with another value: the caller's
    /// `requires items[index] == 7` and a call's route `items[selected] == 0`
    /// name the same storage term, and an equality `selected == index`
    /// relates them.
    pub(crate) fn at_entry_over_shared_inputs<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
    ) -> AtEntry<'s, 'a> {
        AtEntry {
            over_shared_inputs: true,
            ..self.at_entry(references, tables)
        }
    }

    /// The names of a callee's entry clause at one call: a scalar formal is
    /// the scalar actual in its lane, and a field of a record formal is
    /// the one value that field of the record actual holds on every path
    /// to the call. state_contracts.md: "Entry obligations established at
    /// every invocation under exact actual-argument substitution."
    pub(crate) fn at_call<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        actuals: &[Actual],
        (callee_formals, extent_owner): (
            &'s [terminal_psi::StructuralParameterDeclaration],
            Option<MachineId>,
        ),
        site: InvocationSite,
        concerns: Construct,
    ) -> Checked<AtCall<'s, 'a>> {
        let (block, before) = match site {
            InvocationSite::Operation(operation) => {
                let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
                let before = after
                    .checked_sub(1)
                    .ok_or_else(|| self.foreign(concerns, "a call has no point before it"))?;
                (block, before)
            }
            InvocationSite::Cleanup { .. } => {
                return Err(self.unsupported(
                    concerns,
                    "cleanup call requires its exact owner-prestate adapter",
                ));
            }
            InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge) => {
                let (block, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
                (block, self.block(block)?.operations.len())
            }
        };
        let mut places = Vec::new();
        for actual in actuals {
            if let Actual::Place(place) = actual {
                places.push(lineage(self.machine, &tables.places, *place)?);
            }
        }
        Ok(AtCall {
            storage: self,
            references,
            tables,
            scalars: crate::scalar_actuals(actuals),
            places,
            callee_formals,
            extent_owner,
            block,
            up_to: before,
            concerns,
        })
    }

    /// A logical application's clause where its edge leaves. Formal `i`
    /// is the application's `i`th subject. A subject that is a field of one
    /// of this machine's record formals is the one value that field holds
    /// on every path to the edge, as a call's record actual is read
    /// (`at_call`); only the subjects the clause names are read.
    pub(crate) fn theorem_clause(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        edge: EdgeId,
        subjects: &[ScalarTerm],
        sums: &[(PlaceId, PlaceId)],
        clause: &Proposition,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let formals = &self.lowered.structural_parameters;
        let (block, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
        let mut bindings = TheoremSubjects {
            subjects,
            sums,
            held: AtCall {
                storage: self,
                references,
                tables,
                scalars: Vec::new(),
                places: formals
                    .iter()
                    .map(|formal| Lineage {
                        root: formal.place,
                        segments: Vec::new(),
                    })
                    .collect(),
                callee_formals: formals,
                extent_owner: None,
                block,
                up_to: self.block(block)?.operations.len(),
                concerns,
            },
        };
        crate::substitute_goal(clause, &mut bindings)
            .map_err(|unbound| unbound.refusal(self.machine, concerns))
    }

    pub(crate) fn arrival(
        &self,
        edge: EdgeId,
        concerns: Construct,
    ) -> Checked<(BlockId, &'a [ValueId], &'a [StructuralArgument])> {
        let (source, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
        let block = self.block(source)?;
        match &block.terminator {
            Terminator::Jump {
                edge: found,
                target,
                arguments,
                structural_arguments,
                ..
            } if *found == edge => Ok((*target, arguments, structural_arguments)),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                let successor = [when_true, when_false]
                    .into_iter()
                    .find(|successor| successor.edge == edge)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "arrival edge is absent from its source terminator",
                        )
                    })?;
                Ok((
                    successor.target,
                    &successor.arguments,
                    &successor.structural_arguments,
                ))
            }
            _ => Err(self.foreign(concerns, "arrival has no runtime argument telescope")),
        }
    }

    pub(crate) fn at_join<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        formals: &'s [terminal_psi::StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        renaming: &'s [(ValueId, ValueId)],
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<AtJoin<'s, 'a>> {
        if formals.len() != arguments.len() {
            return Err(self.foreign(concerns, "join structural arguments differ from its header"));
        }
        let (block, up_to) = self.graph.locate(point)?;
        let places = arguments
            .iter()
            .map(|argument| self.argument(argument, concerns))
            .collect::<Checked<Vec<_>>>()?;
        Ok(AtJoin {
            inputs: AtCall {
                storage: self,
                references,
                tables,
                scalars: Vec::new(),
                places,
                callee_formals: formals,
                extent_owner: None,
                block,
                up_to,
                concerns,
            },
            renaming,
        })
    }

    /// A normal call guarantee observes the actual returned root after its
    /// producer. Owned input names keep their before-call values; borrowed
    /// reads keep the captured actual place and observe it after this call.
    pub(crate) fn after_call<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        actuals: &[Actual],
        call: &crate::call_contracts::Invocation<'s>,
        site: OperationId,
        concerns: Construct,
    ) -> Checked<Returned<'s, 'a, AtCall<'s, 'a>>> {
        let inputs = self.at_call(
            references,
            tables,
            actuals,
            call.structural_inputs(),
            InvocationSite::Operation(site),
            concerns,
        )?;
        let result = call.contract.result;
        let operation = self.operation(site, concerns)?;
        use crate::call_contracts::ResultFormal;
        let (structural, scalar) = match (result, &operation.result) {
            (ResultFormal::Unit, terminal_psi::OperationResult::Unit) => (None, None),
            (ResultFormal::Scalar(formal), terminal_psi::OperationResult::Scalar(actual)) => {
                (None, Some((formal, actual.id)))
            }
            (
                ResultFormal::Structural(formal, ty),
                terminal_psi::OperationResult::Structural(actual),
            ) if ty == actual.structural_type => (
                Some((
                    formal,
                    Lineage {
                        root: actual.place,
                        segments: Vec::new(),
                    },
                )),
                None,
            ),
            _ => return Err(self.foreign(concerns, "call result differs from its public contract")),
        };
        Ok(Returned {
            inputs,
            input_formals: call.contract.structural_parameters,
            storage: self,
            tables,
            structural,
            scalar,
            point: ProgramPoint::AfterOperation(site),
            concerns,
        })
    }

    /// A published guarantee must hold of the storage this exact exit returns,
    /// including all writes before the exit. Owned input names denote entry
    /// snapshots. Borrowed postconditions cannot use those stale snapshots.
    pub(crate) fn at_return<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        exit: EdgeId,
        concerns: Construct,
    ) -> Checked<Returned<'s, 'a, AtEntry<'s, 'a>>> {
        let (block, _) = self.graph.locate(ProgramPoint::Edge(exit))?;
        let (structural, scalar) = match (&self.lowered.result, &self.block(block)?.terminator) {
            (
                TerminalMachineResult::Structural(declared),
                Terminator::ReturnStructural { edge, source, .. },
            ) if *edge == exit => {
                if self.root_type(*source, concerns)? != declared.structural_type {
                    return Err(self.foreign(
                        concerns,
                        "returned storage differs from the declared result type",
                    ));
                }
                (
                    Some((
                        declared.place,
                        Lineage {
                            root: *source,
                            segments: Vec::new(),
                        },
                    )),
                    None,
                )
            }
            (
                TerminalMachineResult::Scalar(declared),
                Terminator::Return {
                    edge,
                    value: actual,
                    ..
                },
            ) if *edge == exit => (None, Some((declared.id, *actual))),
            (TerminalMachineResult::Unit, Terminator::ReturnUnit { edge, .. }) if *edge == exit => {
                (None, None)
            }
            _ => {
                return Err(self.foreign(
                    concerns,
                    "guarantee exit does not return the declared result",
                ));
            }
        };
        Ok(Returned {
            inputs: self.at_entry(references, tables),
            input_formals: &self.lowered.structural_parameters,
            storage: self,
            tables,
            structural,
            scalar,
            point: ProgramPoint::Edge(exit),
            concerns,
        })
    }

    /// The place and clause one `DataDomain` obligation is about: `clause`
    /// counts through the operation's whole list (`owed`).
    pub(crate) fn owner(
        &self,
        operation: OperationId,
        clause: u32,
        concerns: Construct,
    ) -> Checked<Owner> {
        let requirements = self
            .default_operations
            .get(operation)
            .ok_or_else(|| self.foreign(concerns, "default restoration has no operation row"))?;
        let requirement = usize::try_from(clause)
            .ok()
            .and_then(|position| requirements.get(position))
            .cloned()
            .ok_or_else(|| self.foreign(concerns, "an operation owes no such default clause"))?;
        let place = self.stored_at(requirement.root, &requirement.path, concerns)?;
        Ok(Owner { place, requirement })
    }

    /// A loop can retire a block parameter while its original storage still
    /// owes restoration. Retain that backing before leaving the operation.
    /// Local goal and write-dependency checks keep their original paths so a
    /// descriptor replacement still counts as changing what its clause reads.
    pub(crate) fn capture_owner(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        operation: OperationId,
        mut owner: Owner,
        concerns: Construct,
    ) -> Checked<CapturedOwner> {
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let backing = self.backing(references, &owner.place, block, after, concerns)?;
        owner.place = backing.place.clone();
        Ok(CapturedOwner { owner, backing })
    }

    fn clause(&self, owner: &Owner, concerns: Construct) -> Checked<Proposition> {
        owner
            .requirement
            .clause(self.types, &self.module.types.structural_domains)
            .map_err(|detail| self.foreign(concerns, detail))
    }

    /// A clause with `self` replaced by what its place holds at the point
    /// `up_to` of `block`: each field the one value the write log says that
    /// leaf holds there, each case test whether the place is that case
    /// there by structure. A field with no value identity there, or a case
    /// no structure decides, leaves the clause unstated: the refusal is
    /// `Unproved`.
    fn stated(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        owner: &Owner,
        block: BlockId,
        up_to: usize,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let mut bindings = Held {
            point: Some(point),
            storage: self,
            references,
            tables,
            place: &owner.place,
            block,
            up_to,
            concerns,
        };
        terminal_semantics::substitution::clauses::substitute_sufficient_clause(
            &self.clause(owner, concerns)?,
            &mut bindings,
        )
        .map_err(|unbound| unbound.refusal(self.machine, concerns))
    }

    /// The goal of one `DataDomain` obligation: the clause with `self`
    /// replaced by what the place holds once the operation completes.
    ///
    /// Each field the clause names becomes the one value the stores say
    /// that leaf holds at the operation's normal continuation: the operand
    /// of a construction, the stored value for the written field, and for
    /// every other field the value that reached the store. Each case test
    /// becomes whether the place is that case there, which a construction
    /// or zero establishment decides by structure. The goal names values
    /// only, and it is proved from the knowledge available before the
    /// operation: structural_access.md, "The obligation binds the
    /// initializer or replacement SSA value, never the old field contents."
    pub(crate) fn domain_goal(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: OperationId,
        clause: u32,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let owner = self.owner(operation, clause, concerns)?;
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        self.stated(
            references,
            tables,
            &owner,
            block,
            after,
            ProgramPoint::AfterOperation(operation),
            concerns,
        )
    }

    /// Whether a store writes no storage that a clause reads, so that the
    /// clause is as true after the store as it was before it.
    /// dependent_values.md: "A write known to preserve the default domain
    /// keeps it established." The places a clause reads are the fields and
    /// the sums it names beneath its own value, found by the one
    /// substitution; a clause it cannot follow is not known to be kept.
    pub(crate) fn untouched(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        operation: OperationId,
        owner: &Owner,
        concerns: Construct,
    ) -> Checked<bool> {
        let stored: Vec<_> = self
            .log
            .iter()
            .filter(|row| row.operation == operation)
            .collect();
        if stored.is_empty() {
            return Ok(false);
        }
        let mut names = Named {
            place: &owner.place,
            found: Vec::new(),
        };
        match crate::substitute(&self.clause(owner, concerns)?, &mut names) {
            Ok(_) | Err(crate::Unbound::Unproved(_)) => {}
            Err(crate::Unbound::Unsupported(_)) => return Ok(false),
            Err(crate::Unbound::Refused(refused)) => return Err(refused),
        }
        // Compare the complete captured storage versions. A descriptor-relative
        // write can change a clause on its original lender even when their
        // declared roots differ; replacing a pointer also retires its reads.
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a preserving write has no prestate"))?;
        for read in names.found {
            let access = self.backing_access(references, &read, block, before, concerns)?;
            if stored.iter().any(|row| {
                overlap(&row.backing, &access.storage)
                    || access
                        .pointers
                        .iter()
                        .any(|pointer| overlap(&row.backing, pointer))
            }) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether no logged write other than `invocation` touches `root`, either
    /// directly or through a resolved backing overlap.
    pub(crate) fn unmodified_since(&self, root: PlaceId, invocation: OperationId) -> bool {
        let target = Lineage {
            root,
            segments: Vec::new(),
        };
        !self.log.iter().any(|row| {
            row.operation != invocation
                && (row.destination.root == root || overlap(&row.backing, &target))
        })
    }

    /// Reading through a pointer depends on its stored binding as well as
    /// its referent. Rebinding that pointer cannot preserve the old read.
    fn backing_access(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        block: BlockId,
        before: usize,
        concerns: Construct,
    ) -> Checked<BackingAccess> {
        let storage = self.backing(references, place, block, before, concerns)?;
        let mut pointers = Vec::new();
        for (position, segment) in place.segments.iter().enumerate() {
            if *segment == Segment::Referent {
                let prefix = Lineage {
                    root: place.root,
                    segments: place.segments[..position].to_vec(),
                };
                pointers.push(self.backing(references, &prefix, block, before, concerns)?);
            }
        }
        Ok(BackingAccess { storage, pointers })
    }

    fn unsupported(&self, concerns: Construct, detail: &str) -> terminal_check_tables::Refusal {
        refusal(RefusalReason::Unsupported, self.machine, concerns, detail)
    }

    fn foreign(&self, concerns: Construct, detail: &str) -> terminal_check_tables::Refusal {
        refusal(
            RefusalReason::ForeignIdentity,
            self.machine,
            concerns,
            detail,
        )
    }

    fn declaration(
        &self,
        id: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<&'a StructuralTypeDeclaration> {
        self.types
            .get(index(id.get()))
            .filter(|declaration| declaration.id == id)
            .ok_or_else(|| self.foreign(concerns, "a structural type is not at its position"))
    }

    fn root_kind(&self, root: PlaceId, concerns: Construct) -> Checked<StructuralPlaceKind> {
        self.lowered
            .structural_places
            .get(index(root.get()))
            .filter(|declaration| declaration.id == root)
            .map(|declaration| declaration.kind)
            .ok_or_else(|| self.foreign(concerns, "a root place is not declared at its position"))
    }

    fn root_type(&self, root: PlaceId, concerns: Construct) -> Checked<StructuralTypeId> {
        match self.root_kind(root, concerns)? {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => Ok(structural_type),
            StructuralPlaceKind::Parameter { position } => self
                .lowered
                .structural_parameters
                .iter()
                .find(|parameter| parameter.position == position && parameter.place == root)
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| self.foreign(concerns, "a formal's place has no declaration")),
            StructuralPlaceKind::Result => match &self.lowered.result {
                TerminalMachineResult::Structural(result) if result.place == root => {
                    Ok(result.structural_type)
                }
                _ => Err(self.foreign(concerns, "a result place on a machine with none")),
            },
            StructuralPlaceKind::BlockParameter { block, position } => self
                .block(block)?
                .structural_parameters
                .get(usize::try_from(position).unwrap_or(usize::MAX))
                .filter(|parameter| parameter.position == position && parameter.place == root)
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| self.foreign(concerns, "a block formal's place has no declaration")),
            StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {
                Err(self.unsupported(concerns, "a root place kind outside this route"))
            }
        }
    }

    fn field_shape(
        &self,
        fields: &'a [StructuralFieldDeclaration],
        field: semantic_vocabulary::StructuralFieldId,
        concerns: Construct,
    ) -> Checked<Shape<'a>> {
        let declared = fields
            .iter()
            .find(|declared| declared.id == field)
            .ok_or_else(|| self.foreign(concerns, "a field is not of the type it projects"))?;
        match declared.field_type {
            ref field if field.atomic_cell_type().is_some() => Ok(Shape::Atomic(
                field.atomic_cell_type().expect("checked atomic field"),
            )),
            StructuralFieldType::Scalar(scalar_type)
            | StructuralFieldType::Erased {
                scalar: Some(scalar_type),
                ..
            } => Ok(Shape::Scalar(scalar_type)),
            StructuralFieldType::Structural(nested) => Ok(Shape::Typed(nested)),
            ref stored if is_stored_view(stored) => Ok(Shape::View),
            _ => Err(self.unsupported(concerns, "a field type outside plain data")),
        }
    }

    /// What the place at `lineage` is: resolved segment by segment against
    /// the type the previous segment reached. A `Case` segment must name a
    /// declared case of the exact sum it is applied to.
    fn shape(&self, place: &Lineage, concerns: Construct) -> Checked<Shape<'a>> {
        self.shape_with(place.root, &place.segments, concerns, |_, _| Ok(true))?
            .ok_or_else(|| self.foreign(concerns, "an unfiltered shape omitted a segment"))
    }

    fn projection_type(&self, place: &Lineage, concerns: Construct) -> Option<StructuralTypeId> {
        if place.segments.is_empty() {
            return self.root_type(place.root, concerns).ok();
        }
        match self.shape(place, concerns).ok()? {
            Shape::Typed(ty) => Some(ty),
            _ => None,
        }
    }

    fn actual_projection(
        &self,
        actual: &Lineage,
        formal_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
        concerns: Construct,
    ) -> Result<Lineage, crate::Unbound> {
        if path.is_empty() {
            return Ok(actual.clone());
        }
        let path = self
            .projection_type(actual, concerns)
            .and_then(|actual_type| {
                terminal_semantics::call_projection::translate(
                    self.types,
                    formal_type,
                    actual_type,
                    path,
                )
            })
            .ok_or(crate::Unbound::Unsupported(
                "a contract projection has no corresponding field on the actual storage",
            ))?;
        extended(actual.clone(), &path)
    }

    /// Resolve each typed segment once. A consumer may restrict the meanings
    /// it observes, after the ordinary step is validated; zero cannot turn an
    /// extent or a reference into scalar contents merely by sharing its type.
    fn shape_with(
        &self,
        root: PlaceId,
        segments: &[Segment],
        concerns: Construct,
        mut accepts: impl FnMut(&Shape<'a>, &Segment) -> Checked<bool>,
    ) -> Checked<Option<Shape<'a>>> {
        // A root of a primitive type (a scalar home, a borrowed scalar
        // formal) is itself a scalar leaf.
        let root = self.root_type(root, concerns)?;
        let mut at = match &self.declaration(root, concerns)?.shape {
            StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(*cell),
            StructuralTypeShape::PrimitiveScalar(scalar_type) => Shape::Scalar(*scalar_type),
            _ => Shape::Typed(root),
        };
        for segment in segments {
            let accepted = accepts(&at, segment)?;
            at = match (at, segment) {
                (
                    Shape::Typed(_) | Shape::Scalar(_),
                    Segment::RepresentationView {
                        structural_type,
                        stored_scalar,
                    },
                ) => {
                    let view = terminal_semantics::representation_view_declaration(
                        self.module.types.structural_types.iter(),
                        *structural_type,
                        *stored_scalar,
                    )
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "a storage view has no matching presentation and codec",
                        )
                    })?;
                    match view.shape {
                        StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                        StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                        _ => Shape::Typed(view.id),
                    }
                }
                (Shape::Payload(_), Segment::RepresentationView { .. }) => {
                    return Err(
                        self.foreign(concerns, "a storage view is applied to a case namespace")
                    );
                }
                (Shape::Atomic(_), _) => {
                    return Err(self.foreign(concerns, "a place lies beneath an atomic cell"));
                }
                (Shape::Scalar(_), _) => {
                    return Err(self.foreign(concerns, "a place lies beneath a scalar field"));
                }
                (Shape::View, Segment::Extent) => Shape::Scalar(ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is valid"),
                )),
                (Shape::View, Segment::RuntimeIndex { .. }) => Shape::Scalar(ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .expect("u8 is valid"),
                )),
                (Shape::View, _) => {
                    return Err(self.foreign(concerns, "a place lies beneath a stored view"));
                }
                (Shape::Typed(owner), Segment::Referent) => {
                    let StructuralTypeShape::Reference { referent, .. } =
                        self.declaration(owner, concerns)?.shape
                    else {
                        return Err(self.foreign(
                            concerns,
                            "a referent crossing without a reference descriptor",
                        ));
                    };
                    match self.declaration(referent, concerns)?.shape {
                        StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                        StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                        _ => Shape::Typed(referent),
                    }
                }
                (Shape::Payload(_), Segment::Referent) => {
                    return Err(self.foreign(concerns, "a referent crossing on a case namespace"));
                }
                (Shape::Typed(owner), Segment::Extent) => {
                    let shape = &self.declaration(owner, concerns)?.shape;
                    if !shape.is_borrowed_byte_view()
                        && !matches!(
                            shape,
                            StructuralTypeShape::ElementView {
                                access: None
                                    | Some(
                                        StructuralAccess::SharedBorrow
                                            | StructuralAccess::MutableBorrow
                                    ),
                                ..
                            } | StructuralTypeShape::FixedArray {
                                length: terminal_psi::ArrayExtent::Literal(_),
                                ..
                            }
                        )
                    {
                        return Err(self.foreign(
                            concerns,
                            "an extent requires a readable descriptor or a closed array",
                        ));
                    }
                    Shape::Scalar(ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .expect("u64 is valid"),
                    ))
                }
                (Shape::Payload(_), Segment::Extent) => {
                    return Err(self.foreign(concerns, "an extent is applied to a case namespace"));
                }
                (Shape::Typed(owner), Segment::Field(field)) => {
                    let StructuralTypeShape::Record { fields, .. } =
                        &self.declaration(owner, concerns)?.shape
                    else {
                        return Err(
                            self.unsupported(concerns, "a field of storage that is no record")
                        );
                    };
                    self.field_shape(fields, *field, concerns)?
                }
                (Shape::Typed(owner), Segment::Case(case)) => {
                    let StructuralTypeShape::Sum { cases } =
                        &self.declaration(owner, concerns)?.shape
                    else {
                        return Err(self.unsupported(concerns, "a case of storage that is no sum"));
                    };
                    Shape::Payload(
                        cases
                            .iter()
                            .find(|declared| declared.id == *case)
                            .ok_or_else(|| {
                                self.foreign(concerns, "a case is not of the sum it is applied to")
                            })?,
                    )
                }
                (Shape::Payload(case), Segment::Field(field)) => {
                    self.field_shape(&case.fields, *field, concerns)?
                }
                (Shape::Payload(_), Segment::Case(_)) => {
                    return Err(self.foreign(concerns, "a case beneath a case"));
                }
                (Shape::Typed(owner), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. })
                    if matches!(
                        self.declaration(owner, concerns)?.shape,
                        StructuralTypeShape::ByteSequence(_)
                    ) =>
                {
                    let StructuralTypeShape::ByteSequence(carrier) =
                        self.declaration(owner, concerns)?.shape
                    else {
                        unreachable!()
                    };
                    if let Segment::FixedIndex(index) = segment {
                        let terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } =
                            carrier
                        else {
                            return Err(self.foreign(
                                concerns,
                                "a fixed byte index needs a declared fixed extent",
                            ));
                        };
                        if *index >= capacity {
                            return Err(self.foreign(
                                concerns,
                                "a literal byte index exceeds its declared extent",
                            ));
                        }
                    }
                    Shape::Scalar(ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            8,
                        )
                        .expect("u8 is valid"),
                    ))
                }
                (Shape::Typed(owner), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }) => {
                    let element = match self.declaration(owner, concerns)?.shape {
                        StructuralTypeShape::FixedArray {
                            element,
                            length: terminal_psi::ArrayExtent::Literal(length),
                        } => {
                            if matches!(segment, Segment::FixedIndex(index) if *index >= length) {
                                return Err(self.foreign(
                                    concerns,
                                    "a literal index exceeds its array extent",
                                ));
                            }
                            element
                        }
                        StructuralTypeShape::FixedArray {
                            element,
                            length:
                                terminal_psi::ArrayExtent::Parameter { .. }
                                | terminal_psi::ArrayExtent::Application(_),
                        } if matches!(segment, Segment::RuntimeIndex { .. }) => element,
                        StructuralTypeShape::ElementView { element, .. }
                            if matches!(segment, Segment::RuntimeIndex { .. }) =>
                        {
                            element
                        }
                        _ => {
                            return Err(self.foreign(
                                concerns,
                                "an index needs a closed array or a live view bound",
                            ));
                        }
                    };
                    match self.declaration(element, concerns)?.shape {
                        StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                        StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                        _ => Shape::Typed(element),
                    }
                }
                (Shape::Payload(_), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }) => {
                    return Err(self.foreign(concerns, "an index is applied to a case namespace"));
                }
                (_, Segment::UnknownContents) => {
                    return Err(self.foreign(
                        concerns,
                        "unknown contents are not a physical storage projection",
                    ));
                }
            };
            if !accepted {
                return Ok(None);
            }
        }
        Ok(Some(at))
    }

    /// The place a Terminal Psi storage path names beneath a root. Each
    /// field segment is resolved by the lowered form itself against the type
    /// the previous segment reached (`runtime_structural_field`); this
    /// module compares no identity of its own.
    fn stored_at(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        self.stored_beneath(root, path, &[], concerns)
    }

    /// `stored_at` followed by `beneath`, with one shape walk over the
    /// whole place. The walk visits the stored prefix first, so a prefix
    /// that does not resolve fails with the same refusal either way.
    fn stored_beneath(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        let mut segments = if path.is_empty() {
            Vec::with_capacity(beneath.len())
        } else {
            terminal_semantics::resolved_structural_path(
                self.type_index,
                self.root_type(root, concerns)?,
                path,
            )
            .map_err(|detail| self.unsupported(concerns, detail))?
        };
        segments.extend_from_slice(beneath);
        let place = Lineage { root, segments };
        // Resolving the shape checks each case against the sum it is
        // applied to.
        self.shape(&place, concerns)?;
        Ok(place)
    }

    fn argument(&self, argument: &StructuralArgument, concerns: Construct) -> Checked<Lineage> {
        self.stored_at(argument.place, &argument.path, concerns)
    }

    pub(super) fn storage_access(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
        requested: StructuralAccess,
    ) -> Checked<bool> {
        let (multiplicity, authority) = if matches!(
            self.root_kind(root, concerns)?,
            StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) {
            (
                terminal_psi::StructuralMultiplicity::Unrestricted,
                StructuralAccess::SharedBorrow,
            )
        } else {
            let source = terminal_semantics::structural_argument_source(self.lowered, root, 0)
                .ok_or_else(|| {
                    self.foreign(concerns, "a storage operand has no actual declaration")
                })?;
            (source.multiplicity, source.access)
        };
        Ok(terminal_semantics::reference_source_projection_accessible(
            self.types.iter(),
            self.root_type(root, concerns)?,
            multiplicity,
            authority,
            path,
            requested,
        ))
    }

    /// An operation reading a value needs permission for every reference or
    /// view it crosses, even if a previous store established that value.
    fn require_readable(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        at: Construct,
    ) -> Checked<()> {
        // A read within a produced value or literal uses its own storage.
        // Only arrivals or a crossing into borrowed storage change authority.
        let owns_contents = matches!(
            self.root_kind(root, at)?,
            StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) && !path.iter().any(|step| {
            matches!(
                step,
                StructuralPathSegment::Referent
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::FixedIndex(_)
            )
        });
        if !owns_contents && !self.storage_access(root, path, at, StructuralAccess::SharedBorrow)? {
            return Err(refusal(
                RefusalReason::Violation,
                self.machine,
                at,
                "cannot read stored contents through write-only access",
            ));
        }
        Ok(())
    }

    fn observed(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        at: Construct,
    ) -> Checked<Lineage> {
        self.require_readable(root, path, at)?;
        self.stored_at(root, path, at)
    }

    fn observed_argument(&self, source: &StructuralArgument, at: Construct) -> Checked<Lineage> {
        self.observed(source.place, &source.path, at)
    }

    /// The scalar leaf a read operation observes, or `None` for any other
    /// operation.
    fn read_leaf(&self, operation: &Operation) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        let leaf = match &operation.kind {
            OperationKind::ByteSequenceLength { source }
            | OperationKind::ElementViewLength { source } => Some(self.argument(source, concerns)?),
            OperationKind::StructuralByteSequenceFieldLength {
                source,
                path,
                field,
            } => Some(self.argument(
                &self.byte_field_argument(*source, path, *field, concerns)?,
                concerns,
            )?),
            _ => None,
        };
        if let Some(leaf) = leaf {
            return self.descriptor_length_leaf(operation, leaf).map(Some);
        }
        match &operation.kind {
            OperationKind::ScalarStructuralField {
                source,
                path,
                field,
            }
            | OperationKind::BooleanStructuralField {
                source,
                path,
                field,
            } => {
                let mut leaf = extended(
                    Lineage {
                        root: *source,
                        segments: Vec::new(),
                    },
                    path,
                )
                .map_err(|unbound| unbound.refusal(self.machine, concerns))?;
                let crosses = path.iter().any(|step| {
                    matches!(
                        step,
                        CanonicalStructuralPathSegment::Referent
                            | CanonicalStructuralPathSegment::FixedIndex(_)
                    )
                });
                if crosses {
                    let runtime = terminal_semantics::descriptor_lifetimes::descriptor_path(
                        self.types,
                        self.root_type(*source, concerns)?,
                        &leaf.segments,
                    )
                    .ok_or_else(|| {
                        self.foreign(concerns, "a scalar field read has no storage path")
                    })?;
                    self.require_readable(*source, &runtime, concerns)?;
                } else {
                    self.require_readable(*source, &[], concerns)?;
                }
                leaf.segments.push(Segment::Field(*field));
                if !matches!(self.shape(&leaf, concerns)?, Shape::Scalar(_)) {
                    return Err(
                        self.foreign(concerns, "a scalar read of storage that is no scalar")
                    );
                }
                Ok(Some(leaf))
            }
            OperationKind::PrimitiveScalarRead { source, path } => {
                self.observed(*source, path, concerns).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The interned row of a lineage, when the place table holds one.
    fn interned(
        &self,
        tables: &MachineTables,
        place: &Lineage,
        concerns: Construct,
    ) -> Checked<Option<ExactPlaceId>> {
        let mut at =
            *terminal_check_tables::row(&tables.roots, place.root, self.machine, concerns)?;
        for segment in &place.segments {
            let row = terminal_check_tables::row(&tables.places, at, self.machine, concerns)?;
            let Some(child) = row.child(&tables.places, *segment) else {
                return Ok(None);
            };
            at = child;
        }
        Ok(Some(at))
    }

    /// Whole and stored descriptors expose the same extent leaf. Keeping
    /// one observation rule lets guards and later indexed reads agree on it.
    fn descriptor_length_leaf(&self, operation: &Operation, mut leaf: Lineage) -> Checked<Lineage> {
        let concerns = Construct::Operation(operation.id);
        let element_count = matches!(operation.kind, OperationKind::ElementViewLength { .. });
        let descriptor = match self.shape(&leaf, concerns)? {
            Shape::View => !element_count,
            Shape::Typed(owner) => {
                let shape = &self.declaration(owner, concerns)?.shape;
                if element_count {
                    matches!(shape, StructuralTypeShape::ElementView { .. })
                } else {
                    shape.is_borrowed_byte_view()
                }
            }
            _ => false,
        };
        if !descriptor {
            let reason = if element_count {
                "an element length operation requires an element descriptor"
            } else {
                "a byte length operation requires a byte descriptor"
            };
            return Err(self.foreign(concerns, reason));
        }
        leaf.segments.push(Segment::Extent);
        let Shape::Scalar(scalar_type) = self.shape(&leaf, concerns)? else {
            return Err(self.foreign(concerns, "an extent has no scalar carrier"));
        };
        if operation
            .result
            .scalar_ref()
            .is_none_or(|result| result.scalar_type != scalar_type)
        {
            return Err(self.foreign(
                concerns,
                "a length result has another scalar carrier than its descriptor extent",
            ));
        }
        Ok(leaf)
    }

    fn operation(&self, id: OperationId, concerns: Construct) -> Checked<&'a Operation> {
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
        self.lowered
            .blocks
            .get(index(block.get()))
            .zip(after.checked_sub(1))
            .and_then(|(block, position)| block.operations.get(position))
            .filter(|operation| operation.id == id)
            .ok_or_else(|| self.foreign(concerns, "an operation is not where the graph places it"))
    }

    pub(crate) fn safety_goal(
        &self,
        site: terminal_check_tables::obligations::ExecutionSite,
        obligation: ObligationId,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        use terminal_check_tables::obligations::ExecutionSite;
        let concerns = Construct::Obligation(obligation);
        let projections = match site {
            ExecutionSite::Operation(id) => {
                let operation = self.operation(id, concerns)?;
                if let Some(semantics) =
                    terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
                        .map_err(crate::semantics_refusal(self.machine, id))?
                    && semantics.obligation() == obligation
                {
                    return semantics
                        .canonical_goal()
                        .kernel_proposition()
                        .map_err(crate::semantics_refusal(self.machine, id));
                }
                if let OperationKind::ByteSequenceSubslice {
                    obligation: owned, ..
                }
                | OperationKind::ElementViewSubslice {
                    obligation: owned, ..
                } = &operation.kind
                {
                    if *owned != obligation {
                        return Err(self.foreign(concerns, "a subslice owns another obligation"));
                    }
                    return self.subslice_goal(operation, types);
                }
                if let OperationKind::ElementViewFixedArray {
                    obligation: owned, ..
                } = &operation.kind
                {
                    if *owned != obligation {
                        return Err(self
                            .foreign(concerns, "a fixed-array reference owns another obligation"));
                    }
                    return self.fixed_array_goal(operation, types);
                }
                if let OperationKind::ByteSequenceRead {
                    obligation: owned, ..
                }
                | OperationKind::ByteSequenceWrite {
                    obligation: owned, ..
                }
                | OperationKind::StructuralByteSequenceFieldRead {
                    obligation: owned, ..
                } = &operation.kind
                {
                    if *owned != obligation {
                        return Err(
                            self.foreign(concerns, "a byte operation owns another obligation")
                        );
                    }
                    return self.collection_index_goal(operation, types);
                }
                if matches!(operation.kind, OperationKind::ElementViewRead {
                    obligation: owned, ..
                } if owned == obligation)
                {
                    return self.collection_index_goal(operation, types);
                }
                if let OperationKind::EstablishElementView {
                    region:
                        terminal_psi::ElementViewRegion::WholeRepresentation {
                            obligation: owned, ..
                        },
                    ..
                } = &operation.kind
                {
                    if *owned != obligation {
                        return Err(self.foreign(concerns, "a re-view owns another obligation"));
                    }
                    return self.representation_count_goal(operation);
                }
                operation.kind.structural_projections()
            }
            ExecutionSite::Block(id) => self.block(id)?.terminator.storage_uses(),
        };
        let preceding = match site {
            ExecutionSite::Operation(id) => {
                let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
                let before = after.checked_sub(1).ok_or_else(|| {
                    self.foreign(concerns, "an indexed operation has no position")
                })?;
                &self.block(block)?.operations[..before]
            }
            ExecutionSite::Block(id) => self.block(id)?.operations.as_slice(),
        };
        let mut found = None;
        for projection in projections {
            if !projection.path.iter().any(|step| {
                step.runtime_index()
                    .is_some_and(|(_, owned)| owned == obligation)
            }) {
                continue;
            }
            let root = self.root_type(projection.root, concerns)?;
            let mut duplicate = false;
            terminal_semantics::visit_runtime_index_goals(
                self.types.iter(),
                |id| self.declaration(id, concerns).ok(),
                root,
                projection.path,
                types,
                |application| {
                    self.module
                        .scalars
                        .scalar_applications
                        .declaration(application)
                        .and_then(|declaration| declaration.scalar_type())
                },
                |prefix| {
                    terminal_semantics::preceding_collection_length(
                        preceding,
                        projection.root,
                        prefix,
                        terminal_semantics::runtime_structural_field(self.type_index, root, prefix)
                            .map(|field| field.id),
                    )
                },
                |owned, goal| {
                    if owned == obligation {
                        duplicate |= found.replace(goal).is_some();
                    }
                },
            )
            .map_err(|error| {
                use terminal_semantics::RuntimeIndexGoalError;
                match error {
                    RuntimeIndexGoalError::InvalidPath => {
                        self.foreign(concerns, "an indexed path lost its actual array type")
                    }
                    RuntimeIndexGoalError::OpenExtent => self
                        .unsupported(concerns, "index into storage without a closed array extent"),
                    RuntimeIndexGoalError::MissingExtent => self.unsupported(
                        concerns,
                        "index into a view without its current descriptor length",
                    ),
                    RuntimeIndexGoalError::MissingSelector => {
                        self.foreign(concerns, "an array selector has no scalar type")
                    }
                    RuntimeIndexGoalError::UnsupportedSelector => {
                        self.unsupported(concerns, "array selector without integer bound semantics")
                    }
                }
            })?;
            if duplicate {
                return Err(
                    self.foreign(concerns, "two array projections own one index obligation")
                );
            }
        }
        found.ok_or_else(|| {
            self.foreign(
                concerns,
                "operation owns neither this scalar safety goal nor this index bound",
            )
        })
    }

    /// Reads and writes prove their bound against the exact descriptor
    /// measured immediately before use. A write additionally needs exclusive
    /// backing access; neither an equal count nor another view supplies it.
    fn collection_index_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let concerns = Construct::Operation(operation.id);
        let byte = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8 is valid"),
        );
        let element_read = matches!(operation.kind, OperationKind::ElementViewRead { .. });
        let (source, index, length) = match &operation.kind {
            OperationKind::ByteSequenceRead {
                source,
                index,
                length,
                ..
            } => {
                self.readable_byte_view(operation, *source, &[])?;
                if operation.result.scalar_ref().is_none_or(|result| {
                    result.scalar_type != byte || result.qualifications != Default::default()
                }) {
                    return Err(self.foreign(concerns, "a byte read must produce a plain u8"));
                }
                (
                    StructuralArgument::whole(
                        *source,
                        terminal_psi::StructuralAccess::SharedBorrow,
                    ),
                    *index,
                    *length,
                )
            }
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                length,
                ..
            } => {
                let source = self.byte_field_argument(*source, path, *field, concerns)?;
                self.readable_byte_view(operation, source.place, &source.path)?;
                if operation.result.scalar_ref().is_none_or(|result| {
                    result.scalar_type != byte || result.qualifications != Default::default()
                }) {
                    return Err(self.foreign(concerns, "a byte read must produce a plain u8"));
                }
                (source, *index, *length)
            }
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                length,
                ..
            } => {
                self.writable_byte_view(operation, *destination)?;
                if !matches!(operation.result, terminal_psi::OperationResult::Unit)
                    || types.get(*value).copied() != Some(byte)
                {
                    return Err(
                        self.foreign(concerns, "a byte store requires a u8 value and Unit result")
                    );
                }
                (
                    StructuralArgument::whole(
                        *destination,
                        terminal_psi::StructuralAccess::MutableBorrow,
                    ),
                    *index,
                    *length,
                )
            }
            OperationKind::ElementViewRead {
                source,
                index,
                length,
                path,
                ..
            } => {
                let root = self.root_type(source.place, concerns)?;
                let Some(terminal_psi::StructuralTypeShape::ElementView { element, .. }) =
                    terminal_semantics::runtime_structural_path_tip(
                        self.type_index,
                        root,
                        &source.path,
                    )
                    .map(|declaration| &declaration.shape)
                else {
                    return Err(self.foreign(concerns, "an element read needs a declared view"));
                };
                if operation.result.scalar_ref().is_none_or(|result| {
                    terminal_semantics::element_view_read_scalar(self.types, *element, path)
                        != Some(result.scalar_type)
                }) {
                    return Err(
                        self.foreign(concerns, "an element read needs a copyable scalar leaf")
                    );
                }
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || terminal_semantics::structural_projection_authority(
                        self.lowered,
                        self.types,
                        source,
                    )
                    .is_none_or(|available| !source.access.admits_referent(available))
                {
                    return Err(self.foreign(concerns, "an element read needs a readable view"));
                }
                (source.clone(), *index, *length)
            }
            _ => return Err(self.foreign(concerns, "byte bounds requested for another operation")),
        };
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let mut expected = self.argument(&source, concerns)?;
        expected.segments.push(Segment::Extent);
        let operations = &self.block(block)?.operations;
        let measurement = after
            .checked_sub(2)
            .and_then(|position| operations.get(position));
        let measured = match measurement {
            Some(measurement) => {
                self.read_leaf(measurement)?.as_ref() == Some(&expected)
                    && measurement
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.id == length)
            }
            None => false,
        };
        if !measured {
            return Err(self.unsupported(
                concerns,
                if element_read {
                    "an element read whose length is not its view's measurement directly before it"
                } else {
                    "a byte operation whose length is not its view's measurement directly before it"
                },
            ));
        }
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        if types.get(index).copied() != Some(count) || types.get(length).copied() != Some(count) {
            return Err(self.foreign(
                concerns,
                if element_read {
                    "an element read's index or length is not a u64"
                } else {
                    "a byte operation's index or length is not a u64"
                },
            ));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| self.foreign(concerns, "a byte operation has no canonical bounds goal"))
    }

    fn block(&self, id: BlockId) -> Checked<&'a Block> {
        self.lowered
            .blocks
            .get(index(id.get()))
            .filter(|block| block.id == id)
            .ok_or_else(|| self.foreign(Construct::Block(id), "a block is not at its position"))
    }

    /// What one reaching store supplies to the place asked about.
    fn supplied(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        mut row_index: usize,
        asked: Asked<'_>,
        watched: &Backing,
        budget: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Supply> {
        let mut weakened = false;
        loop {
            let row = &self.log[row_index];
            if matches!(row.stored, Stored::MayChange { .. }) {
                let prior = self.reaching_backing_supply(
                    references,
                    tables,
                    asked,
                    watched,
                    (row.block, row.position - 1),
                    0,
                    budget,
                    concerns,
                )?;
                return Ok(prior.without_identity());
            }
            if budget.initialization == Initialization::WholeArray {
                // A partial transfer can introduce an unavailable element;
                // a vacancy, unknown alias effect or non-array producer has
                // no whole-array proof. Let the caller judge individual cells.
                if !row.backing.definitely_contains(watched)
                    || !matches!(
                        row.stored,
                        Stored::Moved(_) | Stored::Zeroed | Stored::Established
                    )
                {
                    return Ok(Supply::Direct(Reached::Unestablished));
                }
            }
            if matches!(
                row.stored,
                Stored::ViewPayload | Stored::UnknownPayloadWrite { .. }
            ) {
                return Ok(Supply::Direct(Reached::Unknown));
            }
            // A window asks only which store a path met last: the one that
            // opened it, or one that closed it.
            if let Asked::Window { by, .. } = asked {
                return Ok(Supply::Direct(if row.operation == by {
                    Reached::Open
                } else {
                    Reached::Closed
                }));
            }
            // Only a store into the place or above it replaces it whole; one
            // beneath it or beside it leaves contents this route cannot name.
            // A whole replacement by another case either misses this fixed
            // array cell or cannot supply its selected payload. Retain earlier
            // suppliers without granting a value or type boundary here.
            if !weakened
                && matches!(asked, Asked::Contents(_))
                && budget.observations == Observations::Boundary
                && matches!(row.stored, Stored::Case(_) | Stored::Moved(_))
                && let Some(selected) = budget.selected_payload_case
                && let Some(sum) =
                    self.selected_payload_cell_family(&row.backing, watched, selected, concerns)?
                && matches!(self.shape(&row.destination, concerns)?,
                    Shape::Typed(destination) if destination == sum)
            {
                let before = row.position - 1;
                let stored = match &row.stored {
                    Stored::Case(case) => Some(*case),
                    Stored::Moved(source)
                        if source.segments.is_empty()
                            && matches!(self.shape(source, concerns)?,
                            Shape::Typed(source_type) if source_type == sum) =>
                    {
                        match self.root_kind(source.root, concerns)? {
                            StructuralPlaceKind::OperationResult { producer, .. } => {
                                let produced =
                                    self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                                let declared_case = match &self.operation(producer, concerns)?.kind
                                {
                                    OperationKind::EstablishScalarCase { result_case, .. }
                                    | OperationKind::EstablishStructuralCase {
                                        result_case, ..
                                    } if produced.0 == row.block && produced.1 <= before => {
                                        Some(*result_case)
                                    }
                                    _ => None,
                                };
                                if produced == (row.block, before) {
                                    declared_case
                                } else if declared_case.is_some() {
                                    // A fresh constructor may have been overwritten
                                    // before transfer; ask the existing prestate walk.
                                    let mut cases = self.budget();
                                    cases.remaining = budget.remaining;
                                    match self.reaching(
                                        references,
                                        tables,
                                        Asked::Case(source, None),
                                        (row.block, before),
                                        &mut cases,
                                        concerns,
                                    )? {
                                        Reached::Case(case) => Some(case),
                                        _ => None,
                                    }
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(stored) = stored
                    && stored != selected
                    && matches!(&self.declaration(sum, concerns)?.shape,
                        StructuralTypeShape::Sum { cases } if cases.iter().any(|case| case.id == stored))
                {
                    return self.reaching_backing_supply(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, before),
                        0,
                        budget,
                        concerns,
                    );
                }
            }
            let beneath = if let Some(suffix) = row
                .backing
                .relative_suffix(watched, &budget.crossed_entries)
            {
                Some(suffix)
            } else if matches!(asked, Asked::Contents(_)) {
                if let Some(suffix) =
                    self.stored_scalar_suffix(tables, row, watched, budget, concerns)?
                {
                    Some(suffix)
                } else if !matches!(
                    row.stored,
                    Stored::Vacated
                        | Stored::MayChange { .. }
                        | Stored::ViewPayload
                        | Stored::UnknownPayloadWrite { .. }
                ) {
                    self.proved_index_suffix(row, watched, budget)
                } else {
                    None
                }
            } else {
                None
            };
            let Some(beneath) = beneath else {
                if self.row_disjoint_from_watched(row, watched, budget) {
                    return self.reaching_backing_supply(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, row.position - 1),
                        0,
                        budget,
                        concerns,
                    );
                }
                if matches!(row.stored, Stored::Vacated) {
                    if self.vacancy_closed_before_use(references, tables, row, budget, concerns)? {
                        return Ok(self
                            .reaching_backing_supply(
                                references,
                                tables,
                                asked,
                                watched,
                                (row.block, row.position - 1),
                                0,
                                budget,
                                concerns,
                            )?
                            .without_identity());
                    }
                    return Ok(Supply::Direct(Reached::Unestablished));
                }
                // A constructor first establishes its whole case, then its
                // fields at the same operation. Follow earlier stores of that
                // operation before crossing its observation point.
                let earlier = self.log[..row_index]
                    .iter()
                    .enumerate()
                    .rev()
                    .take_while(|(_, previous)| {
                        previous.block == row.block && previous.position == row.position
                    })
                    .find(|(_, previous)| {
                        asked.observed_storage(budget.initialization).ended_by(
                            watched,
                            previous,
                            &budget.crossed_entries,
                        )
                    });
                if let Some((index, _)) = earlier {
                    row_index = index;
                    weakened = true;
                    continue;
                }
                if watched.has_alternatives() {
                    // This row can supply one address without supplying the
                    // others. Let each address find its own last store.
                    let joined = budget.add_equation();
                    for captured in watched.captured_regions() {
                        let supply = self.reaching_backing_supply(
                            references,
                            tables,
                            asked,
                            &captured,
                            (row.block, row.position),
                            0,
                            budget,
                            concerns,
                        )?;
                        budget.add_supply(joined, supply.without_identity());
                    }
                    return Ok(Supply::transfer(joined));
                }
                return Ok(self
                    .reaching_backing_supply(
                        references,
                        tables,
                        asked,
                        watched,
                        (row.block, row.position - 1),
                        0,
                        budget,
                        concerns,
                    )?
                    .without_identity());
            };
            let reached = match (&row.stored, asked) {
                (
                    Stored::MayChange { .. }
                    | Stored::ViewPayload
                    | Stored::UnknownPayloadWrite { .. },
                    _,
                ) => Reached::Unknown,
                (Stored::Vacated, Asked::Contents(_)) => Reached::Unestablished,
                (Stored::Vacated, Asked::Case(..)) => Reached::Unknown,
                (Stored::Vacated, Asked::Window { .. }) => {
                    unreachable!("windows are handled above")
                }
                (Stored::Value(value), Asked::Contents(_)) if beneath.is_empty() => {
                    Reached::Value(*value)
                }
                (Stored::Value(_), _) => Reached::Unknown,
                (Stored::ErasedScalar(index), Asked::Contents(_)) if beneath.is_empty() => {
                    Reached::ErasedTerm(*index)
                }
                (Stored::ErasedScalar(_), _) => Reached::Unknown,
                (Stored::Case(case), Asked::Case(_, excluded)) if beneath.is_empty() => {
                    case_selection(*case, excluded)
                }
                // The payload leaves of a construction have stores of their
                // own, which come after this one; what is left is the sum's
                // discriminator, or a payload of another case.
                (Stored::Case(_), _) => Reached::Unknown,
                // A zero establishment holds the first declared case of every
                // sum of the zero value. The zero operation's fresh destination
                // supplies its type; the checked backing suffix supplies the
                // queried path, independently of a borrowed logical subject.
                (Stored::Zeroed, Asked::Case(_, excluded)) => self
                    .zero_case(row.destination.root, beneath, concerns)?
                    .map_or(Reached::Unknown, |case| case_selection(case, excluded)),
                (Stored::Zeroed, Asked::Contents(_)) => self
                    .zero_scalar(row.destination.root, beneath, concerns)?
                    .map_or(Reached::Unknown, Reached::Zero),
                (Stored::Established, Asked::Contents(_))
                    if let Observations::BytePredicate(predicate) = budget.observations
                        && beneath.is_empty()
                        && let OperationKind::EstablishByteSequenceLiteral {
                            destination,
                            bytes,
                            ..
                        } = &self.operation(row.operation, concerns)?.kind
                        && *destination == row.destination.root
                        && row.destination.segments.is_empty() =>
                {
                    Reached::BytePredicate(predicate.holds_for(bytes))
                }
                (Stored::Established, Asked::Contents(_))
                    if beneath == [Segment::Extent]
                        && matches!(
                            self.operation(row.operation, concerns)?.kind,
                            OperationKind::ByteSequenceSubslice { .. }
                                | OperationKind::ElementViewSubslice { .. }
                                | OperationKind::EstablishByteSequenceLiteral { .. }
                                | OperationKind::EstablishElementView { .. }
                                | OperationKind::EstablishMutableElementView { .. }
                                | OperationKind::EstablishStructuralArray { .. }
                        ) =>
                {
                    Reached::Extent(row.operation)
                }
                (Stored::Established, Asked::Contents(_))
                    if budget.observations == Observations::WholeInput
                        && beneath.is_empty()
                        && row.destination.segments.is_empty() =>
                {
                    Reached::Input(row.destination.root)
                }
                (Stored::Established, Asked::Contents(leaf)) => {
                    let lookup = |candidate: &Lineage| -> Checked<Option<ValueId>> {
                        Ok(self
                            .interned(tables, candidate, concerns)?
                            .and_then(|place| {
                                self.boundaries
                                    .calls
                                    .get(index(row.operation.get()))
                                    .and_then(|values| {
                                        values
                                            .binary_search_by_key(&place, |(place, _)| *place)
                                            .ok()
                                            .map(|found| values[found].1)
                                    })
                            }))
                    };
                    let mut named = if budget.observations != Observations::None {
                        lookup(leaf)?
                    } else {
                        None
                    };
                    // A callee's `ensures` names the storage through the call's
                    // displayed argument place (such as a domain-weakened view).
                    // When that argument uniquely resolves to this exact backing,
                    // the postcondition value supplies the backing's leaf too.
                    if named.is_none()
                        && budget.observations != Observations::None
                        && row.backing.single_place().is_some()
                        && row.destination != row.backing.place
                    {
                        let mut displayed = row.destination.clone();
                        displayed.segments.extend_from_slice(beneath);
                        named = lookup(&displayed)?;
                    }
                    if let Some(named) = named {
                        let supply = Supply::Boundary {
                            value: named,
                            depth: beneath.len(),
                        };
                        return Ok(if weakened {
                            supply.without_identity()
                        } else {
                            supply
                        });
                    } else if row.backing.place.segments.is_empty()
                        && matches!(self.root_kind(leaf.root, concerns)?,
                            StructuralPlaceKind::OperationResult { producer, .. }
                                if producer == row.operation)
                        && self
                            .operation(row.operation, concerns)?
                            .kind
                            .declared_invocation()
                            .is_some()
                    {
                        Reached::Established(beneath.len())
                    } else {
                        Reached::Unknown
                    }
                }
                // Established storage holds the case its names at this
                // call's return stand for. What the callee's `ensures`
                // says of them is a proposition the caller assumes there.
                (Stored::Established, Asked::Case(sum, _)) => {
                    match self.boundaries.call_cases.get(index(row.operation.get())) {
                        Some(names) => {
                            self.named_case(tables, sum, Some(row.operation), names, concerns)?
                        }
                        None => Reached::Unknown,
                    }
                }
                // A window is answered by the row alone, above.
                (Stored::Zeroed | Stored::Established, Asked::Window { .. }) => {
                    return Err(
                        self.foreign(concerns, "a window is followed into a store's contents")
                    );
                }
                (Stored::Moved(source), _) => {
                    let carry_depth = !weakened
                        && budget.observations == Observations::Boundary
                        && matches!(asked, Asked::Contents(_))
                        && !matches!(budget.used, Some(ProgramPoint::BeforeCleanup { .. }))
                        && budget.crossed_entries.get(index(row.block.get())) == Some(&false)
                        && !beneath.is_empty()
                        && beneath.iter().all(|step| {
                            matches!(
                                step,
                                Segment::Field(_) | Segment::Case(_) | Segment::FixedIndex(_)
                            )
                        });
                    let mut leaf = source.clone();
                    leaf.segments.extend_from_slice(beneath);
                    let asked = match asked {
                        Asked::Contents(_) => Asked::Contents(&leaf),
                        Asked::Case(_, excluded) => Asked::Case(&leaf, excluded),
                        Asked::Window { .. } => {
                            return Err(self.foreign(concerns, "a window is followed into a copy"));
                        }
                    };
                    // Follow the source at the transfer's prestate. Only
                    // the operand's own selectors can justify its typing;
                    // the suffix from the destination must be static.
                    let before = row.position - 1;
                    let supply = if carry_depth {
                        let backing =
                            self.backing(references, &leaf, row.block, before, concerns)?;
                        let at = (row.block, before);
                        let depth = self.borrowed_transfer_depth(
                            tables,
                            &leaf,
                            &backing,
                            source,
                            &row.destination,
                            at,
                            concerns,
                        )?;
                        self.reaching_backing_supply(
                            references, tables, asked, &backing, at, depth, budget, concerns,
                        )?
                    } else {
                        self.reaching_supply(
                            references, tables, asked, row.block, before, budget, concerns,
                        )?
                    }
                    .within(beneath.len());
                    return Ok(if weakened {
                        supply.without_identity()
                    } else {
                        supply
                    });
                }
            };
            return Ok(Supply::Direct(if weakened {
                reached.without_identity()
            } else {
                reached
            }));
        }
    }

    /// Follow a branch's Boolean value back to a membership observation in
    /// the same block. Matching a Boolean literal compares against that
    /// literal, so the matching edge can either affirm or refute the test.
    fn membership_test(
        &self,
        tables: &MachineTables,
        (mut value, mut holds): (ValueId, bool),
        block: BlockId,
        concerns: Construct,
    ) -> Checked<Option<(&'a Operation, usize, bool)>> {
        let producer = |value| {
            let origin = tables.values.checked(value, self.machine, concerns)?.origin;
            match origin {
                ValueOrigin::Operation(id) => self.operation(id, concerns).map(Some),
                _ => Ok(None),
            }
        };
        let literal = |value| -> Checked<Option<bool>> {
            Ok(match producer(value)?.map(|operation| &operation.kind) {
                Some(OperationKind::BooleanConstant { value }) => Some(*value),
                _ => None,
            })
        };
        let mut before = usize::MAX;
        while let Some(operation) = producer(value)? {
            let (owner, after) = self
                .graph
                .locate(ProgramPoint::AfterOperation(operation.id))?;
            if owner != block || after >= before {
                return Ok(None);
            }
            before = after;
            match operation.kind {
                OperationKind::StructuralCaseMembership { .. } => {
                    return Ok(Some((operation, after, holds)));
                }
                OperationKind::BooleanNot { operand } => {
                    value = operand;
                    holds = !holds;
                }
                OperationKind::BooleanEqual { left, right } => {
                    let (operand, expected) = match (literal(left)?, literal(right)?) {
                        (Some(expected), None) => (right, expected),
                        (None, Some(expected)) => (left, expected),
                        _ => return Ok(None),
                    };
                    value = operand;
                    holds = holds == expected;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// What taking an edge from `from` into `into` establishes about the
    /// case of `sum`, when it establishes anything.
    /// structural_access.md: "A dominating membership test or dispatch
    /// supplies that fact."
    ///
    /// - An edge of a `StructuralCase` on exactly this place establishes
    ///   its case. When several of its edges enter the block, as into a
    ///   wildcard arm, no one case is established.
    /// - A conditional edge that affirms a membership test of this place
    ///   establishes the case. A refuting edge excludes it. The test must
    ///   stand in the branching block with no intervening write to the sum
    ///   or a place above it.
    ///
    /// A membership whose path crosses a runtime element reads "some
    /// element": it "names no canonical sum and keys no case fact"
    /// (structural_access.md, case observation), so its true edge
    /// establishes nothing either.
    #[allow(clippy::too_many_arguments)]
    fn case_on_edge(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        watched: &Backing,
        excluded: Option<StructuralCaseId>,
        (from, into): (BlockId, BlockId),
        crossed: &[bool],
        concerns: Construct,
    ) -> Checked<Option<Reached>> {
        let sum = &watched.place;
        match &self.block(from)?.terminator {
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } => {
                if self.stored_at(*source, path, concerns)? != *sum {
                    return Ok(None);
                }
                let mut entering = cases.iter().filter(|edge| edge.target == into);
                Ok(entering.next().map(|first| {
                    entering.fold(case_selection(first.case, excluded), |reached, edge| {
                        reached.merge(case_selection(edge.case, excluded))
                    })
                }))
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let taken = match (when_true.target == into, when_false.target == into) {
                    (true, false) => true,
                    (false, true) => false,
                    _ => return Ok(None),
                };
                let Some((
                    Operation {
                        kind: OperationKind::StructuralCaseMembership { source, path, case },
                        ..
                    },
                    after,
                    selected,
                )) = self.membership_test(tables, (*condition, taken), from, concerns)?
                else {
                    return Ok(None);
                };
                let fact = if selected {
                    case_selection(*case, excluded)
                } else if excluded == Some(*case) {
                    Reached::ExcludedCase
                } else {
                    return Ok(None);
                };
                if self.stored_at(*source, path, concerns)? != *sum
                    || sum
                        .segments
                        .iter()
                        .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
                {
                    return Ok(None);
                }
                let tested = self.backing_access(
                    references,
                    sum,
                    from,
                    after
                        .checked_sub(1)
                        .ok_or_else(|| self.foreign(concerns, "a case test has no prestate"))?,
                    concerns,
                )?;
                if !tested.storage.same_single_region(watched)
                    && !(tested.storage.current_subject_contains(watched, crossed)
                        && watched.current_subject_contains(&tested.storage, crossed))
                {
                    return Ok(None);
                }
                let retired = self.log.iter().any(|row| {
                    row.block == from
                        && row.position > after
                        && (Asked::Case(sum, excluded).ended_by(&tested.storage, row, crossed)
                            || tested
                                .pointers
                                .iter()
                                .any(|pointer| overlap(&row.backing, pointer)))
                });
                Ok((!retired).then_some(fact))
            }
            _ => Ok(None),
        }
    }

    /// What the place asked about holds on every path to the point `up_to`
    /// of `block`: the one reaching walk. It answers what a scalar leaf
    /// holds and which case a sum is established as; the two differ only in
    /// which rows end a path and in what an edge can establish.
    /// A helper can change a slice's bytes while keeping its original window.
    /// Preserve a length fact only after proving the same descriptor survives
    /// every normal return through each overlapping loan.
    fn call_preserves_extent(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        asked: Asked<'_>,
        row: &Logged,
        concerns: Construct,
    ) -> Checked<bool> {
        let (Stored::Established, Asked::Contents(leaf)) = (&row.stored, asked) else {
            return Ok(false);
        };
        let Some((Segment::Extent, parent)) = leaf.segments.split_last() else {
            return Ok(false);
        };
        let descriptor = Lineage {
            root: leaf.root,
            segments: parent.to_vec(),
        };
        let operation = self.operation(row.operation, concerns)?;
        if crate::call_contracts::operation_inputs(operation).is_none() {
            return Ok(false);
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let position = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "call observation has no operation position"))?;
        let at = (
            block,
            u32::try_from(position)
                .map_err(|_| self.foreign(concerns, "call observation position exceeds u32"))?,
        );
        let watched = self.backing(references, &descriptor, block, position, concerns)?;
        let mut covered = false;
        let mut boundary_preserves = None;
        for (parameter, argument) in operation.kind.structural_arguments().iter().enumerate() {
            if !matches!(
                argument.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            let actual = self.argument(argument, concerns)?;
            let actual = self.backing(references, &actual, block, position, concerns)?;
            if !overlap(&watched, &actual) {
                continue;
            }
            // Replacing one element leaves its enclosing sequence's length
            // intact. A deeper projection can traverse an embedded descriptor.
            if matches!(
                watched.relative_suffix(&actual, &[]),
                Some([Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }])
            ) {
                covered = true;
                continue;
            }
            let Some(suffix) = actual.relative_suffix(&watched, &[]) else {
                return Ok(false);
            };
            let relative = Lineage {
                root: watched.place.root,
                segments: suffix.to_vec(),
            };
            let Some(relative) = relative.descriptor_location() else {
                return Ok(false);
            };
            let preserves = if matches!(operation.kind, OperationKind::BoundaryCall { .. }) {
                // The boundary contract preserves a whole descriptor's shape;
                // its payload contents still receive the call's write row.
                relative.path.is_empty()
                    && *boundary_preserves.get_or_insert_with(|| {
                        terminal_semantics::descriptor_results::boundary_call_preserves_descriptor_storage(
                            self.module,
                            self.lowered,
                            operation,
                        )
                    })
            } else {
                references
                    .call_preserves_descriptor_storage(self.machine, at, parameter, &relative.path)
                    .map_err(|detail| self.unsupported(concerns, detail))?
            };
            if !preserves {
                return Ok(false);
            }
            covered = true;
        }
        Ok(covered)
    }

    /// Whether `block` is the machine entry or belongs to a control-flow
    /// cycle: at such a block incoming facts do not dominate across backedges,
    /// so head contracts and input inference name the block's entry snapshots.
    fn cuts_incoming_facts(&self, block: BlockId) -> Checked<bool> {
        Ok(block == self.graph.entry() || self.graph.in_cycle(block)?)
    }

    /// Whether a window on a block formal is closed at a point outside the
    /// formal's scope. A block formal names storage only in its own block and
    /// the blocks that block dominates; an edge that passes it on renames it
    /// to the receiving block's formal. Walk forward from the formal's block:
    /// an edge that passes the formal on whole is a whole use that consumes
    /// the window, so the clause is proved there (dependent_values.md,
    /// "Invariant windows"), and the receiving formal's binding establishes a
    /// whole value, so that path ends; an edge into a dominated block keeps
    /// the formal in scope and the walk continues. When the opening write
    /// lies in the walked scope, the asked point does not, and no edge leaves
    /// the scope without passing the formal, every path from the opening
    /// write to the point is closed: a path that never enters the scope never
    /// passed the opening write. Any other shape, including a dispatch arm
    /// that binds the formal, keeps the ordinary walk, which refuses a
    /// backing it cannot name.
    fn window_handed_off(
        &self,
        place: &Lineage,
        opened_by: OperationId,
        (block, up_to): (BlockId, usize),
        used: Option<ProgramPoint>,
        concerns: Construct,
    ) -> Checked<bool> {
        let StructuralPlaceKind::BlockParameter { block: owner, .. } =
            self.root_kind(place.root, concerns)?
        else {
            return Ok(false);
        };
        let used = match used {
            Some(used) => used,
            None => {
                let operations = &self.block(block)?.operations;
                match up_to.min(operations.len()).checked_sub(1) {
                    Some(last) => ProgramPoint::AfterOperation(operations[last].id),
                    None => ProgramPoint::BlockEntry(block),
                }
            }
        };
        let scope = ProgramPoint::BlockEntry(owner);
        if self.graph.dominates(scope, used)? {
            return Ok(false);
        }
        let (opened_in, _) = self.graph.locate(ProgramPoint::AfterOperation(opened_by))?;
        let mut walked = vec![false; self.graph.block_count()];
        let mut pending = vec![owner];
        while let Some(current) = pending.pop() {
            let slot = walked
                .get_mut(index(current.get()))
                .ok_or_else(|| self.foreign(concerns, "a block is outside its machine"))?;
            if std::mem::replace(slot, true) {
                continue;
            }
            let terminator = &self.block(current)?.terminator;
            let successors = terminator.successor_edges();
            let bindings = terminator.successor_block_arguments();
            if successors.len() != bindings.len() {
                return Err(self.foreign(concerns, "an edge has no complete binding roster"));
            }
            // Only a jump's arguments are a whole use that consumes the
            // window (`touches`); a dispatch arm's binding is not.
            let consumes = matches!(terminator, Terminator::Jump { .. });
            for ((edge, into), arguments) in successors.into_iter().zip(bindings) {
                let mut passed = false;
                for argument in arguments.iter().filter(|_| consumes) {
                    let argument = self.argument(argument, Construct::Edge(edge))?;
                    passed |= argument.root == place.root
                        && place.segments.starts_with(&argument.segments);
                }
                if passed {
                    continue;
                }
                if into == owner
                    || !self
                        .graph
                        .dominates(scope, ProgramPoint::BlockEntry(into))?
                {
                    return Ok(false);
                }
                pending.push(into);
            }
        }
        Ok(walked.get(index(opened_in.get())).copied().unwrap_or(false))
    }

    fn reaching(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        (block, up_to): (BlockId, usize),
        trace: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Reached> {
        if let Asked::Window { backing, by, .. } = asked
            && self.window_handed_off(&backing.place, by, (block, up_to), trace.used, concerns)?
        {
            return Ok(Reached::Closed);
        }
        let root =
            self.reaching_supply(references, tables, asked, block, up_to, trace, concerns)?;
        let Supply::Transfer { source, depth, .. } = root else {
            unreachable!("a query is an equation")
        };
        for equation in &mut trace.equations {
            // Entry crossings discovered anywhere in the query retire reads
            // from an earlier iteration, even if we saw the read first.
            if let Reached::Value(value) = equation.seed
                && let Some(owner) = self.observation_block(tables, value, concerns)?
                && trace.crossed_entries[index(owner.get())]
            {
                equation.seed = Reached::Unknown;
                equation.seed_boundary = BoundaryDepth::Local;
            }
        }
        let mut solved = trace.solve(source);
        for position in (0..trace.fallbacks.len()).rev() {
            let fallback = trace.fallbacks[position];
            let arrival = match trace.equations[fallback.upstream].direct {
                Reached::Unknown | Reached::Established(_) => Reached::Value(fallback.value),
                Reached::Extent(producer) if !self.current_extent(producer, trace)? => {
                    Reached::Value(fallback.value)
                }
                other => other,
            };
            trace.equations[fallback.destination].seed =
                trace.equations[fallback.destination].seed.merge(arrival);
            trace.equations[fallback.destination].seed_boundary = trace.equations
                [fallback.destination]
                .seed_boundary
                .merge(trace.equations[fallback.upstream].boundary);
            solved = trace.solve(source);
        }
        trace.boundary = trace.equations[source].boundary.within(depth);
        // A branch may discover a selector's re-entry after another branch
        // already used its store. Retire that query's identity after the
        // complete walk, rather than depending on predecessor visit order.
        if trace
            .selector_entries
            .iter()
            .any(|owner| trace.crossed_entries.get(index(owner.get())) != Some(&false))
        {
            solved = solved.without_identity();
            trace.boundary = BoundaryDepth::Local;
        }
        Ok(match solved.within(depth) {
            Reached::Cycle if matches!(asked, Asked::Window { .. }) => Reached::Unknown,
            Reached::Cycle => Reached::Unestablished,
            reached => reached,
        })
    }

    // The caller has authenticated the provider reference. A scalar write or
    // read names one leaf. A mutable call argument may cover a whole ordinary
    // record if every leaf is an independent provider scalar cell.
    fn provider_scalar_contents(
        &self,
        place: &Lineage,
        concerns: Construct,
        whole_record: bool,
    ) -> Checked<bool> {
        let mut in_referent = false;
        let shape = self.shape_with(place.root, &place.segments, concerns, |shape, segment| {
            if *segment == Segment::Referent {
                in_referent = true;
                return Ok(true);
            }
            if !in_referent {
                return Ok(true);
            }
            if whole_record && !matches!(segment, Segment::Field(_)) {
                return Ok(false);
            }
            let Shape::Typed(owner) = shape else {
                return Ok(false);
            };
            let declaration = self.declaration(*owner, concerns)?;
            Ok(declaration.quotient_carrier.is_none()
                && matches!(declaration.shape, StructuralTypeShape::Record { .. }))
        })?;
        match shape {
            Some(Shape::Scalar(scalar)) => Ok(provider_value_scalar(scalar)),
            Some(Shape::Atomic(cell)) => Ok(cell.is_supported()
                && cell.bounds().is_none()
                && provider_value_scalar(cell.scalar_type())),
            Some(Shape::Typed(owner)) => {
                self.provider_value_type(owner, concerns, whole_record, &mut Vec::new())
            }
            _ => Ok(false),
        }
    }

    fn provider_value_type(
        &self,
        owner: StructuralTypeId,
        concerns: Construct,
        whole_record: bool,
        known: &mut Vec<Option<bool>>,
    ) -> Checked<bool> {
        let declaration = self.declaration(owner, concerns)?;
        if declaration.quotient_carrier.is_some() {
            return Ok(false);
        }
        if let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape {
            return Ok(provider_value_scalar(scalar));
        }
        if let StructuralTypeShape::AtomicCell(cell) = declaration.shape {
            return Ok(cell.is_supported()
                && cell.bounds().is_none()
                && provider_value_scalar(cell.scalar_type()));
        }
        let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
            return Ok(false);
        };
        // Lending plain affine data never copies its owner. A linear claim
        // or executable cleanup still needs the ordinary storage account.
        if !whole_record
            || declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            || declaration.owns_linear_claim
            || declaration.nominal_cleanup.is_some()
            || !declaration.requires.is_empty()
        {
            return Ok(false);
        }
        let slot = index(owner.get());
        if known.len() <= slot {
            known.resize(slot + 1, None);
        }
        if let Some(plain) = known[slot] {
            return Ok(plain);
        }
        // An inline cycle has no finite set of scalar fields.
        known[slot] = Some(false);
        for field in fields {
            if field.relevance.is_erased() {
                return Ok(false);
            }
            match field.field_type {
                StructuralFieldType::Scalar(scalar) if provider_value_scalar(scalar) => {}
                StructuralFieldType::Structural(nested)
                    if self.provider_value_type(nested, concerns, true, known)? => {}
                _ => return Ok(false),
            }
        }
        known[slot] = Some(true);
        Ok(true)
    }

    fn initialized_native_contents(
        &self,
        mut owner: StructuralTypeId,
        tail: &[Segment],
        concerns: Construct,
        stored_reference: impl FnOnce() -> bool,
    ) -> Checked<bool> {
        for (position, step) in tail.iter().enumerate() {
            let declaration = self.declaration(owner, concerns)?;
            if declaration.quotient_carrier.is_some() {
                return Ok(false);
            }
            owner = match (&declaration.shape, step) {
                (StructuralTypeShape::Record { fields, .. }, Segment::Field(id)) => {
                    let Some(field) = fields
                        .iter()
                        .find(|field| field.id == *id && !field.relevance.is_erased())
                    else {
                        return Ok(false);
                    };
                    match field.field_type {
                        StructuralFieldType::Scalar(_) => return Ok(position + 1 == tail.len()),
                        StructuralFieldType::Structural(nested) => nested,
                        _ => return Ok(false),
                    }
                }
                (
                    StructuralTypeShape::FixedArray { element, .. },
                    Segment::FixedIndex(_) | Segment::RuntimeIndex { .. },
                ) => *element,
                _ => return Ok(false),
            };
        }
        let declaration = self.declaration(owner, concerns)?;
        Ok(declaration.quotient_carrier.is_none()
            && match declaration.shape {
                StructuralTypeShape::PrimitiveScalar(_) => true,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::SharedBorrow,
                    ..
                } => stored_reference(),
                _ => false,
            })
    }

    fn reaching_supply(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        block: BlockId,
        up_to: usize,
        budget: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Supply> {
        let original = asked.place();
        // Formation supplies the initialized scalar leaves of T. A stored
        // reference also requires its own current backing at this read.
        if matches!(asked, Asked::Contents(_))
            && let Some(crossing) = original
                .segments
                .iter()
                .rposition(|step| *step == Segment::Referent)
            && matches!(
                budget.used,
                None | Some(ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_))
            )
            && (up_to != usize::MAX || budget.used.is_some())
            && let Some(at) = self.descriptor_position((block, up_to))
            && let Some((referent, _, source)) =
                self.external_referent(references, original, at, concerns)?
        {
            let tail = &original.segments[crossing + 1..];
            let established = match source {
                loans::ExternalReferent::Native => {
                    self.initialized_native_contents(referent, tail, concerns, || {
                        original
                            .descriptor_location()
                            .and_then(|cell| {
                                references.symbolic_source_origins(self.machine, at, &cell)
                            })
                            .is_some_and(|origins| !origins.is_empty())
                    })?
                }
                loans::ExternalReferent::Provider if tail.is_empty() => {
                    let declaration = self.declaration(referent, concerns)?;
                    declaration.quotient_carrier.is_none()
                        && match declaration.shape {
                            StructuralTypeShape::PrimitiveScalar(scalar) => {
                                terminal_semantics::reference_storage_byte_width(scalar).is_some()
                            }
                            StructuralTypeShape::AtomicCell(cell) => {
                                cell.is_supported()
                                    && cell.bounds().is_none()
                                    && terminal_semantics::reference_storage_byte_width(
                                        cell.scalar_type(),
                                    )
                                    .is_some()
                            }
                            _ => false,
                        }
                }
                loans::ExternalReferent::Provider => {
                    original.segments[..crossing]
                        .iter()
                        .chain(tail)
                        .all(|step| matches!(step, Segment::Field(_)))
                        && self.provider_scalar_contents(original, concerns, false)?
                }
            };
            if established {
                let address = budget.add_equation();
                budget.add_supply(
                    address,
                    Supply::Direct(Reached::Established(tail.len() + 1)),
                );
                return Ok(Supply::transfer(address));
            }
        }
        let resolved = match asked {
            // Windows follow their captured storage, even after the original
            // descriptor has expired. Looking up that name again can either
            // lose the debt or redirect it to a different referent.
            Asked::Window { backing, .. } => backing.clone(),
            Asked::Contents(_) | Asked::Case(..) => {
                let cleanup = budget.used.and_then(|point| match point {
                    ProgramPoint::BeforeCleanup {
                        edge,
                        action_ordinal,
                    } => Some((point, edge, action_ordinal)),
                    _ => None,
                });
                if let Some((point, edge, ordinal)) = cleanup
                    && self.graph.locate(point)? == (block, up_to)
                {
                    self.cleanup_backing(references, original, edge, ordinal, concerns)?
                } else {
                    self.backing(references, original, block, up_to, concerns)?
                }
            }
        };
        // A borrowed view's payload is established by whoever lent it. A
        // fixed-array reference to an incoming view's window reads that
        // payload, so its contents are established here too.
        if matches!(asked, Asked::Contents(_))
            && resolved.place == *original
            && let Some(crossing) = original
                .segments
                .iter()
                .position(|segment| *segment == Segment::Referent)
            && let Some(sources) = resolved.captured_argument_sources()
        {
            let mut incoming_views = true;
            for source in sources {
                incoming_views &= matches!(
                    self.root_kind(source, concerns)?,
                    StructuralPlaceKind::Parameter { .. }
                ) && matches!(
                    self.byte_shape(source, &[], concerns)?,
                    StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                );
            }
            if incoming_views {
                let address = budget.add_equation();
                budget.add_supply(
                    address,
                    Supply::Direct(Reached::Established(original.segments.len() - crossing)),
                );
                return Ok(Supply::transfer(address));
            }
        }
        self.reaching_backing_supply(
            references,
            tables,
            asked,
            &resolved,
            (block, up_to),
            0,
            budget,
            concerns,
        )
    }

    /// A partial replacement can preserve an existing whole-array proof. It
    /// cannot establish the other elements. A transfer preserves availability
    /// only if every leaf it supplies was available immediately before it.
    fn partial_write_preserves_initialization(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        row: &Logged,
        concerns: Construct,
    ) -> Checked<bool> {
        match &row.stored {
            Stored::Value(_) | Stored::Zeroed | Stored::Established => Ok(true),
            Stored::Moved(source) => {
                let before = (row.block, row.position - 1);
                let missing = self.any_leaf(
                    source,
                    concerns,
                    references,
                    |_, _| false,
                    |references, leaf| {
                        let mut budget = self.initialization_budget();
                        Ok(self.reaching(
                            references,
                            tables,
                            Asked::Contents(leaf),
                            before,
                            &mut budget,
                            concerns,
                        )? == Reached::Unestablished)
                    },
                )?;
                Ok(!missing)
            }
            _ => Ok(false),
        }
    }

    fn reaching_backing_supply(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        resolved: &Backing,
        (block, up_to): (BlockId, usize),
        rebase_depth: usize,
        budget: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Supply> {
        let original = asked.place();
        let asked = asked.at(&resolved.place);
        let query = match asked {
            Asked::Contents(_) => Some(QueryKind::Contents),
            Asked::Case(_, excluded) => Some(QueryKind::Case(excluded)),
            Asked::Window { .. } => None,
        };
        let key = query.map(|query| ReachingKey {
            point: (block, up_to),
            place: resolved.place.clone(),
            query,
            window: resolved.single_window().cloned().map(Box::new),
        });
        let projection = if original == &resolved.place {
            usize::MAX
        } else {
            rebase_depth
        };
        if let Some(key) = &key
            && let Some(&address) = budget.keys.get(key)
        {
            return Ok(Supply::transfer(address).within(projection));
        }
        let address = budget.add_equation();
        if budget.initialization == Initialization::WholeArray && resolved.single_place().is_none()
        {
            budget.add_supply(address, Supply::Direct(Reached::Unestablished));
            return Ok(Supply::transfer(address));
        }
        if let Some(key) = key {
            budget.keys.insert(key, address);
        }
        // A real cleanup epoch can end this observation before operation
        // stores do. Feed that result into the same equation graph so shared
        // copy traces and initialization still use the ordinary solver.
        if up_to >= self.block(block)?.operations.len()
            && let Some(point) = budget.used
            && let Some(changed) = self.cleanup_at_point(
                asked.observed_storage(budget.initialization),
                resolved,
                block,
                point,
            )?
        {
            budget.add_supply(address, Supply::Direct(changed));
            return Ok(Supply::transfer(address).within(projection));
        }
        // The limit still bounds walks whose projected source keeps changing.
        // Alternative arrivals start with the same remaining depth.
        let remaining = budget.remaining;
        let discovered = (|| {
            budget.remaining = budget
                .remaining
                .checked_sub(1)
                .ok_or_else(|| self.unsupported(concerns, "a chain of copies does not end"))?;
            if budget.used.is_none() {
                budget.used = Some(self.block_point(block, up_to)?);
            }
            if budget.origin_point.is_none() {
                budget.origin_point = Some((block, up_to));
            }
            // Each block is walked whole at most once, so a cycle ends the walk.
            // Allocate `walked` and `pending` only when the query leaves its
            // starting block, so same-block hits allocate nothing.
            let mut walked: Option<Vec<bool>> = None;
            let mut pending: Vec<(BlockId, usize, usize)> = Vec::new();
            let mut next = Some((block, address, up_to));
            while let Some((block, mut destination, up_to)) = next.take().or_else(|| pending.pop())
            {
                // The last row in this block, at or before the point, that ends
                // the path: the latest position, and in one position the later
                // log entry. Scanning in reverse hits it first and stops.
                let mut last: Option<(usize, &Logged)> = None;
                for (index, row) in self.reaching_writes_rev(block, up_to, resolved) {
                    #[cfg(test)]
                    {
                        budget.scanned_rows += 1;
                    }
                    let effective = asked.observed_storage(budget.initialization);
                    let ended = effective.ended_by(resolved, row, &budget.crossed_entries)
                        || matches!(
                            effective,
                            Asked::Window { by, .. }
                                if !matches!(
                                    row.stored,
                                    Stored::Vacated
                                        | Stored::MayChange { .. }
                                        | Stored::ViewPayload
                                        | Stored::UnknownPayloadWrite { .. }
                                ) && self.row_covers_window_at(
                                    row,
                                    resolved,
                                    by,
                                    &budget.crossed_entries,
                                )
                        );
                    if !ended
                        || budget.initialization == Initialization::WholeArray
                            && !row.backing.definitely_contains(resolved)
                            && self.partial_write_preserves_initialization(
                                references, tables, row, concerns,
                            )?
                        || self.call_preserves_extent(references, asked, row, concerns)?
                    {
                        continue;
                    }
                    last = Some((index, row));
                    break;
                }
                if budget.initialization == Initialization::NotAsked
                    && budget.observations == Observations::All
                    && let Asked::Contents(leaf) = asked
                    && let Some(observations) = self.observations_of(block, tables, leaf)
                {
                    let end =
                        observations.partition_point(|observation| observation.position <= up_to);
                    if let Some(observation) = end.checked_sub(1).map(|last| &observations[last])
                        && last.is_none_or(|(_, row)| row.position < observation.position)
                        && !budget.crossed_entries[index(block.get())]
                        && self.read_is_current(observation, block, budget.used, concerns)?
                    {
                        budget.add_supply(
                            destination,
                            Supply::Direct(Reached::Value(observation.value)),
                        );
                        continue;
                    }
                }
                if let Some((index, _)) = last {
                    let supply = self
                        .supplied(references, tables, index, asked, resolved, budget, concerns)?;
                    budget.add_supply(destination, supply);
                    continue;
                }
                if budget.initialization == Initialization::NotAsked
                    && budget.observations == Observations::All
                    && let Asked::Contents(leaf) = asked
                    && !budget.crossed_entries[index(block.get())]
                    && let Some(&entry) = self.observations[index(block.get())].at_entry.get(leaf)
                    && self.graph.dominates(
                        ProgramPoint::BlockEntry(block),
                        budget.used.ok_or_else(|| {
                            self.foreign(concerns, "a storage trace has no use point")
                        })?,
                    )?
                {
                    // A header with a head contract or cycle cuts incoming
                    // facts except its head contract, which names the entry
                    // snapshot, so the snapshot is the value later proofs use.
                    if self.cuts_incoming_facts(block)? {
                        budget.add_supply(destination, Supply::Direct(Reached::Value(entry)));
                        continue;
                    }
                    // Elsewhere, walk incoming arrivals first so uninitialized
                    // paths, single upstream values and current slice
                    // endpoints survive; name the entry snapshot only when
                    // initialized arrivals share no upstream identity.
                    let upstream = budget.add_equation();
                    budget.fallbacks.push(EntryFallback {
                        upstream,
                        destination,
                        value: entry,
                    });
                    destination = upstream;
                }
                // A block formal is a new owner of the selected edge's actual
                // value. Follow that exact region before the edge consumes it;
                // do not invent initial contents or pick one predecessor's value.
                if let StructuralPlaceKind::BlockParameter {
                    block: owner,
                    position,
                } = self.root_kind(asked_root(asked), concerns)?
                    && owner == block
                {
                    let target = self.block(block)?;
                    let position = usize::try_from(position).map_err(|_| {
                        self.foreign(concerns, "a block formal position exceeds usize")
                    })?;
                    let parameter =
                        target.structural_parameters.get(position).ok_or_else(|| {
                            self.foreign(concerns, "a block formal is outside its telescope")
                        })?;
                    if parameter.place != asked_root(asked)
                        || usize::try_from(parameter.position).ok() != Some(position)
                    {
                        return Err(self.foreign(concerns, "a block formal has another owner"));
                    }
                    // A transfer establishes a whole value, as a whole store
                    // closes any window on the destination. A window on its
                    // source is owed at the edge's ordinary consumption point.
                    if matches!(asked, Asked::Window { .. }) {
                        budget.add_supply(destination, Supply::Direct(Reached::Closed));
                        continue;
                    }
                    budget.crossed_entries[index(block.get())] = true;
                    self.visit_incoming_storage(
                        target,
                        position,
                        concerns,
                        |predecessor, actual| {
                            let mut source = actual.clone();
                            let beneath = &asked.place().segments;
                            source.segments.extend_from_slice(beneath);
                            let asked = match asked {
                                Asked::Contents(_) => Asked::Contents(&source),
                                Asked::Case(_, excluded) => Asked::Case(&source, excluded),
                                Asked::Window { .. } => {
                                    unreachable!("windows close at the binding")
                                }
                            };
                            let supply = self
                                .reaching_supply(
                                    references,
                                    tables,
                                    asked,
                                    predecessor,
                                    usize::MAX,
                                    budget,
                                    concerns,
                                )?
                                .within(beneath.len());
                            budget.add_supply(destination, supply);
                            Ok(())
                        },
                    )?;
                    continue;
                }
                if block == self.graph.entry() {
                    let supply = match (asked, self.root_kind(asked_root(asked), concerns)?) {
                        // A path that never passed the opening write.
                        (Asked::Window { .. }, _) => Supply::Direct(Reached::Closed),
                        // A formal arrives with its declared type established.
                        // A selected field need not name one entry value,
                        // especially when its index changes in a ranked loop.
                        (Asked::Contents(leaf), StructuralPlaceKind::Parameter { .. }) => {
                            let depth = leaf.segments.len();
                            if budget.observations == Observations::WholeInput && depth == 0 {
                                Supply::Direct(Reached::Input(leaf.root))
                            } else if budget.observations == Observations::WholeInput
                                && let Some(exact) = self.interned(tables, leaf, concerns)?
                            {
                                Supply::Direct(Reached::InputProjection(exact))
                            } else if budget.observations == Observations::None {
                                Supply::Direct(Reached::Established(depth))
                            } else {
                                self.interned(tables, leaf, concerns)?
                                    .and_then(|place| {
                                        self.boundaries.entry.get(index(place.get())).copied()
                                    })
                                    .flatten()
                                    .map_or(Supply::Direct(Reached::Established(depth)), |value| {
                                        Supply::Boundary { value, depth }
                                    })
                            }
                        }
                        // A formal holds at entry the case its entry names
                        // stand for, and what the machine's own `requires`
                        // says of them is assumed there. Other storage
                        // holds nothing at entry; that it holds nothing is
                        // the contents question's answer to give.
                        (Asked::Case(sum, _), _) => Supply::Direct(self.named_case(
                            tables,
                            sum,
                            None,
                            &self.boundaries.entry_cases,
                            concerns,
                        )?),
                        (
                            Asked::Contents(_),
                            StructuralPlaceKind::BlockParameter { .. }
                            | StructuralPlaceKind::Result
                            | StructuralPlaceKind::OperationResult { .. }
                            | StructuralPlaceKind::ByteSequenceLiteral { .. }
                            | StructuralPlaceKind::ProviderAttachment { .. }
                            | StructuralPlaceKind::TrivialAffineLocal { .. },
                        ) => Supply::Direct(Reached::Unestablished),
                    };
                    budget.add_supply(destination, supply);
                }
                budget.crossed_entries[index(block.get())] = true;
                let predecessors = self.graph.predecessors(block)?;
                for (position, predecessor) in predecessors.iter().enumerate() {
                    // A block that enters by two edges is listed twice; ask
                    // it once, at its first listing.
                    if predecessors[..position].contains(predecessor) {
                        continue;
                    }
                    if let Some(changed) = self.cleanup_arrival(
                        asked.observed_storage(budget.initialization),
                        resolved,
                        *predecessor,
                        block,
                    )? {
                        budget.add_supply(destination, Supply::Direct(changed));
                        continue;
                    }
                    if budget.use_case_edges
                        && let Asked::Case(_, excluded) = asked
                        && let Some(selected) = self.case_on_edge(
                            references,
                            tables,
                            resolved,
                            excluded,
                            (*predecessor, block),
                            &budget.crossed_entries,
                            concerns,
                        )?
                    {
                        budget.add_supply(destination, Supply::Direct(selected));
                        continue;
                    }
                    let walked =
                        walked.get_or_insert_with(|| vec![false; self.graph.block_count()]);
                    let slot = walked.get_mut(index(predecessor.get())).ok_or_else(|| {
                        self.foreign(
                            Construct::Block(*predecessor),
                            "an edge leaves a block past the end",
                        )
                    })?;
                    if !std::mem::replace(slot, true) {
                        pending.push((*predecessor, destination, usize::MAX));
                    }
                }
            }
            Ok(())
        })();
        budget.remaining = remaining;
        discovered?;
        Ok(Supply::transfer(address).within(projection))
    }

    /// The case a sum holds where it still holds what it held at a storage
    /// boundary and nothing structural says which case that is: the case its
    /// names at that boundary stand for, when stage 05 named them. The query
    /// may ask for one case's exclusion; the names answer that too, so the
    /// boundary's answer is the same for every query of this sum.
    fn named_case(
        &self,
        tables: &MachineTables,
        sum: &Lineage,
        after: Option<OperationId>,
        names: &[CaseName],
        concerns: Construct,
    ) -> Checked<Reached> {
        let Some(place) = self.interned(tables, sum, concerns)? else {
            return Ok(Reached::Unknown);
        };
        let first = names.partition_point(|name| name.place < place);
        let named = names.get(first).is_some_and(|name| name.place == place);
        Ok(if named {
            Reached::NamedCase { place, after }
        } else {
            Reached::Unknown
        })
    }

    fn budget(&self) -> Reaching {
        Reaching {
            keys: BTreeMap::new(),
            equations: Vec::new(),
            fallbacks: Vec::new(),
            boundary: BoundaryDepth::Cycle,
            initialization: Initialization::NotAsked,
            observations: Observations::None,
            selected_payload_case: None,
            use_case_edges: true,
            remaining: self.boundaries.reaching_budget,
            crossed_entries: vec![false; self.graph.block_count()],
            selector_entries: Vec::new(),
            used: None,
            origin_point: None,
            checking_vacancy_closure: false,
            #[cfg(test)]
            scanned_rows: 0,
        }
    }

    fn with_index_relations<R>(
        &self,
        f: impl FnOnce(&terminal_semantics::plain_affine::IndexRelations) -> R,
    ) -> R {
        let relations = self
            .index_relations
            .get_or_init(|| terminal_semantics::plain_affine::IndexRelations::new(self.lowered));
        f(relations)
    }

    fn row_disjoint_from_watched(
        &self,
        row: &Logged,
        watched: &Backing,
        budget: &Reaching,
    ) -> bool {
        use terminal_semantics::plain_affine::IndexRelation;
        let Some(use_point) = budget.used else {
            return false;
        };
        let Ok((use_block, _)) = self.graph.locate(use_point) else {
            return false;
        };
        let Some((left, right)) = single_inline_regions(&row.backing, watched) else {
            return false;
        };
        if !left
            .segments
            .iter()
            .chain(&right.segments)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return false;
        }
        self.with_index_relations(|relations| {
            for segment in &left.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        row.block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for segment in &right.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        use_block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for (a, b) in left.segments.iter().zip(&right.segments) {
                if let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                {
                    if relations.relation(use_block, s1, s2) == IndexRelation::NotEqual {
                        return true;
                    }
                } else if a != b {
                    return false;
                }
            }
            false
        })
    }

    fn proved_index_suffix<'b>(
        &self,
        row: &Logged,
        watched: &'b Backing,
        budget: &Reaching,
    ) -> Option<&'b [Segment]> {
        use terminal_semantics::plain_affine::IndexRelation;
        let use_point = budget.used?;
        let (use_block, _) = self.graph.locate(use_point).ok()?;
        let (written, goal) = single_inline_regions(&row.backing, watched)?;
        if written.segments.len() > goal.segments.len() {
            return None;
        }
        let goal_prefix = &goal.segments[..written.segments.len()];
        if !written
            .segments
            .iter()
            .chain(goal_prefix)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return None;
        }
        let matched = self.with_index_relations(|relations| {
            for segment in &written.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        row.block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for segment in goal_prefix {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(
                        *selector,
                        use_block,
                        use_block,
                        &budget.crossed_entries,
                    )
                {
                    return false;
                }
            }
            for (a, b) in written.segments.iter().zip(goal_prefix) {
                if a == b {
                    continue;
                }
                let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                else {
                    return false;
                };
                if relations.relation(use_block, s1, s2) != IndexRelation::Equal {
                    return false;
                }
            }
            true
        });
        matched.then(|| &goal.segments[written.segments.len()..])
    }

    fn row_covers_window_at(
        &self,
        row: &Logged,
        target: &Backing,
        by: OperationId,
        crossed: &[bool],
    ) -> bool {
        use terminal_semantics::plain_affine::IndexRelation;
        let Ok((target_block, _)) = self.graph.locate(ProgramPoint::AfterOperation(by)) else {
            return false;
        };
        let Some((written, goal)) = single_inline_regions(&row.backing, target) else {
            return false;
        };
        if written.segments.len() > goal.segments.len() {
            return false;
        }
        let goal_prefix = &goal.segments[..written.segments.len()];
        if !written
            .segments
            .iter()
            .chain(goal_prefix)
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return false;
        }
        self.with_index_relations(|relations| {
            for segment in goal_prefix {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(*selector, target_block, row.block, crossed)
                {
                    return false;
                }
            }
            for segment in &written.segments {
                if let Segment::RuntimeIndex { selector } = segment
                    && !relations.same_evaluation(*selector, row.block, row.block, crossed)
                {
                    return false;
                }
            }
            for (a, b) in written.segments.iter().zip(goal_prefix) {
                if a == b {
                    continue;
                }
                let (Some(s1), Some(s2)) = (backing_index_selector(a), backing_index_selector(b))
                else {
                    return false;
                };
                if relations.relation(row.block, s1, s2) != IndexRelation::Equal {
                    return false;
                }
            }
            true
        })
    }

    fn vacancy_closed_before_use(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        row: &Logged,
        budget: &Reaching,
        concerns: Construct,
    ) -> Checked<bool> {
        if budget.checking_vacancy_closure {
            return Ok(false);
        }
        let Some((use_block, use_up_to)) = budget.origin_point else {
            return Ok(false);
        };
        if !row.backing.has_runtime_index() {
            return Ok(false);
        }
        let mut sub = self.budget();
        sub.checking_vacancy_closure = true;
        sub.used = budget.used;
        sub.origin_point = budget.origin_point;
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: &row.backing,
                by: row.operation,
                restored: &[],
            },
            (use_block, use_up_to),
            &mut sub,
            concerns,
        )? == Reached::Closed)
    }

    fn provenance_budget(&self) -> Reaching {
        Reaching {
            observations: Observations::Boundary,
            ..self.budget()
        }
    }

    pub(crate) fn snapshot_budget(&self) -> Reaching {
        Reaching {
            observations: Observations::All,
            ..self.budget()
        }
    }

    fn initialization_budget(&self) -> Reaching {
        // Reads supply snapshots rather than initialize storage. Suppress
        // their observations and project away identity from the same solver.
        Reaching {
            initialization: Initialization::Leaf,
            ..self.budget()
        }
    }

    fn current_extent(&self, producer: OperationId, trace: &Reaching) -> Checked<bool> {
        let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        Ok(!trace.crossed_entries[index(owner.get())])
    }

    /// A locally constructed package can retain the original concrete callable
    /// SSA value. Its checked projection transports that exact initializer into
    /// the opening. This transport gives the proof solver no scalar equality.
    fn reads_constructed_package_descriptor(
        &self,
        references: &DescriptorAnalysis<'_>,
        read: &Operation,
        held: &ScalarTerm,
    ) -> bool {
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Callable(contract),
        } = held
        else {
            return false;
        };
        let Some(sites) = references.checked_package_sites(self.module) else {
            return false;
        };
        let Some(field) = sites.projected_field(self.machine, read.id) else {
            return false;
        };
        sites.admits_descriptor(self.module, self.machine, read.id, *contract)
            && self.lowered.operations().any(|operation| {
                let OperationKind::EstablishRecord { fields } = &operation.kind else {
                    return false;
                };
                sites
                    .field_type(self.machine, operation.id, field)
                    .and_then(terminal_psi::StructuralFieldType::scalar_type)
                    == Some(ScalarType::Callable(*contract))
                    && fields.iter().any(|member| {
                        member.field == field
                            && matches!(
                                member.value,
                                terminal_psi::RecordFieldValue::Scalar { value, .. } if value == *id
                            )
                    })
            })
    }

    /// The equation a read establishes on its normal successor:
    /// `read == v` when `v` is the one value its place holds on every path
    /// to it, else none.
    pub(crate) fn read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Option<Proposition>> {
        if matches!(operation.kind, OperationKind::FixedArrayLength { .. }) {
            return self
                .fixed_array_length_equation(tables, operation)
                .map(Some);
        }
        if let OperationKind::StorageAlignment { source } = &operation.kind {
            let concerns = Construct::Operation(operation.id);
            let result = operation
                .result
                .scalar_ref()
                .ok_or_else(|| self.foreign(concerns, "storage alignment has no scalar result"))?;
            let read = if let Some(value) =
                self.known_alignment_term(source.place, &source.path, result.scalar_type)
            {
                Some(value)
            } else {
                let place = self.argument(source, concerns)?;
                self.alignment_term(tables, &place, &[], result.scalar_type)?
            };
            return Ok(read.map(|term| {
                Proposition::Equal(ScalarTerm::value(result.id, result.scalar_type), term)
            }));
        }
        if matches!(operation.kind, OperationKind::ByteSequencePredicate { .. }) {
            return self.stable_byte_predicate_equation(references, tables, operation);
        }
        if let OperationKind::StructuralCaseMembership { source, path, case } = &operation.kind {
            return self.membership_equation(references, tables, operation, *source, path, *case);
        }
        let concerns = Construct::Operation(operation.id);
        let Some(source) = self.read_source(operation)? else {
            return Ok(None);
        };
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a read has no point before it"))?;
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a read has no scalar result"))?;
        let leaf = match source {
            read_observations::ReadSource::Place(leaf) => {
                if self.interned(tables, &leaf, concerns)?.is_none() {
                    return Err(self.foreign(
                        concerns,
                        "a read names a projection the place table does not hold",
                    ));
                }
                leaf
            }
            read_observations::ReadSource::View(access) => {
                let Some(cell) =
                    self.captured_access_cell(references, tables, &access, (block, before))?
                else {
                    return self.entry_input_read_equation(
                        references,
                        tables,
                        &access.selected,
                        result.id,
                        result.scalar_type,
                        (block, before),
                        concerns,
                    );
                };
                cell
            }
        };
        let mut budget = self.snapshot_budget();
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&leaf),
            (block, before),
            &mut budget,
            concerns,
        )?;
        if let Reached::Extent(producer) = reached {
            return self.extent_equation(references, tables, operation, producer, &budget);
        }
        let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)? else {
            return self.entry_input_read_equation(
                references,
                tables,
                &leaf,
                result.id,
                result.scalar_type,
                (block, before),
                concerns,
            );
        };
        if held_type != result.scalar_type {
            if terminal_semantics::packages::projects_stored_callable(
                self.module,
                self.lowered,
                operation,
                held_type,
            ) || self.reads_constructed_package_descriptor(references, operation, &held)
            {
                return Ok(None);
            }
            return Err(self.unsupported(
                concerns,
                "a place holds a value of another type than its read",
            ));
        }
        // Opaque code is transported by the typed storage operation, not
        // by mathematical equality or a proof address literal.
        if matches!(held_type, ScalarType::Callable(_)) {
            return Ok(None);
        }
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            held,
        )))
    }

    /// Relate an executed runtime-indexed read of an unchanged input to the
    /// logical `StructuralRead` observation over that input. This runs after
    /// the read's own bounds and readable-access obligations, and yields
    /// `None` once any write can reach a `@mutable` input or behind a
    /// provider referent.
    #[allow(clippy::too_many_arguments)]
    fn entry_input_read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        result_id: ValueId,
        result_type: ScalarType,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        if matches!(result_type, ScalarType::Callable(_))
            || !leaf
                .segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        {
            return Ok(None);
        }
        if let Some(at) = self.descriptor_position(point)
            && self
                .provider_referent(references, leaf, at, concerns)?
                .is_some()
        {
            return Ok(None);
        }
        let whole_root = |root: PlaceId, references: &mut DescriptorAnalysis<'a>| {
            let mut trace = self.budget();
            trace.observations = Observations::WholeInput;
            self.reaching(
                references,
                tables,
                Asked::Contents(&Lineage {
                    root,
                    segments: Vec::new(),
                }),
                point,
                &mut trace,
                concerns,
            )
        };
        let reached = whole_root(leaf.root, references)?;
        let contents = if reached == Reached::Input(leaf.root) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        if let Some(term) = self.entry_read(tables, leaf, &[], result_type, contents) {
            return Ok(Some(Proposition::Equal(
                ScalarTerm::value(result_id, result_type),
                term,
            )));
        }
        let Reached::Input(source) = reached else {
            return Ok(None);
        };
        if source == leaf.root {
            return Ok(None);
        }
        let source_reached = whole_root(source, references)?;
        let source_contents = if source_reached == Reached::Input(source) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        let rebased = Lineage {
            root: source,
            segments: leaf.segments.clone(),
        };
        Ok(self
            .entry_read(tables, &rebased, &[], result_type, source_contents)
            .map(|term| Proposition::Equal(ScalarTerm::value(result_id, result_type), term)))
    }

    /// A sum holds exactly one of its declared cases, so of the names one
    /// boundary gives the cases of one sum, exactly one is true: one of them
    /// holds, and each excludes the others. Each premise is available where
    /// its names are bound: at entry, by the formal's declared type, and on a
    /// call's normal continuation, by what the call establishes.
    pub(crate) fn case_name_premises<'s>(
        &'s self,
        tables: &MachineTables,
    ) -> Checked<impl Iterator<Item = (ProgramPoint, Option<OperationId>, Proposition)> + use<'s>>
    {
        let mut validated = Vec::new();
        let boundaries = std::iter::once((None, self.boundaries.entry_cases.as_slice())).chain(
            self.boundaries
                .call_cases
                .iter()
                .enumerate()
                .map(|(position, names)| (Some(position), names.as_slice())),
        );
        for (call, names) in boundaries.filter(|(_, names)| !names.is_empty()) {
            let after = call
                .map(|position| {
                    u64::try_from(position + 1)
                        .ok()
                        .and_then(OperationId::new)
                        .ok_or_else(|| {
                            self.foreign(Construct::Machine, "a case name's call has no identity")
                        })
                })
                .transpose()?;
            let point = match after {
                None => ProgramPoint::BlockEntry(self.graph.entry()),
                Some(call) => ProgramPoint::AfterOperation(call),
            };
            for sum in names.chunk_by(|left, right| left.place == right.place) {
                let concerns = Construct::Value(sum[0].value);
                let place = lineage(self.machine, &tables.places, sum[0].place)?;
                let Shape::Typed(sum_type) = self.shape(&place, concerns)? else {
                    return Err(self.foreign(concerns, "a case name of storage that is no sum"));
                };
                let StructuralTypeShape::Sum { cases } =
                    &self.declaration(sum_type, concerns)?.shape
                else {
                    return Err(self.foreign(concerns, "a case name of storage that is no sum"));
                };
                // Stage 05 names every declared case or none.
                if cases.len() != sum.len() {
                    return Err(self.foreign(concerns, "a sum's case names omit a declared case"));
                }
            }
            validated.push((point, after, names));
        }
        // Validate all boundaries before publishing knowledge. Borrow their names
        // so the proposition table can take each tree as soon as it is built.
        Ok(validated.into_iter().flat_map(|(point, after, names)| {
            names
                .chunk_by(|left, right| left.place == right.place)
                .flat_map(sum_case_premises)
                .map(move |premise| (point, after, premise))
        }))
    }

    /// Relate a membership result to the case held at the point of the
    /// observation. A known case determines a Boolean even when the caller
    /// returns the result directly. A boundary name tracks an unknown case.
    fn membership_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        source: PlaceId,
        path: &[StructuralPathSegment],
        case: StructuralCaseId,
    ) -> Checked<Option<Proposition>> {
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a membership test has no scalar result"))?;
        let sum = self.stored_at(source, path, concerns)?;
        if sum
            .segments
            .iter()
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return Ok(None);
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let up_to = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a membership test has no point before it"))?;
        let mut held = Held {
            point: None,
            storage: self,
            references,
            tables,
            place: &sum,
            block,
            up_to,
            concerns,
        };
        let observed = match held.case_at(&sum, case)? {
            Some(CaseAnswer::Named(name)) => ScalarTerm::value(name, ScalarType::Boolean),
            Some(CaseAnswer::Holds(truth)) => ScalarTerm::Boolean(truth),
            None => return Ok(None),
        };
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            observed,
        )))
    }

    /// What a read learns from the type of the storage it reads: each
    /// `requires` clause of a data type the leaf lies in, stated on the
    /// read's fresh value (`Storage::premises`).
    pub(crate) fn read_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        let mut premises = self.byte_read_predicate_premises(references, tables, operation)?;
        premises.extend(self.scalar_domain_read_premises(operation)?);
        let Some(leaf) = self.read_leaf(operation)? else {
            return Ok(premises);
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a read has no scalar result"))?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a read has no point before it"))?;
        premises.extend(self.premises(
            references,
            tables,
            &leaf,
            (result.id, result.scalar_type, None),
            (block, before),
            concerns,
        )?);
        Ok(premises)
    }

    /// A read of scalar storage declared in a domain, such as an element of
    /// `[u8 in Mark; 4]`, yields a member of that domain, so the domain's
    /// predicate holds of the value read, whichever element a runtime index
    /// selects. structural_access.md: "A validated field read or
    /// selected-case payload copy instantiates that invariant on its fresh
    /// scalar snapshot".
    ///
    /// Formation's qualification check (`scalar_qualifications`) has already
    /// held each of these reads to its storage's declared domains and every
    /// write of that storage to the same domains, and a value enters a
    /// predicate domain only where its predicate was proved. A domain
    /// without a predicate adds nothing.
    fn scalar_domain_read_premises(&self, operation: &Operation) -> Checked<Vec<Proposition>> {
        use terminal_semantics::scalar_qualifications::{qualification_domains, scalar_domain};
        if !matches!(
            operation.kind,
            OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanStructuralField { .. }
        ) {
            return Ok(Vec::new());
        }
        let Some(result) = operation.result.scalar_ref() else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Operation(operation.id);
        let domains = qualification_domains(self.module, result.qualifications)
            .ok_or_else(|| self.foreign(concerns, "a read names an absent qualification set"))?;
        let all = &self.module.types.scalar_qualifications.domains;
        let mut premises = Vec::new();
        for id in domains {
            let closure = scalar_domain(self.module, *id)
                .and_then(|domain| domain.required_domain_closure(all))
                .ok_or_else(|| self.foreign(concerns, "a read names an absent domain"))?;
            for domain in closure {
                let Some(predicate) = &domain.predicate else {
                    continue;
                };
                let mut proposition = predicate.proposition.clone();
                proposition.remap_value_ids(|_| result.id);
                if !premises.contains(&proposition) {
                    premises.push(proposition);
                }
            }
        }
        Ok(premises)
    }

    /// What one scalar observation of `leaf` learns from the types of the
    /// storage it lies in: each `requires` clause of a data type the leaf
    /// lies in, stated on the observed value `observed`, with every name of
    /// the clause read at the point `at` (a block and a position in it, as
    /// `Graph::locate` orders points). structural_access.md: "A validated
    /// field read or selected-case payload copy instantiates that invariant
    /// on its fresh scalar snapshot; other fields and unselected cases
    /// provide no premise. The snapshot survives later writes".
    ///
    /// A clause is stated only when both hold.
    ///
    /// - What the leaf holds arrived, on every path, inside a value another
    ///   machine established: a formal's entry content, however it was
    ///   copied since, or a leaf of the root a call returned. The clause
    ///   must belong to a type inside that value, on the path from its
    ///   root to the leaf. dependent_values.md: "no
    ///   consumption sees the value outside its required domain", and a
    ///   call and a return each consume the value they pass. A leaf this
    ///   machine wrote gets no premise here: its `DataDomain` obligation
    ///   proved the clause of the written value where it was written, and
    ///   the read equation names that value, so a store that broke the
    ///   clause can never lend it to a later read.
    /// - The clause names that one leaf and no other. A clause that relates
    ///   it to a sibling cannot be stated on one read's value; it is known
    ///   instead of the values the record arrived with
    ///   (`Storage::entry_type_premises`), which the read equation reaches
    ///   while no store intervenes. A case
    ///   the clause tests must be established at `at` by structure, on the
    ///   place the observation goes through (a copy of what arrived, or
    ///   the place it arrived in): by a construction, a dominating true
    ///   edge of a membership test, or the dispatch edge that entered the
    ///   block.
    ///
    /// A clause that cannot be stated is no premise; nothing is assumed in
    /// its place. A clause that structure alone decides adds nothing and is
    /// left out.
    fn premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        observed: (ValueId, ScalarType, Option<StructuralCaseId>),
        at: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Vec<Proposition>> {
        let (block, before) = at;
        let (observed, scalar_type, selected_case) = observed;
        // Follow the storage to the value that was established. Named
        // contents retain their original path. With no single name, the
        // trace retains only the part of the current path established on
        // every arrival, inside the value supplied by another machine.
        let mut budget = self.provenance_budget();
        budget.selected_payload_case = selected_case;
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(leaf),
            (block, before),
            &mut budget,
            concerns,
        )?;
        let shared = match budget.boundary {
            BoundaryDepth::Established(depth) => Some(depth),
            BoundaryDepth::Cycle | BoundaryDepth::Local => None,
        };
        let arrived = match reached {
            Reached::Established(depth) => leaf
                .segments
                .len()
                .checked_sub(depth)
                .map(|start| (leaf.clone(), start, depth)),
            Reached::Unknown => shared.and_then(|depth| {
                leaf.segments
                    .len()
                    .checked_sub(depth)
                    .map(|start| (leaf.clone(), start, depth))
            }),
            Reached::Value(held) => {
                match tables.values.checked(held, self.machine, concerns)?.origin {
                    ValueOrigin::StorageContent { place, after } => {
                        let arrived = lineage(self.machine, &tables.places, place)?;
                        let start = match after {
                            None if matches!(
                                self.root_kind(arrived.root, concerns)?,
                                StructuralPlaceKind::Parameter { .. }
                            ) =>
                            {
                                Some(0)
                            }
                            None => None,
                            Some(call) => Some(
                                self.call_content_boundary(tables, call, &arrived, concerns)?
                                    .segments
                                    .len(),
                            ),
                        };
                        start
                            .zip(shared)
                            .map(|(start, shared)| (arrived, start, shared))
                    }
                    ValueOrigin::MachineParameter { .. }
                    | ValueOrigin::MachineResult
                    | ValueOrigin::BlockParameter { .. }
                    | ValueOrigin::Operation(_)
                    | ValueOrigin::StorageCase { .. } => None,
                }
            }
            Reached::Case(_)
            | Reached::NamedCase { .. }
            | Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::ExcludedCase
            | Reached::Zero(_)
            | Reached::ErasedTerm(_)
            | Reached::Extent(_)
            | Reached::BytePredicate(_)
            | Reached::Unestablished
            | Reached::Cycle
            | Reached::Open
            | Reached::Closed => None,
        };
        let Some((arrived, start, shared)) = arrived else {
            return Ok(Vec::new());
        };
        let mut premises = Vec::new();
        for length in (start..arrived.segments.len()).rev() {
            let owner = Lineage {
                root: arrived.root,
                segments: arrived.segments[..length].to_vec(),
            };
            let Shape::Typed(structural_type) = self.shape(&owner, concerns)? else {
                continue;
            };
            // The same value of that type as the observation reaches it: the
            // prefix of `leaf` as far above it as `owner` is above `arrived`
            // (a copy keeps the path beneath the place it copies). Which
            // case it holds is asked of this place, because a dispatch or a
            // test on the copy establishes it there, and the root the value
            // arrived in may have been written since. A type above the
            // observed storage has no such place.
            let beneath = arrived.segments.len() - length;
            let selected = (beneath <= shared)
                .then(|| leaf.segments.len().checked_sub(beneath))
                .flatten()
                .map(|kept| Lineage {
                    root: leaf.root,
                    segments: leaf.segments[..kept].to_vec(),
                });
            for clause in self.clauses_of(structural_type, concerns)? {
                let mut bindings = Observed {
                    held: Held {
                        point: None,
                        storage: self,
                        references,
                        tables,
                        place: &owner,
                        block,
                        up_to: before,
                        concerns,
                    },
                    selected: selected.as_ref(),
                    leaf: &arrived,
                    result: ScalarTerm::value(observed, scalar_type),
                    scalar_type,
                };
                match crate::substitute_observed_premise(clause, &mut bindings) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(unbound) => return Err(unbound.refusal(self.machine, concerns)),
                }
            }
        }
        Ok(premises)
    }

    /// The payload parameters a dispatch binds, one per payload field of
    /// each edge: the edge, the parameter of its arm's block and the
    /// payload leaf it is bound from. Empty for any other terminator.
    fn bound_payloads(&self, block: &Block) -> Checked<Vec<BoundPayload<'a>>> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Block(block.id);
        let subject = self.stored_at(*source, path, concerns)?;
        let mut bound = Vec::new();
        for edge in cases {
            let target = self.block(edge.target)?;
            for (position, field) in edge.payload_fields.iter().enumerate() {
                let parameter = target.parameters.get(position).ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "a payload field has no parameter in its arm's block",
                    )
                })?;
                let mut leaf = subject.clone();
                leaf.segments.push(Segment::Case(edge.case));
                leaf.segments.push(Segment::Field(*field));
                bound.push(BoundPayload {
                    edge: edge.edge,
                    case: edge.case,
                    target: edge.target,
                    leaf,
                    parameter,
                });
            }
        }
        Ok(bound)
    }

    /// An edge for a different tag cannot run when the same storage holds
    /// one known case on every arrival at the dispatch.
    pub(crate) fn excluded_dispatch_cases(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
    ) -> Checked<Vec<(EdgeId, StructuralCaseId)>> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Block(block.id);
        let subject = self.stored_at(*source, path, concerns)?;
        if subject
            .segments
            .iter()
            .any(|part| matches!(part, Segment::RuntimeIndex { .. }))
        {
            return Ok(Vec::new());
        }
        let Reached::Case(selected) = self.reaching(
            references,
            tables,
            Asked::Case(&subject, None),
            (block.id, usize::MAX),
            &mut self.budget(),
            concerns,
        )?
        else {
            return Ok(Vec::new());
        };
        Ok(cases
            .iter()
            .filter(|edge| edge.case != selected)
            .map(|edge| (edge.edge, selected))
            .collect())
    }

    /// What a dispatch binds on one of its edges: each payload parameter of
    /// the target block equal to the one value its payload leaf holds on
    /// every path to the dispatch, when there is one. The same answer a
    /// payload read would get, for the form in which a dispatch delivers a
    /// payload (control_flow.md: "Selected payload fields become scalar
    /// parameters on that case's edge before cleanup.").
    /// A dispatch on a sum that still holds the case it held at a storage
    /// boundary selects, on each edge, the case that boundary's name of the
    /// edge's case says it holds, so what a clause states over the names is
    /// known in each arm: `(result in Result::Err) || P(result.value)` leaves
    /// `P` in the `Ok` arm.
    pub(crate) fn dispatch_case_names(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
    ) -> Checked<Vec<(EdgeId, Proposition)>> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Block(block.id);
        let subject = self.stored_at(*source, path, concerns)?;
        if subject
            .segments
            .iter()
            .any(|part| matches!(part, Segment::RuntimeIndex { .. }))
        {
            return Ok(Vec::new());
        }
        let Reached::NamedCase { place, after } = self.reaching(
            references,
            tables,
            Asked::Case(&subject, None),
            (block.id, usize::MAX),
            &mut self.budget(),
            concerns,
        )?
        else {
            return Ok(Vec::new());
        };
        let names = match after {
            None => Some(self.boundaries.entry_cases.as_slice()),
            Some(call) => self
                .boundaries
                .call_cases
                .get(index(call.get()))
                .map(Vec::as_slice),
        }
        .unwrap_or_default();
        Ok(cases
            .iter()
            .filter_map(|edge| {
                case_name(names, place, edge.case).map(|name| {
                    (
                        edge.edge,
                        Proposition::Equal(
                            ScalarTerm::value(name, ScalarType::Boolean),
                            ScalarTerm::Boolean(true),
                        ),
                    )
                })
            })
            .collect())
    }

    pub(crate) fn payload_equations(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
    ) -> Checked<Vec<(EdgeId, Proposition)>> {
        let concerns = Construct::Block(block.id);
        let mut equations = Vec::new();
        for bound in self.bound_payloads(block)? {
            let mut budget = self.snapshot_budget();
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(&bound.leaf),
                (block.id, usize::MAX),
                &mut budget,
                concerns,
            )?;
            let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)?
            else {
                continue;
            };
            if held_type != bound.parameter.scalar_type {
                return Err(self.unsupported(
                    concerns,
                    "a payload holds a value of another type than its parameter",
                ));
            }
            if matches!(held_type, ScalarType::Callable(_)) {
                continue;
            }
            equations.push((
                bound.edge,
                Proposition::Equal(
                    ScalarTerm::value(bound.parameter.id, bound.parameter.scalar_type),
                    held,
                ),
            ));
        }
        Ok(equations)
    }

    /// What a dispatch's payload parameters learn from the types of the
    /// storage they are bound from: the clauses a payload read at the head
    /// of the arm's block would take (`Storage::premises`), stated on the
    /// parameter. structural_access.md: "A validated field read or
    /// selected-case payload copy instantiates that invariant on its fresh
    /// scalar snapshot". Asked at the head of the arm, a case the clause
    /// tests is the one the edge that entered it selected, and no case when
    /// several edges enter it.
    pub(crate) fn payload_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
    ) -> Checked<Vec<(EdgeId, Lineage, Proposition)>> {
        let mut premises = Vec::new();
        for bound in self.bound_payloads(block)? {
            for premise in self.premises(
                references,
                tables,
                &bound.leaf,
                (
                    bound.parameter.id,
                    bound.parameter.scalar_type,
                    Some(bound.case),
                ),
                (bound.target, 0),
                Construct::Edge(bound.edge),
            )? {
                premises.push((bound.edge, bound.leaf.clone(), premise));
            }
        }
        Ok(premises)
    }

    /// The places an operation reads whole or by one leaf.
    fn operation_uses(&self, operation: &Operation) -> Checked<Vec<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        if let Some(leaf) = self.read_leaf(operation)? {
            return Ok(vec![leaf]);
        }
        if let Some(source) = self.moved_source(operation)? {
            return Ok(vec![source]);
        }
        match &operation.kind {
            OperationKind::AtomicAccess { place, path, .. } => {
                // Even a store selects the atomic operation on a shared receiver.
                if !self.storage_access(*place, path, concerns, StructuralAccess::SharedBorrow)? {
                    return Err(refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "an atomic operation requires a readable receiver",
                    ));
                }
                Ok(vec![self.stored_at(*place, path, concerns)?])
            }
            OperationKind::StructuralLeafCopy { source, path } => {
                Ok(vec![self.observed(*source, path, concerns)?])
            }
            OperationKind::DecomposeStructuralValue { subject }
            | OperationKind::FixedArrayLength { source: subject } => {
                Ok(vec![self.observed_argument(subject, concerns)?])
            }
            OperationKind::UpgradeMutability { source }
            | OperationKind::EstablishReference { source, .. } => {
                Ok(vec![self.argument(source, concerns)?])
            }
            OperationKind::ReleaseReference { source, path } => {
                Ok(vec![self.stored_at(*source, path, concerns)?])
            }
            // structural_access.md: "The source must be readable and
            // established on every incoming path."
            OperationKind::StructuralCaseMembership { source, path, .. } => {
                Ok(vec![self.observed(*source, path, concerns)?])
            }
            kind if kind.constructor_arguments().next().is_some() => kind
                .constructor_arguments()
                .map(|argument| self.observed_argument(argument, concerns))
                .collect(),
            OperationKind::StoreStructuralField { value, .. } => {
                Ok(vec![self.observed_argument(value, concerns)?])
            }
            // The stored descriptor is read whole from its own root.
            OperationKind::StructuralByteViewFieldStore { source, .. } => {
                Ok(vec![self.stored_at(*source, &[], concerns)?])
            }
            // A byte is read through the view's descriptor, so the whole
            // descriptor is read where its byte is.
            OperationKind::ByteSequenceRead { source, .. }
            | OperationKind::ByteSequenceWrite {
                destination: source,
                ..
            } => Ok(vec![self.stored_at(*source, &[], concerns)?]),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            } => Ok(vec![self.argument(
                &self.byte_field_argument(*source, path, *field, concerns)?,
                concerns,
            )?]),
            OperationKind::PackedIntegerBinary { left, right, .. } => Ok(vec![
                self.observed_argument(left, concerns)?,
                self.observed_argument(right, concerns)?,
            ]),
            OperationKind::PackedIntegerUnary { source, .. } => {
                Ok(vec![self.observed_argument(source, concerns)?])
            }
            // Predicate and equality reads keep each operand's exact field
            // path, rather than treating its containing root as the view.
            OperationKind::ByteSequenceEqual { .. }
            | OperationKind::ByteSequencePredicate { .. } => self
                .byte_observation_operands(operation)?
                .into_iter()
                .flatten()
                .map(|operand| {
                    self.argument(&self.byte_operand_argument(operand, concerns)?, concerns)
                })
                .collect(),
            OperationKind::StructuralCaseLeafCopy { .. } => {
                Err(self.unsupported(concerns, "a case leaf copy"))
            }
            // A call's record arguments; every other operation reads no
            // storage, by the lowered form's own accessor.
            kind => kind
                .structural_arguments()
                .iter()
                .map(|argument| self.argument(argument, concerns))
                .collect(),
        }
    }

    /// Both owned transport and an exclusive storage window read exactly the
    /// region they vacate. The same source drives the read check and write log.
    fn moved_source(&self, operation: &Operation) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        match &operation.kind {
            OperationKind::MoveStructuralValue { source } => {
                self.observed_argument(source, concerns).map(Some)
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => {
                self.require_readable(*source, path, concerns)?;
                self.projected_storage(*source, path, *field, concerns)
                    .map(Some)
            }
            _ => Ok(None),
        }
    }

    fn projected_storage(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        concerns: Construct,
    ) -> Checked<Lineage> {
        let mut selected = self.stored_at(root, path, concerns)?;
        if let Some(field) = field {
            selected.segments.push(Segment::Field(field));
            self.shape(&selected, concerns)?;
        }
        Ok(selected)
    }

    /// The explicit field destination, used to state that field's invariant.
    /// This is not an inventory of call effects or owned consumption.
    fn field_destination(&self, operation: &Operation) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        let (destination, path, field) = match &operation.kind {
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => (destination, path, Some(*field)),
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                ..
            }
            | OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            } => (destination, path, *field),
            OperationKind::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => (destination, path, None),
            _ => return Ok(None),
        };
        self.projected_storage(*destination, path, field, concerns)
            .map(Some)
    }

    /// Every storage change uses the already derived write log, including
    /// call writes and scalar homes. Owned operands also relinquish their
    /// storage; a live shared loan forbids that move just as it forbids a write.
    fn operation_changes(&self, operation: &Operation) -> Checked<Vec<StorageEffect>> {
        let concerns = Construct::Operation(operation.id);
        let payloads = self.call_payload_arguments(operation)?;
        let may_upgrade = payloads
            .iter()
            .any(|(access, _)| *access == StructuralAccess::SharedBorrow)
            && self.native_write_ceiling(operation, concerns)?.0;
        let is_call = operation.kind.declared_invocation().is_some()
            || operation.kind.callable_invocation().is_some();
        let mut changes: Vec<_> = self
            .log
            .iter()
            .filter(|row| row.operation == operation.id)
            .map(|row| {
                if matches!(
                    row.stored,
                    Stored::MayChange {
                        exposed_at: Some(_)
                    }
                ) {
                    return StorageEffect::NativeWrite(
                        row.destination.clone(),
                        row.backing.clone(),
                    );
                }
                if payloads.iter().any(|(access, payload)| {
                    *access != StructuralAccess::SharedBorrow
                        && row.destination.root == payload.root
                        && row.destination.segments.starts_with(&payload.segments)
                }) {
                    StorageEffect::Payload(row.destination.clone())
                } else if is_call && matches!(row.stored, Stored::Established) {
                    StorageEffect::CallWrite {
                        place: row.destination.clone(),
                        backing: row.backing.clone(),
                        may_upgrade: may_upgrade
                            && payloads.iter().any(|(access, place)| {
                                *access == StructuralAccess::SharedBorrow
                                    && place == &row.destination
                            }),
                    }
                } else {
                    StorageEffect::Storage(row.destination.clone())
                }
            })
            .collect();
        // A provider field has no original guest address in the reaching-write
        // log. The store still touches its declared destination for loan checking.
        if changes.is_empty()
            && matches!(
                operation.kind,
                OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
            )
            && let Some(destination) = self.field_destination(operation)?
        {
            changes.push(StorageEffect::Storage(destination));
        }
        if let OperationKind::ByteSequenceWrite { destination, .. } = &operation.kind {
            // The payload changes even though the descriptor has no store
            // row. Retained loans protect that backing against this write.
            changes.push(StorageEffect::Payload(self.stored_at(
                *destination,
                &[],
                concerns,
            )?));
        }
        for argument in operation
            .kind
            .constructor_arguments()
            .chain(operation.kind.structural_arguments())
            .filter(|argument| argument.access == terminal_psi::StructuralAccess::Owned)
        {
            changes.push(StorageEffect::Storage(self.argument(argument, concerns)?));
        }
        if let OperationKind::DecomposeStructuralValue { subject } = &operation.kind {
            changes.push(StorageEffect::Storage(self.argument(subject, concerns)?));
        }
        if let OperationKind::StoreStructuralField { value, .. } = &operation.kind
            && value.access == terminal_psi::StructuralAccess::Owned
        {
            changes.push(StorageEffect::Storage(self.argument(value, concerns)?));
        }
        Ok(changes)
    }

    /// What a block's terminator reads and changes, judged against retained
    /// loans as an operation's effects are. A dispatch or an empty-domain
    /// observation reads its subject; an owned transfer on an edge or a
    /// return relinquishes its storage; a borrowed argument is read, and an
    /// exclusive one may also be changed by the callee. Cleanup actions are
    /// judged on their own rosters.
    fn terminator_effects(&self, block: &Block) -> Checked<(Vec<Lineage>, Vec<Lineage>)> {
        let mut reads = Vec::new();
        let mut changes = Vec::new();
        let mut transfer = |argument: &StructuralArgument, concerns: Construct| -> Checked<()> {
            let place = self.argument(argument, concerns)?;
            match argument.access {
                StructuralAccess::Owned => changes.push(place),
                StructuralAccess::SharedBorrow => reads.push(place),
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    reads.push(place.clone());
                    changes.push(place);
                }
            }
            Ok(())
        };
        match &block.terminator {
            Terminator::StructuralCase { source, path, .. } => {
                reads.push(self.stored_at(*source, path, Construct::Block(block.id))?);
            }
            Terminator::EliminateEmpty { edge, source, path } => {
                reads.push(self.stored_at(*source, path, Construct::Edge(*edge))?);
            }
            Terminator::ReturnStructural { edge, source, .. } => transfer(
                &StructuralArgument::whole(*source, StructuralAccess::Owned),
                Construct::Edge(*edge),
            )?,
            Terminator::Jump {
                edge,
                structural_arguments,
                ..
            }
            | Terminator::InvokeNoNormal {
                edge,
                structural_arguments,
                ..
            }
            | Terminator::ExternalCompletion {
                edge,
                structural_arguments,
                ..
            } => {
                for argument in structural_arguments {
                    transfer(argument, Construct::Edge(*edge))?;
                }
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for successor in [when_true, when_false] {
                    for argument in &successor.structural_arguments {
                        transfer(argument, Construct::Edge(successor.edge))?;
                    }
                }
            }
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. } => {}
        }
        Ok((reads, changes))
    }

    fn call_payload_arguments(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<(StructuralAccess, Lineage)>> {
        let concerns = Construct::Operation(operation.id);
        let formals = if let Some(call) = operation.declared_invocation() {
            self.module
                .invocation_structural_parameters(call.callee, call.required_contract)
        } else if let Some(call) = operation.kind.callable_invocation() {
            self.module
                .execution
                .callables
                .contract(call.contract)
                .map(|contract| contract.structural_parameters.as_slice())
        } else {
            return Ok(Vec::new());
        }
        .ok_or_else(|| self.foreign(concerns, "call effects have no exact retained formals"))?;
        let arguments = operation.kind.structural_arguments();
        if formals.len() != arguments.len() {
            return Err(self.foreign(concerns, "call effects differ from their retained formals"));
        }
        let mut payloads = Vec::new();
        for (argument, formal) in arguments.iter().zip(formals) {
            if argument.access != formal.access {
                return Err(self.foreign(
                    concerns,
                    "call effect access differs from its retained formal",
                ));
            }
            if argument.access != StructuralAccess::Owned
                && matches!(
                    self.borrowed_resource(formal),
                    loans::BorrowedResource::ViewPayload
                )
            {
                payloads.push((argument.access, self.argument(argument, concerns)?));
            }
        }
        Ok(payloads)
    }

    fn operation_read_effects(&self, operation: &Operation) -> Checked<Vec<StorageEffect>> {
        let payloads = self.call_payload_arguments(operation)?;
        let indexed = matches!(
            operation.kind,
            OperationKind::ByteSequenceRead { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::ByteSequencePredicate { .. }
        );
        Ok(self
            .operation_uses(operation)?
            .into_iter()
            .map(|place| {
                if indexed || payloads.iter().any(|(_, payload)| payload == &place) {
                    StorageEffect::Payload(place)
                } else {
                    StorageEffect::Storage(place)
                }
            })
            .collect())
    }

    /// The two structural judgments of one operation or terminator, in
    /// order: initialization, then payload access.
    ///
    /// Initialization: every leaf at or beneath each place in `used` is
    /// supplied on every path to the point `up_to` of `block`. A dispatch
    /// reads the tag and the payload fields its successors receive.
    ///
    /// Payload access: for every `Case` step on the path of a place in
    /// `named`, the sum the step is applied to is established as that case
    /// on every path to the point. A payload overlays the sum's storage, so
    /// naming one is sound only there (structural_access.md: "Each `Case`
    /// step requires source admission to establish the selected case for
    /// the same root and prefix at the read's observation epoch."). The
    /// case comes from a dispatch edge, the true edge of a membership test,
    /// or the construction that every reaching write is.
    ///
    /// A sum that keeps the case it held at a storage boundary holds the
    /// case that boundary's name of it stands for. The structure cannot say
    /// whether that name is true; what is known of it can, so the access is
    /// returned resting on each such name, and the caller proves it true at
    /// the point (`CaseGoal`).
    #[allow(clippy::too_many_arguments)]
    fn judged(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        used: &[Lineage],
        named: &[Lineage],
        (block, up_to): (BlockId, usize),
        how: Touching<'_>,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Checked<Vec<ValueId>>> {
        let opened_inputs = match concerns {
            Construct::Operation(operation) if !used.is_empty() => u32::try_from(up_to)
                .ok()
                .map(|ordinal| {
                    references.local_opened_inputs(self.machine, (block, ordinal), operation)
                })
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        let mut captured = Vec::new();
        if !opened_inputs.is_empty() {
            for place in used {
                let home = place
                    .descriptor_location()
                    .and_then(|input| opened_inputs.iter().find(|(operand, _)| *operand == input));
                let Some((_, home)) = home else {
                    captured.push(place.clone());
                    continue;
                };
                let root = self.root_type(home.root, concerns)?;
                let path = terminal_semantics::descriptor_lifetimes::descriptor_path(
                    &self.module.types.structural_types,
                    root,
                    &home.path,
                )
                .ok_or_else(|| {
                    self.unsupported(
                        concerns,
                        "the checked local callback input lost its storage path",
                    )
                })?;
                let Some((Segment::Referent, carrier)) = place.segments.split_last() else {
                    captured.push(place.clone());
                    continue;
                };
                if path.iter().any(|part| {
                    !matches!(
                        part,
                        StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
                    )
                }) {
                    captured.push(place.clone());
                    continue;
                }
                // Reading through a locally stored reference requires both
                // its live descriptor and the original borrowed storage.
                captured.push(Lineage {
                    root: place.root,
                    segments: carrier.to_vec(),
                });
                captured.push(self.stored_at(home.root, &path, concerns)?);
            }
        }
        let used = if captured.is_empty() { used } else { &captured };
        let initialized = |references: &mut DescriptorAnalysis<'a>, leaf: &Lineage, mode| {
            let mut budget = self.initialization_budget();
            budget.initialization = mode;
            budget.used = Some(point);
            self.reaching(
                references,
                tables,
                Asked::Contents(leaf),
                (block, up_to),
                &mut budget,
                concerns,
            )
            .map(|reached| reached != Reached::Unestablished)
        };
        for (index, place) in used.iter().enumerate() {
            let missing = if index == 0 && matches!(how, Touching::Dispatch(_)) {
                !initialized(references, place, Initialization::Discriminant)?
            } else {
                self.any_leaf(
                    place,
                    concerns,
                    references,
                    |references, array| {
                        self.cleanup_writes.is_empty()
                            && initialized(references, array, Initialization::WholeArray)
                                .unwrap_or(false)
                    },
                    |references, leaf| Ok(!initialized(references, leaf, Initialization::Leaf)?),
                )?
            };
            if missing {
                return Ok(Err(refusal(
                    RefusalReason::Unestablished,
                    self.machine,
                    concerns,
                    "storage is used on a path on which nothing was stored into it",
                )));
            }
        }
        let mut resting = Vec::new();
        for place in named {
            for (length, segment) in place.segments.iter().enumerate() {
                let Segment::Case(case) = segment else {
                    continue;
                };
                let sum = Lineage {
                    root: place.root,
                    segments: place.segments[..length].to_vec(),
                };
                // Cleanup on a StructuralCase arm edge runs after that edge
                // has selected its case.
                if let ProgramPoint::BeforeCleanup { edge, .. }
                | ProgramPoint::AfterCleanup { edge, .. }
                | ProgramPoint::Edge(edge) = point
                    && let Terminator::StructuralCase {
                        source,
                        path,
                        cases,
                    } = &self.block(block)?.terminator
                    && cases
                        .iter()
                        .any(|arm| arm.edge == edge && arm.case == *case)
                    && self.stored_at(*source, path, concerns)? == sum
                {
                    continue;
                }
                let mut observation = Held {
                    point: Some(point),
                    storage: self,
                    references,
                    tables,
                    place: &sum,
                    block,
                    up_to,
                    concerns,
                };
                match observation.case_at(&sum, *case)? {
                    Some(CaseAnswer::Holds(true)) => {}
                    Some(CaseAnswer::Named(name)) => {
                        if !resting.contains(&name) {
                            resting.push(name);
                        }
                    }
                    Some(CaseAnswer::Holds(false)) | None => {
                        return Ok(Err(unproved_payload_case(self.machine, concerns)));
                    }
                }
            }
        }
        Ok(Ok(resting))
    }

    /// Whether a dispatch lists every declared case of the sum it observes
    /// exactly once, each with scalar payload fields of that case matching
    /// its arm block's parameters. A declared case with no edge is the
    /// program's error (patterns.md: "Every dispatch must cover the admitted
    /// subject."); anything else wrong with the roster is a module that does
    /// not describe a dispatch.
    fn roster(
        &self,
        subject: &Lineage,
        edges: &[terminal_psi::StructuralCaseSuccessorEdge],
        concerns: Construct,
    ) -> Checked<Checked<()>> {
        let Shape::Typed(sum) = self.shape(subject, concerns)? else {
            return Err(self.foreign(concerns, "a dispatch on storage that is no sum"));
        };
        let StructuralTypeShape::Sum { cases } = &self.declaration(sum, concerns)?.shape else {
            return Err(self.foreign(concerns, "a dispatch on storage that is no sum"));
        };
        let mut listed = vec![false; cases.len()];
        for edge in edges {
            let position = cases
                .iter()
                .position(|case| case.id == edge.case)
                .ok_or_else(|| self.foreign(concerns, "a dispatch lists a case of another sum"))?;
            if std::mem::replace(&mut listed[position], true) {
                return Err(self.foreign(concerns, "a dispatch lists a case twice"));
            }
            if !edge.structural_arguments.is_empty() {
                return Err(self.unsupported(concerns, "storage passed on a dispatch edge"));
            }
            // An arm that never names the subject again leaves it to its
            // case's edge, which discards it after the payload is bound
            // (control_flow.md: "Selected payload fields become scalar
            // parameters on that case's edge before cleanup."). A discard
            // runs no code and reads nothing, so the place model judges
            // nothing in it, as on any other edge. That the edge's actions
            // are the ones ownership requires, and that none runs a cleanup
            // machine, is the affine judgment's
            // (`terminal_semantics::plain_affine::verify`).
            let parameters = &self.block(edge.target)?.parameters;
            if parameters.len() != edge.payload_fields.len() {
                return Err(self.foreign(
                    concerns,
                    "a dispatch edge and its arm's block disagree on the payload",
                ));
            }
            for (position, (field, parameter)) in
                edge.payload_fields.iter().zip(parameters).enumerate()
            {
                let declared = cases[position_of(cases, edge.case)]
                    .fields
                    .iter()
                    .find(|declared| declared.id == *field);
                let scalar = declared.and_then(|declared| declared.field_type.as_scalar());
                if scalar != Some(parameter.scalar_type)
                    || edge.payload_fields[..position].contains(field)
                {
                    return Err(self.foreign(
                        concerns,
                        "a dispatch edge binds something that is no scalar payload field of its case",
                    ));
                }
            }
        }
        if listed.contains(&false) {
            return Ok(Err(refusal(
                RefusalReason::Unestablished,
                self.machine,
                concerns,
                "a dispatch lists no edge for a declared case",
            )));
        }
        Ok(Ok(()))
    }

    /// Judge primitive byte-domain establishment from the exact source.
    /// Cast edges, copies and moves owe their new qualifications at their
    /// producer, even when nothing later consumes the result. A field store owes the field's
    /// predicates, independently of its storage and loan obligations.
    /// Exact literal bytes, declared qualified inputs and supported descriptor
    /// producers supply predicates through the shared source-free owner.
    pub(crate) fn byte_predicate_establishments(
        &self,
        module: &terminal_psi::TerminalModule,
        references: &mut DescriptorAnalysis<'a>,
    ) -> Checked<Vec<StorageUse>> {
        let mut verdicts = Vec::new();
        let changes =
            terminal_semantics::structural_qualifications::byte_qualification_change_judgments_in(
                module,
                self.lowered,
                references,
            )
            .map_err(|error| self.unsupported(Construct::Machine, error.detail))?;
        for (edge, established) in changes {
            if !established {
                let concerns = Construct::Edge(edge);
                verdicts.push(StorageUse {
                    at: concerns,
                    verdict: Err(refusal(
                        RefusalReason::Unestablished,
                        self.machine,
                        concerns,
                        "a byte transfer's source does not establish its primitive byte-domain \
                             qualifications",
                    )),
                });
            }
        }
        for block in &self.lowered.blocks {
            for operation in &block.operations {
                let concerns = Construct::Operation(operation.id);
                let establishment = self.byte_literal_establishment(module, operation).and_then(
                    |()| match terminal_semantics::byte_transfer_qualifications_hold(
                        module,
                        self.lowered,
                        operation,
                    ) {
                        Ok(None | Some(true)) => Ok(()),
                        Ok(Some(false)) => Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "a byte transfer's source does not establish its primitive byte-domain \
                                 qualifications",
                        )),
                        Err(reason) => Err(self.unsupported(concerns, reason)),
                    },
                );
                if let Err(refused) = establishment {
                    verdicts.push(StorageUse {
                        at: concerns,
                        verdict: Err(refused),
                    });
                    continue;
                }
                for (predicates, source) in self.predicate_view_sources(operation, concerns)? {
                    let supplied = terminal_semantics::byte_sequence_argument_predicates(
                        module,
                        self.lowered,
                        &source,
                    );
                    let verdict = match supplied {
                        Some(supplied) if supplied.implies(predicates) => Ok(()),
                        Some(_) => Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "a byte view is stored into a field of a byte domain, and the bytes \
                             it shows are not in that domain",
                        )),
                        None => Err(self.unsupported(
                            concerns,
                            &format!(
                                "a byte view stored into a field of a byte domain has no \
                                 reconstructed source predicates: {source:?}",
                            ),
                        )),
                    };
                    if let Err(refused) = verdict {
                        verdicts.push(StorageUse {
                            at: concerns,
                            verdict: Err(refused),
                        });
                        break;
                    }
                }
            }
        }
        Ok(verdicts)
    }

    fn byte_literal_establishment(
        &self,
        module: &terminal_psi::TerminalModule,
        operation: &Operation,
    ) -> Checked<()> {
        let OperationKind::EstablishByteSequenceLiteral {
            destination,
            bytes,
            qualifications,
        } = &operation.kind
        else {
            return Ok(());
        };
        let concerns = Construct::Operation(operation.id);
        let StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } = self.root_kind(*destination, concerns)?
        else {
            return Err(self.foreign(concerns, "a byte literal has no declared literal root"));
        };
        if terminal_semantics::byte_qualification_predicates_in(
            module.types.structural_domains.iter(),
            structural_type,
            qualifications,
        )
        .is_none()
        {
            return Err(self.unsupported(
                concerns,
                &format!(
                    "byte literal qualifications do not name exact pure primitive byte domains: \
                     carrier {structural_type:?}, domains {qualifications:?}",
                ),
            ));
        }
        if !terminal_semantics::byte_literal_qualifications_hold(
            &module.types.structural_domains,
            structural_type,
            qualifications,
            bytes,
        ) {
            return Err(refusal(
                RefusalReason::Unestablished,
                self.machine,
                concerns,
                "a byte literal's contents do not establish its primitive byte-domain qualifications",
            ));
        }
        Ok(())
    }

    /// The fields of a byte domain an operation stores a view into, each
    /// with the field's predicates and the view's source.
    fn predicate_view_sources(
        &self,
        operation: &'a Operation,
        concerns: Construct,
    ) -> Checked<Vec<(terminal_psi::ByteSequencePredicateSet, StructuralArgument)>> {
        let in_fields = |fields: &[StructuralFieldDeclaration], field| {
            fields
                .iter()
                .find(|declared| declared.id == field)
                .map(|declared| declared.field_type.byte_predicates())
                .ok_or_else(|| self.foreign(concerns, "a field is not of the type it names"))
        };
        let carrier_fields = |destination, path: &[StructuralPathSegment]| {
            let carrier = self.stored_at(destination, path, concerns)?;
            match self.shape(&carrier, concerns)? {
                Shape::Typed(owner) => match &self.declaration(owner, concerns)?.shape {
                    StructuralTypeShape::Record { fields, .. } => Ok(fields.as_slice()),
                    _ => Err(self.foreign(concerns, "a field store into no record")),
                },
                Shape::Payload(case) => Ok(case.fields.as_slice()),
                _ => Err(self.foreign(concerns, "a field store into no record")),
            }
        };
        let mut found = Vec::new();
        let mut initialized = |fields: &[StructuralFieldDeclaration],
                               initializers: &[terminal_psi::RecordFieldInitializer]|
         -> Checked<()> {
            for initializer in initializers {
                if let terminal_psi::RecordFieldValue::Structural(source) = &initializer.value {
                    let predicates = in_fields(fields, initializer.field)?;
                    if !predicates.is_empty() {
                        found.push((predicates, source.clone()));
                    }
                }
            }
            Ok(())
        };
        match &operation.kind {
            OperationKind::EstablishRecord { fields } => {
                let built = self.produced_type(operation, concerns)?;
                let StructuralTypeShape::Record {
                    fields: declared, ..
                } = &self.declaration(built, concerns)?.shape
                else {
                    return Err(self.foreign(concerns, "a record literal of no record type"));
                };
                initialized(declared, fields)?;
            }
            OperationKind::EstablishStructuralCase {
                result_case,
                fields,
            } => {
                let built = self.produced_type(operation, concerns)?;
                let StructuralTypeShape::Sum { cases } = &self.declaration(built, concerns)?.shape
                else {
                    return Err(self.foreign(concerns, "a case literal of no sum type"));
                };
                let case = cases
                    .iter()
                    .find(|case| case.id == *result_case)
                    .ok_or_else(|| self.foreign(concerns, "a case is not of the sum it builds"))?;
                initialized(&case.fields, fields)?;
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field: Some(field),
                value,
                ..
            } => {
                let predicates = in_fields(carrier_fields(*destination, path)?, *field)?;
                if !predicates.is_empty() {
                    found.push((predicates, value.clone()));
                }
            }
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field: Some(field),
                source,
                ..
            } => {
                let predicates = in_fields(carrier_fields(*destination, path)?, *field)?;
                if !predicates.is_empty() {
                    found.push((
                        predicates,
                        StructuralArgument::whole(
                            *source,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        ),
                    ));
                }
            }
            _ => {}
        }
        Ok(found)
    }

    /// The structural type an operation's result is established as.
    fn produced_type(
        &self,
        operation: &Operation,
        concerns: Construct,
    ) -> Checked<StructuralTypeId> {
        operation
            .result
            .structural()
            .map(|result| result.structural_type)
            .ok_or_else(|| self.foreign(concerns, "a literal with no structural result"))
    }

    /// Descriptor replay uses a checked block boundary. Graph ordering names
    /// the terminator with a sentinel rather than an operation offset.
    fn descriptor_position(
        &self,
        position: (BlockId, usize),
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        let end = self.block(position.0).ok()?.operations.len();
        let before = if position.1 == usize::MAX {
            end
        } else {
            position.1
        };
        (before <= end)
            .then_some(before)
            .and_then(|before| u32::try_from(before).ok())
            .map(|before| (position.0, before))
    }

    /// Resolve the predicate from the exact immutable descriptor source.
    /// Shared inputs remain symbolic entry requirements; a produced view may
    /// use only reconstructed source facts or its authenticated callee contract.
    fn byte_source_at(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &Lineage,
        concerns: Construct,
        position: (BlockId, usize),
    ) -> Result<ScalarTerm, crate::Unbound> {
        if !actual.segments.is_empty() {
            // Follow the selected descriptor through field stores and copies.
            // A different value on any arrival prevents a common answer.
            let mut trace = self.budget();
            trace.observations = Observations::BytePredicate(predicate);
            let reached = self
                .reaching(
                    references,
                    tables,
                    Asked::Contents(actual),
                    position,
                    &mut trace,
                    concerns,
                )
                .map_err(crate::Unbound::Refused)?;
            return match reached {
                Reached::BytePredicate(holds) => Ok(ScalarTerm::Boolean(holds)),
                _ => Err(crate::Unbound::Unproved(
                    "the stored byte view has no established predicate on every path",
                )),
            };
        }
        let mut required = terminal_psi::ByteSequencePredicateSet::EMPTY;
        required.insert(predicate);
        if let Some(at) = self.descriptor_position(position)
            && terminal_semantics::incoming_byte_sequence_argument_predicates(
                self.module,
                self.lowered,
                references,
                at,
                &StructuralArgument::whole(actual.root, StructuralAccess::SharedBorrow),
            )
            .is_some_and(|facts| facts.implies(required))
        {
            return Ok(ScalarTerm::Boolean(true));
        }
        self.byte_source(predicate, actual.root, concerns)
    }

    fn byte_source(
        &self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        concerns: Construct,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut memo = IdTable::from_rows(
            self.lowered
                .structural_places
                .iter()
                .map(|place| (place.id, BytePredicateState::Unseen)),
        )
        .map_err(|_| {
            crate::Unbound::Unsupported("byte source places are not dense in declaration order")
        })?;
        self.byte_source_with(predicate, place, concerns, &mut memo)
    }

    fn byte_source_with(
        &self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        concerns: Construct,
        memo: &mut IdTable<PlaceId, BytePredicateState>,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let state = memo.get_mut(place).ok_or(crate::Unbound::Unsupported(
            "a byte source names no declared place",
        ))?;
        match state {
            BytePredicateState::Resolved(result) => return Ok(result.clone()),
            BytePredicateState::Visiting => {
                return Err(crate::Unbound::Unsupported(
                    "a byte predicate of a view copied in a cycle",
                ));
            }
            BytePredicateState::Unseen => *state = BytePredicateState::Visiting,
        }
        let refused = crate::Unbound::Refused;
        let establishes_predicate = || {
            terminal_semantics::byte_sequence_source_predicates(self.module, self.lowered, place)
                .is_some_and(|facts| facts.predicates().any(|fact| fact.implies(predicate)))
        };
        let result = match self.root_kind(place, concerns).map_err(refused)? {
            StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                let bytes = self
                    .literal_bytes(place, concerns)
                    .map_err(refused)?
                    .ok_or(crate::Unbound::Unsupported(
                        "a byte literal has no exact establishment",
                    ))?;
                ScalarTerm::Boolean(predicate.holds_for(bytes))
            }
            StructuralPlaceKind::Parameter { .. } => {
                let shared = self
                    .lowered
                    .structural_parameter(place)
                    .is_some_and(|formal| {
                        formal.access == StructuralAccess::SharedBorrow
                            && self
                                .module
                                .structural_type(formal.structural_type)
                                .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    });
                if !shared {
                    return Err(crate::Unbound::Unsupported(
                        "a byte predicate of an input that is not an immutable shared byte view",
                    ));
                }
                ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
            }
            StructuralPlaceKind::BlockParameter { .. } => {
                let formal = terminal_semantics::arrival_parameter(self.lowered, place).ok_or(
                    crate::Unbound::Unsupported("a byte arrival has no exact formal"),
                )?;
                if !self
                    .module
                    .structural_type(formal.structural_type)
                    .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                {
                    return Err(crate::Unbound::Unsupported(
                        "a byte arrival is not a shared view",
                    ));
                }
                // A declared type can forget a domain on a cast. The bytes
                // still establish the predicate if every incoming view did.
                if establishes_predicate() {
                    ScalarTerm::Boolean(true)
                } else {
                    ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
                }
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let operation = self.operation(producer, concerns).map_err(refused)?;
                let source = match &operation.kind {
                    OperationKind::MoveStructuralValue { source } if source.path.is_empty() => {
                        Some(source.place)
                    }
                    OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                        Some(*source)
                    }
                    _ => None,
                };
                if let Some(source) = source {
                    self.byte_source_with(predicate, source, concerns, memo)?
                } else if matches!(
                    operation.kind,
                    terminal_psi::call_structural_pair_pattern!(..)
                        | OperationKind::CallMachine { .. }
                        | OperationKind::ByteSequenceSubslice { .. }
                ) {
                    if establishes_predicate() {
                        ScalarTerm::Boolean(true)
                    } else if matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. })
                        && self
                            .module
                            .structural_type(self.root_type(place, concerns).map_err(refused)?)
                            .is_some_and(|ty| ty.shape.is_shared_readable_byte_view())
                    {
                        // The operation contributes only a conditional premise
                        // from its exact source; no annotation proves this term.
                        ScalarTerm::byte_sequence_predicate(predicate, place, Vec::new())
                    } else {
                        return Err(crate::Unbound::Unsupported(
                            "a byte result does not establish this predicate",
                        ));
                    }
                } else {
                    return Err(crate::Unbound::Unsupported(
                        "a byte result has no admitted predicate source",
                    ));
                }
            }
            _ => {
                return Err(crate::Unbound::Unsupported(
                    "a byte predicate has no established source",
                ));
            }
        };
        *memo.get_mut(place).ok_or(crate::Unbound::Unsupported(
            "a byte source lost its declared place",
        ))? = BytePredicateState::Resolved(result.clone());
        Ok(result)
    }

    /// A shared subslice inherits window-preserving predicates; an exact whole
    /// window also preserves UTF-8 and other predicates of the entire source.
    /// Keep the source condition in the proof: an annotation grants no fact.
    pub(crate) fn subslice_predicate_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        use semantic_vocabulary::ByteSequencePredicate;

        let OperationKind::ByteSequenceSubslice { source, .. } = &operation.kind else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .structural()
            .ok_or_else(|| self.foreign(concerns, "a byte subslice has no structural result"))?;
        if !self
            .declaration(result.structural_type, concerns)?
            .shape
            .is_shared_readable_byte_view()
        {
            return Ok(Vec::new());
        }
        let whole = terminal_semantics::byte_subslice_is_whole(self.lowered, operation);
        let source = self.argument(source, concerns)?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a byte subslice has no producer position"))?;
        let mut known = Vec::new();
        for predicate in ByteSequencePredicate::ALL {
            if !whole && !predicate.is_subslice_preserving() {
                continue;
            }
            let term = match self.byte_source_at(
                references,
                tables,
                predicate,
                &source,
                concerns,
                (block, before),
            ) {
                Ok(term) => term,
                Err(crate::Unbound::Refused(refusal)) => return Err(refusal),
                Err(_) => continue,
            };
            for inherited in ByteSequencePredicate::ALL {
                if predicate.implies(inherited) {
                    let destination =
                        ScalarTerm::byte_sequence_predicate(inherited, result.place, Vec::new());
                    known.push(Proposition::Implication {
                        premise: Box::new(Proposition::Equal(
                            term.clone(),
                            ScalarTerm::Boolean(true),
                        )),
                        conclusion: Box::new(Proposition::Equal(
                            destination,
                            ScalarTerm::Boolean(true),
                        )),
                    });
                }
            }
        }
        Ok(known)
    }

    /// The octets of the literal whose home is `place`, when `place` is a
    /// literal's home and exactly one operation establishes it.
    fn literal_bytes(&self, place: PlaceId, concerns: Construct) -> Checked<Option<&'a [u8]>> {
        if !matches!(
            self.root_kind(place, concerns)?,
            StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) {
            return Ok(None);
        }
        let mut producers = self.lowered.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .filter_map(|operation| match &operation.kind {
                    OperationKind::EstablishByteSequenceLiteral {
                        destination, bytes, ..
                    } if *destination == place => Some(bytes.as_slice()),
                    _ => None,
                })
        });
        match (producers.next(), producers.next()) {
            (Some(bytes), None) => Ok(Some(bytes)),
            _ => Ok(None),
        }
    }

    /// The exact byte at `index` of a shared byte view when every arrival into
    /// `place` comes directly from byte-sequence literals (through whole moves,
    /// copies, or cast/join block parameters) that agree on that byte.
    fn literal_byte_at(
        &self,
        place: PlaceId,
        index: u64,
        concerns: Construct,
    ) -> Checked<Option<u8>> {
        let Some(offset) = usize::try_from(index).ok() else {
            return Ok(None);
        };
        let mut visiting = Vec::new();
        self.literal_byte_at_with(place, offset, concerns, &mut visiting)
    }

    fn literal_byte_at_with(
        &self,
        place: PlaceId,
        offset: usize,
        concerns: Construct,
        visiting: &mut Vec<PlaceId>,
    ) -> Checked<Option<u8>> {
        if visiting.contains(&place) {
            return Ok(None);
        }
        visiting.push(place);
        let result = match self.root_kind(place, concerns)? {
            StructuralPlaceKind::ByteSequenceLiteral { .. } => Ok(self
                .literal_bytes(place, concerns)?
                .and_then(|bytes| bytes.get(offset).copied())),
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let operation = self.operation(producer, concerns)?;
                match &operation.kind {
                    OperationKind::MoveStructuralValue { source } if source.path.is_empty() => {
                        self.literal_byte_at_with(source.place, offset, concerns, visiting)
                    }
                    OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                        self.literal_byte_at_with(*source, offset, concerns, visiting)
                    }
                    _ => Ok(None),
                }
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                let Ok(position) = usize::try_from(position) else {
                    visiting.pop();
                    return Ok(None);
                };
                let mut agreed: Option<u8> = None;
                let mut saw_arrival = false;
                for source_block in &self.lowered.blocks {
                    let arrivals: Vec<&[StructuralArgument]> = match &source_block.terminator {
                        Terminator::Jump {
                            target,
                            structural_arguments,
                            ..
                        } if *target == block => vec![structural_arguments.as_slice()],
                        Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => [when_true, when_false]
                            .into_iter()
                            .filter(|edge| edge.target == block)
                            .map(|edge| edge.structural_arguments.as_slice())
                            .collect(),
                        Terminator::StructuralCase { cases, .. } => cases
                            .iter()
                            .filter(|edge| edge.target == block)
                            .map(|edge| edge.structural_arguments.as_slice())
                            .collect(),
                        _ => Vec::new(),
                    };
                    for args in arrivals {
                        saw_arrival = true;
                        let Some(arg) = args.get(position) else {
                            visiting.pop();
                            return Ok(None);
                        };
                        if !arg.path.is_empty() {
                            visiting.pop();
                            return Ok(None);
                        }
                        let Some(byte) =
                            self.literal_byte_at_with(arg.place, offset, concerns, visiting)?
                        else {
                            visiting.pop();
                            return Ok(None);
                        };
                        if let Some(previous) = agreed {
                            if previous != byte {
                                visiting.pop();
                                return Ok(None);
                            }
                        } else {
                            agreed = Some(byte);
                        }
                    }
                }
                Ok(saw_arrival.then_some(agreed).flatten())
            }
            _ => Ok(None),
        };
        visiting.pop();
        result
    }

    /// Every operation and terminator that reads storage or names a case
    /// payload, in block and operation order, a block's terminator last. A
    /// refusal concerns the module (an identity that does not resolve,
    /// storage outside this route).
    fn touches(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<Vec<Touch<'a>>> {
        let mut touches = Vec::new();
        for block in &self.lowered.blocks {
            for (position, operation) in block.operations.iter().enumerate() {
                let used = self.operation_uses(operation)?;
                let mut named = used.clone();
                named.extend(self.field_destination(operation)?);
                // A store reads nothing, so it is a use only when its
                // destination lies in a case payload.
                let judged = !used.is_empty()
                    || named.iter().any(|place| {
                        place
                            .segments
                            .iter()
                            .any(|segment| matches!(segment, Segment::Case(_)))
                    });
                // ponytail: one scan of the invocation table per operation;
                // an operation column if machines grow.
                let releases = tables
                    .invocations
                    .values()
                    .any(|invocation| invocation.site == InvocationSite::Operation(operation.id));
                if !judged && !releases {
                    continue;
                }
                let mut relied = Vec::new();
                let how = if let Some(leaf) = self.read_leaf(operation)? {
                    if !self
                        .read_premises(references, tables, operation)?
                        .is_empty()
                    {
                        relied.push(leaf);
                    }
                    Touching::Leaf
                } else if matches!(
                    operation.kind,
                    OperationKind::StructuralCaseMembership { .. }
                ) {
                    Touching::Membership
                } else {
                    Touching::Whole
                };
                touches.push(Touch {
                    cleanup: None,
                    at: Construct::Operation(operation.id),
                    block: block.id,
                    up_to: position,
                    used,
                    named,
                    relied,
                    how,
                    judged,
                    releases,
                });
            }
            for (edge, actions) in block.terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        let used = vec![self.argument(&cleanup.subject, Construct::Edge(edge))?];
                        touches.push(Touch {
                            cleanup: Some((edge, crate::position(ordinal, self.machine)?)),
                            at: Construct::Edge(edge),
                            block: block.id,
                            up_to: block.operations.len(),
                            named: used.clone(),
                            used,
                            relied: Vec::new(),
                            how: Touching::Whole,
                            judged: true,
                            releases: true,
                        });
                    }
                }
            }
            let (edge, used) = match &block.terminator {
                Terminator::EliminateEmpty { edge, source, path } => {
                    let at = Construct::Edge(*edge);
                    let subject = vec![self.observed(*source, path, at)?];
                    touches.push(Touch {
                        cleanup: None,
                        at,
                        block: block.id,
                        up_to: usize::MAX,
                        named: subject.clone(),
                        used: subject,
                        relied: Vec::new(),
                        how: Touching::Empty {
                            source: *source,
                            path,
                        },
                        judged: true,
                        releases: false,
                    });
                    continue;
                }
                // A dispatch reads its subject, and its roster is judged
                // with it. It has one edge per case, so it is named by its
                // block.
                Terminator::StructuralCase {
                    source,
                    path,
                    cases,
                } => {
                    let at = Construct::Block(block.id);
                    let subject = vec![self.observed(*source, path, at)?];
                    let mut used = subject.clone();
                    used.extend(
                        self.bound_payloads(block)?
                            .into_iter()
                            .map(|bound| bound.leaf),
                    );
                    let mut relied = Vec::new();
                    for (_, leaf, _) in self.payload_premises(references, tables, block)? {
                        if !relied.contains(&leaf) {
                            relied.push(leaf);
                        }
                    }
                    touches.push(Touch {
                        cleanup: None,
                        at,
                        block: block.id,
                        up_to: usize::MAX,
                        named: subject,
                        used,
                        relied,
                        how: Touching::Dispatch(cases),
                        judged: true,
                        releases: false,
                    });
                    continue;
                }
                Terminator::ReturnStructural { edge, source, .. } => (
                    *edge,
                    vec![Lineage {
                        root: *source,
                        segments: Vec::new(),
                    }],
                ),
                Terminator::InvokeNoNormal {
                    edge,
                    structural_arguments,
                    ..
                } => (
                    *edge,
                    structural_arguments
                        .iter()
                        .map(|argument| self.argument(argument, Construct::Edge(*edge)))
                        .collect::<Checked<Vec<_>>>()?,
                ),
                // An external completion reads its arguments like any
                // transfer and, like a crash, consumes nothing: process
                // exit "may abandon outstanding in-domain obligations,
                // including linear obligations, without cleanup or
                // discharge claims" (process_exit.md, "Abandonment and
                // survivors"), so no window has to be closed before it.
                Terminator::Jump {
                    edge,
                    structural_arguments,
                    ..
                }
                | Terminator::ExternalCompletion {
                    edge,
                    structural_arguments,
                    ..
                } => (
                    *edge,
                    structural_arguments
                        .iter()
                        .map(|argument| self.argument(argument, Construct::Edge(*edge)))
                        .collect::<Checked<Vec<_>>>()?,
                ),
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if !when_true.structural_arguments.is_empty()
                        || !when_false.structural_arguments.is_empty()
                    {
                        return Err(self.unsupported(
                            Construct::Block(block.id),
                            "storage passed on a conditional edge",
                        ));
                    }
                    continue;
                }
                Terminator::Return { edge, .. } | Terminator::ReturnUnit { edge, .. } => {
                    (*edge, Vec::new())
                }
                // A crash may abandon an open window (dependent_values.md:
                // "A crash may abandon an open window but supplies no
                // survivor-safety theorem"): it consumes nothing.
                Terminator::Crash { .. } => continue,
            };
            // A return or a terminal transfer ends the scope of every place
            // of this machine; a jump stays inside it.
            let releases = matches!(
                block.terminator,
                Terminator::Return { .. }
                    | Terminator::ReturnUnit { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::InvokeNoNormal { .. }
            );
            let judged = !used.is_empty();
            if !judged && !releases {
                continue;
            }
            touches.push(Touch {
                cleanup: None,
                at: Construct::Edge(edge),
                block: block.id,
                up_to: usize::MAX,
                named: used.clone(),
                used,
                relied: Vec::new(),
                how: Touching::Whole,
                judged,
                releases,
            });
        }
        Ok(touches)
    }

    /// One verdict per operation and terminator that reads storage or names
    /// a case payload. A refusal returned outright concerns the module (an
    /// identity that does not resolve, storage outside this route); a use
    /// that is not established is that use's verdict. A use whose payload
    /// access rests on case names is accepted here and owes the returned
    /// `CaseGoal`; the caller settles its verdict by proof.
    pub(crate) fn uses(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
        empty_types: &terminal_semantics::inhabitation::Inhabitation,
    ) -> Checked<(Vec<StorageUse>, Vec<CaseGoal>)> {
        let mut uses = Vec::new();
        let mut goals = Vec::new();
        for touch in self.touches(references, tables)? {
            if !touch.judged {
                continue;
            }
            let point = self.point(&touch)?;
            let mut judge = || {
                self.judged(
                    references,
                    tables,
                    &touch.used,
                    &touch.named,
                    (touch.block, touch.up_to),
                    touch.how,
                    point,
                    touch.at,
                )
            };
            let verdict = match (touch.how, touch.used.first()) {
                (Touching::Empty { source, path }, _) => {
                    let root_type = self.root_type(source, touch.at)?;
                    if self
                        .lowered
                        .structural_parameters
                        .iter()
                        .chain(self.lowered.block_structural_parameters())
                        .any(|parameter| {
                            parameter.place == source
                                && parameter.access
                                    == terminal_psi::StructuralAccess::WriteOnlyBorrow
                        })
                    {
                        Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            touch.at,
                            "an empty observation cannot read write-only storage",
                        ))
                    } else if empty_types.declared_path_status(empty_contracts, root_type, path)
                        != terminal_semantics::inhabitation::Status::ProvedEmpty
                    {
                        Err(refusal(
                            RefusalReason::Unestablished,
                            self.machine,
                            touch.at,
                            "an empty observation has no proof that its actual subject is empty",
                        ))
                    } else {
                        judge()?
                    }
                }
                (Touching::Dispatch(edges), Some(subject)) => {
                    match self.roster(subject, edges, touch.at)? {
                        Ok(()) => judge()?,
                        Err(missing) => Err(missing),
                    }
                }
                (Touching::Dispatch(_), None) => {
                    return Err(self.foreign(touch.at, "a dispatch names no subject"));
                }
                (Touching::Whole | Touching::Leaf | Touching::Membership, _) => judge()?,
            };
            let verdict = verdict.map(|names| {
                if !names.is_empty() {
                    goals.push(CaseGoal {
                        at: touch.at,
                        point,
                        names,
                    });
                }
            });
            uses.push(StorageUse {
                at: touch.at,
                verdict,
            });
        }
        Ok((uses, goals))
    }

    /// Whether the window is still open at the point before `touch`: on
    /// some path the last write that could close it is the one that opened
    /// it.
    fn open_at(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        place: &Backing,
        by: OperationId,
        restored: &[OperationId],
        touch: &Touch<'_>,
    ) -> Checked<bool> {
        let mut budget = self.budget();
        budget.used = Some(self.point(touch)?);
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: place,
                by,
                restored,
            },
            (touch.block, touch.up_to),
            &mut budget,
            touch.at,
        )? == Reached::Open)
    }

    /// Whether `window` is open just before `operation`.
    pub(crate) fn open_before(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        window: &Window,
        operation: OperationId,
    ) -> Checked<bool> {
        let concerns = Construct::Operation(operation);
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "an operation has no point before it"))?;
        let operations = &self.block(block)?.operations;
        let mut budget = self.budget();
        budget.used = Some(
            before
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(block), |previous| {
                    ProgramPoint::AfterOperation(operations[previous].id)
                }),
        );
        Ok(self.reaching(
            references,
            tables,
            Asked::Window {
                backing: &window.backing,
                by: window.opened_by,
                restored: &window.restored,
            },
            (block, before),
            &mut budget,
            concerns,
        )? == Reached::Open)
    }

    /// Whether `touch` is a consumption point of `window` that the window
    /// reaches open. dependent_values.md, "Invariant windows": "The domain
    /// must be proved again at the next consumption point".
    ///
    /// A window a store opened is on a value that was established, and is
    /// consumed where that value is relied on as a member of its domain:
    ///
    /// - "A read relying on the domain or a dependent coupling.": a whole
    ///   read of the place or of a place that contains it (a whole copy, a
    ///   record operand, a record stored into another place), which
    ///   supplies the value under its type; and a field read, or a
    ///   dispatch's bound payload, beneath the place that takes a clause of
    ///   its storage's type as a premise. A field read or a dispatch that
    ///   takes none, and a case test, learn nothing from the domain and
    ///   consume nothing.
    /// - "Borrow creation or a call consuming the affected domain.": a
    ///   call's record argument that is the place or contains it.
    /// - "Transfer, return, scope expiration or loan handback releasing the
    ///   relevant custody or supplying a value under that domain.": a
    ///   record return and a record passed on an edge.
    ///
    /// - "Boundary/capability-carrying calls that may observe or expose the
    ///   affected storage", and scope expiration: every call, and every
    ///   return or terminal transfer, consumes every window open there.
    ///
    /// "A call need not close an unrelated domain window when its complete
    /// access, effect and outcome contracts prove that it cannot observe or
    /// expose the broken coupling ... Unknown access/effects are treated
    /// conservatively." The tables hold no callee summary, so nothing here
    /// proves a call unrelated, and none is treated as one.
    ///
    /// A window a zero establishment opened is on storage that holds no
    /// valid value yet: "A zeroed storage representation can be accessed as
    /// an established value only after its default-domain obligations
    /// hold." Every read under its root that still observes a leaf the
    /// declaration zeroed consumes it, a field read included.
    fn consumes(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        touch: &Touch<'_>,
        backings: &TouchBackings,
        window: &Window,
    ) -> Checked<bool> {
        let watched = &window.backing;
        let released = touch.releases && !window.initial;
        let aimed = released
            || backings.used.iter().any(|used| {
                overlap(used, watched)
                    && (window.initial
                        || matches!(touch.how, Touching::Whole) && !watched.strictly_contains(used))
            })
            || backings.relied.iter().any(|leaf| overlap(leaf, watched));
        if !aimed
            || !self.open_at(
                references,
                tables,
                watched,
                window.opened_by,
                &window.restored,
                touch,
            )?
        {
            return Ok(false);
        }
        if !window.initial {
            return Ok(true);
        }
        for (raw, used) in touch.used.iter().zip(&backings.used) {
            if !overlap(used, watched) {
                continue;
            }
            if self.any_leaf(
                raw,
                touch.at,
                references,
                |_, _| false,
                |references, leaf| {
                    let leaf = self.backing_for_touch(references, leaf, touch)?;
                    if overlap(&leaf, watched) {
                        self.open_at(references, tables, &leaf, window.opened_by, &[], touch)
                    } else {
                        Ok(false)
                    }
                },
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn backing_for_touch(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        touch: &Touch<'_>,
    ) -> Checked<Backing> {
        match touch.cleanup {
            Some((edge, ordinal)) => {
                self.cleanup_backing(references, place, edge, ordinal, touch.at)
            }
            None => self.backing(references, place, touch.block, touch.up_to, touch.at),
        }
    }

    fn block_point(&self, block: BlockId, up_to: usize) -> Checked<ProgramPoint> {
        let operations = &self.block(block)?.operations;
        Ok(match operations[..up_to.min(operations.len())].last() {
            Some(operation) => ProgramPoint::AfterOperation(operation.id),
            None => ProgramPoint::BlockEntry(block),
        })
    }

    /// The point a clause is proved at for a consumption: on the edge of a
    /// terminator that has one, and otherwise just before the operation or
    /// at the end of the block.
    fn point(&self, touch: &Touch<'_>) -> Checked<ProgramPoint> {
        if let Some((edge, action_ordinal)) = touch.cleanup {
            return Ok(ProgramPoint::BeforeCleanup {
                edge,
                action_ordinal,
            });
        }
        if let Construct::Edge(edge) = touch.at {
            return Ok(ProgramPoint::Edge(edge));
        }
        self.block_point(touch.block, touch.up_to)
    }

    /// Every consumption point each window reaches open, in block and
    /// operation order, with the window's clause stated over what its place
    /// holds there. The clause is proved again at each of them.
    pub(crate) fn consumptions(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        windows: &[Window],
    ) -> Checked<Vec<Consumption>> {
        let mut found = Vec::new();
        if windows.is_empty() {
            return Ok(found);
        }
        for touch in self.touches(references, tables)? {
            let backings = TouchBackings {
                used: touch
                    .used
                    .iter()
                    .map(|place| self.backing_for_touch(references, place, &touch))
                    .collect::<Checked<Vec<_>>>()?,
                relied: touch
                    .relied
                    .iter()
                    .map(|place| self.backing_for_touch(references, place, &touch))
                    .collect::<Checked<Vec<_>>>()?,
            };
            for (position, window) in windows.iter().enumerate() {
                if !self.consumes(references, tables, &touch, &backings, window)? {
                    continue;
                }
                found.push(Consumption {
                    window: position,
                    at: touch.at,
                    point: self.point(&touch)?,
                    goal: self.stated(
                        references,
                        tables,
                        &window.owner,
                        touch.block,
                        touch.up_to,
                        self.point(&touch)?,
                        Construct::Obligation(window.obligation),
                    ),
                });
            }
        }
        Ok(found)
    }
}

fn position_of(cases: &[StructuralCaseDeclaration], case: StructuralCaseId) -> usize {
    cases
        .iter()
        .position(|declared| declared.id == case)
        .unwrap_or(usize::MAX)
}

/// The names of a data type's `requires` clause, standing for what the
/// place `place` of that type holds at one point: each field the one value
/// the walk finds there, each case test whether the walk finds that case.
struct Held<'s, 'a> {
    point: Option<ProgramPoint>,
    storage: &'s Storage<'a>,
    references: &'s mut DescriptorAnalysis<'a>,
    tables: &'s MachineTables,
    place: &'s Lineage,
    block: BlockId,
    up_to: usize,
    concerns: Construct,
}

/// Extend a clause's exact path. The storage walk independently checks each
/// field, case, index and referent step against the type reached by the
/// previous segment, so a clause through a stored reference names what the
/// reference actually lends there.
fn extended(
    mut place: Lineage,
    path: &[CanonicalStructuralPathSegment],
) -> Result<Lineage, crate::Unbound> {
    for segment in path {
        place.segments.push(match segment {
            CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
            CanonicalStructuralPathSegment::Case(case) => Segment::Case(*case),
            CanonicalStructuralPathSegment::FixedIndex(position) => Segment::FixedIndex(*position),
            CanonicalStructuralPathSegment::Referent => Segment::Referent,
        });
    }
    Ok(place)
}

impl<'a> Held<'_, 'a> {
    fn at_place<'p>(&'p mut self, place: &'p Lineage) -> Held<'p, 'a> {
        Held {
            point: self.point,
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            place,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
        }
    }

    /// The place a clause's path names beneath the value the clause is
    /// about. The clause's root stands for `self` and for nothing else.
    fn beneath(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Unsupported(
                "a data clause names storage other than its own value",
            ));
        }
        extended(self.place.clone(), path)
    }
}

/// Input substitution and returned storage share the existing clause binding
/// interface. The result uses its actual returned storage, and borrowed inputs
/// use their captured storage at completion. Owned inputs and explicit entry
/// reads keep the input observation. All use the same checked storage walk.
pub(crate) struct Returned<'s, 'a, Inputs> {
    inputs: Inputs,
    input_formals: &'s [terminal_psi::StructuralParameterDeclaration],
    storage: &'s Storage<'a>,
    tables: &'s MachineTables,
    structural: Option<(PlaceId, Lineage)>,
    scalar: Option<(ValueId, ValueId)>,
    point: ProgramPoint,
    concerns: Construct,
}

/// Keep the actual place selected when the invocation's arguments were
/// evaluated. A completion read changes its observation point, never the
/// argument or the reference identity it follows.
pub(crate) trait InputPlaces<'a>: crate::Bindings<Error = crate::Unbound> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a>;
    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound>;
}

impl<'s, 'a, Inputs: InputPlaces<'a>> Returned<'s, 'a, Inputs> {
    fn formal_access(
        &self,
        root: PlaceId,
    ) -> Result<terminal_psi::StructuralAccess, crate::Unbound> {
        terminal_psi::StructuralParameterDeclaration::find_by_place(self.input_formals, root)
            .map(|formal| formal.access)
            .ok_or(crate::Unbound::Unsupported(
                "a completion clause names storage that is no formal",
            ))
    }

    fn result_place(&self, root: PlaceId) -> Option<&Lineage> {
        let (declared, actual) = self.structural.as_ref()?;
        (*declared == root || (actual.segments.is_empty() && actual.root == root)).then_some(actual)
    }

    /// The data subject a clause of the result names when `root` is the
    /// declared structural result, and `None` for any other storage.
    fn result_subject(&self, root: PlaceId) -> Result<Option<PlaceId>, crate::Unbound> {
        if self.result_place(root).is_none() {
            return Ok(None);
        }
        terminal_check_tables::program::self_place()
            .map(Some)
            .ok_or(crate::Unbound::Unsupported("data subject identity"))
    }

    fn owned_inputs(&mut self, root: PlaceId) -> Result<&mut Inputs, crate::Unbound> {
        if self.formal_access(root)? != terminal_psi::StructuralAccess::Owned {
            return Err(crate::Unbound::Unsupported(
                "borrowed completion storage has no post-call observation",
            ));
        }
        Ok(&mut self.inputs)
    }

    fn held(&mut self) -> Result<Held<'_, 'a>, crate::Unbound> {
        let (_, place) = self.structural.as_ref().ok_or(crate::Unbound::Unsupported(
            "no structural result correspondence",
        ))?;
        let (block, up_to) = self
            .storage
            .graph
            .locate(self.point)
            .map_err(crate::Unbound::Refused)?;
        Ok(Held {
            point: Some(self.point),
            storage: self.storage,
            references: self.inputs.references(),
            tables: self.tables,
            place,
            block,
            up_to,
            concerns: self.concerns,
        })
    }

    fn held_at<'p>(&'p mut self, place: &'p Lineage) -> Result<Held<'p, 'a>, crate::Unbound> {
        let (block, up_to) = self
            .storage
            .graph
            .locate(self.point)
            .map_err(crate::Unbound::Refused)?;
        Ok(Held {
            point: Some(self.point),
            storage: self.storage,
            references: self.inputs.references(),
            tables: self.tables,
            place,
            block,
            up_to,
            concerns: self.concerns,
        })
    }
}

impl<'a, Inputs: InputPlaces<'a>> crate::Bindings for Returned<'_, 'a, Inputs> {
    type Error = crate::Unbound;

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        if self
            .structural
            .as_ref()
            .is_some_and(|(declared, _)| *declared == subject.root())
        {
            return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                self.whole_input(subject.root())?,
                subject.path().to_vec(),
            ));
        }
        self.formal_access(subject.root())?;
        self.inputs.identity_input(subject)
    }
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        if let Some((declared, actual)) = self.structural.clone()
            && declared == root
            && actual.segments.is_empty()
        {
            let (block, up_to) = self
                .storage
                .graph
                .locate(self.point)
                .map_err(crate::Unbound::Refused)?;
            let mut trace = self.storage.budget();
            trace.observations = Observations::WholeInput;
            if let Ok(Reached::Input(origin)) = self.storage.reaching(
                self.inputs.references(),
                self.tables,
                Asked::Contents(&actual),
                (block, up_to),
                &mut trace,
                self.concerns,
            ) {
                return Ok(origin);
            }
            return Ok(actual.root);
        }
        let _ = self.formal_access(root)?;
        self.inputs.whole_input(root)
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some((formal, actual)) = self.scalar
            && id == formal
        {
            if self.tables.values.get(actual).map(|row| row.scalar_type) != Some(scalar_type) {
                return Err(crate::Unbound::Unsupported(
                    "returned scalar type differs from its contract",
                ));
            }
            return Ok(ScalarTerm::value(actual, scalar_type));
        }
        self.inputs.value(id, scalar_type)
    }
    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(subject) = self.result_subject(root)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Unsupported(
                    "a result has no invocation-entry contents",
                ));
            }
            return self.held()?.field(version, subject, path, scalar_type);
        }
        let access = self.formal_access(root)?;
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || access == terminal_psi::StructuralAccess::Owned
        {
            return self.inputs.field(version, root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        let subject = terminal_check_tables::program::self_place()
            .ok_or(crate::Unbound::Unsupported("data subject identity"))?;
        self.held_at(&actual)?.field(
            semantic_vocabulary::ContentPlaceVersion::Current,
            subject,
            &[],
            scalar_type,
        )
    }
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, _)) = path.split_last() {
            if self
                .structural
                .as_ref()
                .is_some_and(|(declared, _)| *declared == root)
            {
                return Err(crate::Unbound::Unproved(
                    "the returned storage needs its own alignment correspondence",
                ));
            }
            // A loan keeps its location through completion. The input binding
            // accepts the correspondence only if the selected address is stable.
            return self.inputs.structural_read(root, path, ty);
        }
        // The selectors have already been substituted into this activation.
        // Resolve the returned storage or the actual borrowed input at completion.
        let (actual, shared_input) = if let Some(result) = self.result_place(root) {
            (result.clone(), false)
        } else {
            let access = self.formal_access(root)?;
            if access == StructuralAccess::Owned {
                return self.inputs.structural_read(root, path, ty);
            }
            if !terminal_psi::structural_access_covers(access, StructuralAccess::SharedBorrow) {
                return Err(crate::Unbound::Unsupported(
                    "a clause reads a write-only input",
                ));
            }
            (
                self.inputs.input_place(root, &[])?,
                access == StructuralAccess::SharedBorrow,
            )
        };
        let observed = indexed_place(
            self.storage,
            self.inputs.references(),
            self.tables,
            actual,
            path,
            self.point,
        )
        .and_then(|leaf| self.held_at(&leaf)?.observation(&leaf, ty));
        match observed {
            Err(crate::Unbound::Unproved(_)) if shared_input => {
                self.inputs.structural_read(root, path, ty)
            }
            other => other,
        }
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if let Some(subject) = self.result_subject(root)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Unsupported(
                    "a result has no invocation-entry contents",
                ));
            }
            return self
                .held()?
                .field_alternatives(version, subject, path, scalar_type);
        }
        let access = self.formal_access(root)?;
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || access == StructuralAccess::Owned
        {
            return self
                .inputs
                .field_alternatives(version, root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        self.held_at(&actual)?
            .observation_alternatives(&actual, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(subject) = self.result_subject(root)? {
            return self.held()?.extent(subject, path, scalar_type);
        }
        if self.formal_access(root)? == terminal_psi::StructuralAccess::Owned {
            return self.inputs.extent(root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        self.held_at(&actual)?.extent_of(&actual, scalar_type)
    }
    /// A shared input view shows at completion the bytes it showed at entry:
    /// nothing writes through a shared borrow.
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(subject) = self.result_subject(root)? {
            return self.held()?.byte_predicate(predicate, subject, path);
        }
        if self.formal_access(root)? != terminal_psi::StructuralAccess::SharedBorrow {
            return Err(crate::Unbound::Unsupported(
                "a byte predicate at completion of other than a shared input view",
            ));
        }
        self.inputs.byte_predicate(predicate, root, path)
    }
    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        if let Some(subject) = self.result_subject(root)? {
            return self.held()?.case(subject, path, case);
        }
        self.owned_inputs(root)?.case(root, path, case)
    }
}

/// See `Storage::at_entry`.
pub(crate) struct AtEntry<'s, 'a> {
    storage: &'s Storage<'a>,
    references: &'s mut DescriptorAnalysis<'a>,
    tables: &'s MachineTables,
    /// See `Storage::at_entry_over_shared_inputs`.
    over_shared_inputs: bool,
}

impl AtEntry<'_, '_> {
    fn observation(
        &self,
        leaf: Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let storage = self.storage;
        let concerns = Construct::Machine;
        let kind = storage
            .root_kind(leaf.root, concerns)
            .map_err(crate::Unbound::Refused)?;
        if !matches!(kind, StructuralPlaceKind::Parameter { .. }) {
            return Err(crate::Unbound::Unsupported(
                "an entry clause names storage that is no formal",
            ));
        }
        if !matches!(
            storage
                .shape(&leaf, concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(_)
        ) {
            return Err(crate::Unbound::Unsupported(
                "an entry clause names storage that is no scalar field",
            ));
        }
        let held = storage
            .interned(self.tables, &leaf, concerns)
            .map_err(crate::Unbound::Refused)?
            .and_then(|place| storage.boundaries.entry.get(index(place.get())).copied())
            .flatten()
            .ok_or(crate::Unbound::Unproved(
                "no operation names the field, so its entry content has no value identity",
            ))?;
        let held_type = self
            .tables
            .values
            .checked(held, storage.machine, concerns)
            .map_err(crate::Unbound::Refused)?
            .scalar_type;
        if held_type != scalar_type {
            return Err(crate::Unbound::Unsupported(
                "a formal's field holds a value of another type than its clause term",
            ));
        }
        Ok(ScalarTerm::value(held, scalar_type))
    }
}

impl crate::Bindings for AtEntry<'_, '_> {
    type Error = crate::Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        self.input_place(root, &[]).map(|place| place.root)
    }

    /// Entry propositions can name only projections whose scalar sources
    /// belong to this machine. Rejoin them at the same owner as call imports.
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Ok(ScalarTerm::value(id, scalar_type))
    }

    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.observation(self.input_place(root, path)?, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let input = self.input_place(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .storage
                .bind_alignment(self.tables, &input, location, ty);
        }
        let actual = match indexed_place(
            self.storage,
            self.references,
            self.tables,
            input.clone(),
            path,
            ProgramPoint::BlockEntry(self.storage.lowered.entry),
        ) {
            Ok(actual) => actual,
            Err(error @ crate::Unbound::Unproved(_)) => {
                return self
                    .storage
                    .entry_read(self.tables, &input, path, ty, EntryContents::Unwritten)
                    .ok_or(error);
            }
            Err(error) => return Err(error),
        };
        let captured = self
            .storage
            .interned(self.tables, &actual, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .is_some();
        if captured && !self.over_shared_inputs {
            return self.observation(actual, ty);
        }
        // A cell no operation captures still names the input's entry
        // contents, with its selectors stated over this machine's values,
        // the form a call gives the same cell (`AtCall::structural_read`).
        match self
            .storage
            .entry_read(self.tables, &input, path, ty, EntryContents::Unwritten)
        {
            Some(read) => Ok(read),
            None if captured => self.observation(actual, ty),
            None => Err(crate::Unbound::Unproved(
                "no operation captures this indexed input at entry",
            )),
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut leaf = extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )?;
        leaf.segments.push(Segment::Extent);
        self.observation(leaf, ScalarType::Integer(scalar_type))
    }

    /// The machine's own shared input view keeps its entry bytes, so the
    /// predicate of them stays the term over that input.
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.input_place(root, path)?;
        Ok(ScalarTerm::byte_sequence_predicate(
            predicate,
            root,
            path.to_vec(),
        ))
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        // An entry clause tests the case the place's entry names stand for:
        // `outcome in Outcome::Good` assumes that name true, and
        // `(outcome in Outcome::Good) || flag` a disjunction over it.
        let place = extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )?;
        self.storage
            .interned(self.tables, &place, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .and_then(|exact| case_name(&self.storage.boundaries.entry_cases, exact, case))
            .map(crate::CaseAnswer::Named)
            .ok_or(crate::Unbound::Unsupported(
                "an entry clause tests the case of storage that has no entry name",
            ))
    }
}

impl<'a> InputPlaces<'a> for AtEntry<'_, 'a> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a> {
        self.references
    }

    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        // An entry condition names the supplied value symbolically. Only an
        // executable observation needs read permission from this formal.
        terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            root,
        )
        .ok_or(crate::Unbound::Unsupported(
            "a clause names storage that is no input",
        ))?;
        extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )
    }
}

/// See `Storage::at_call`.
pub(crate) struct AtCall<'s, 'a> {
    storage: &'s Storage<'a>,
    references: &'s mut DescriptorAnalysis<'a>,
    tables: &'s MachineTables,
    scalars: Vec<ValueId>,
    /// The record actuals, in the callee's structural lane order.
    places: Vec<Lineage>,
    callee_formals: &'s [terminal_psi::StructuralParameterDeclaration],
    extent_owner: Option<MachineId>,
    block: BlockId,
    up_to: usize,
    concerns: Construct,
}

/// A logical application's subjects, each read where its edge leaves.
struct TheoremSubjects<'t, 's, 'a> {
    subjects: &'t [ScalarTerm],
    /// Each sum subject's place in the contract, and the sum formal of this
    /// machine the application gives it.
    sums: &'t [(PlaceId, PlaceId)],
    held: AtCall<'s, 'a>,
}

impl TheoremSubjects<'_, '_, '_> {
    fn is_formal(&self, place: PlaceId) -> bool {
        self.held
            .callee_formals
            .iter()
            .any(|formal| formal.place == place)
    }

    /// The place at `path` beneath a sum this machine establishes, read in
    /// place as a record it establishes is.
    fn established(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        let storage = self.held.storage;
        let concerns = self.held.concerns;
        let base = Lineage {
            root,
            segments: Vec::new(),
        };
        let established =
            storage
                .projection_type(&base, concerns)
                .ok_or(crate::Unbound::Unsupported(
                    "logical sum subject has no type",
                ))?;
        storage.actual_projection(&base, established, path, concerns)
    }

    fn sum(&self, root: PlaceId) -> Result<PlaceId, crate::Unbound> {
        self.sums
            .iter()
            .find(|(subject, _)| *subject == root)
            .map(|&(_, actual)| actual)
            .ok_or(crate::Unbound::Unsupported(
                "a logical contract's clause observes storage",
            ))
    }
}

impl crate::Bindings for TheoremSubjects<'_, '_, '_> {
    type Error = crate::Unbound;

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let subject = usize::try_from(id.get() - 1)
            .ok()
            .and_then(|position| self.subjects.get(position))
            .filter(|subject| subject.scalar_type() == scalar_type)
            .ok_or(crate::Unbound::Unsupported(
                "logical clause names a subject the application does not supply",
            ))?;
        match subject {
            ScalarTerm::IntegerField {
                version,
                root,
                path,
                ..
            }
            | ScalarTerm::BooleanField {
                version,
                root,
                path,
            }
            | ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                ..
            } if self
                .held
                .callee_formals
                .iter()
                .any(|formal| formal.place == *root) =>
            {
                crate::Bindings::field(&mut self.held, *version, *root, path, scalar_type)
            }
            // A record this machine establishes is read in place: its
            // contents reaching the edge are the subject's value.
            ScalarTerm::IntegerField { root, path, .. }
            | ScalarTerm::BooleanField { root, path, .. }
            | ScalarTerm::IeeeFloatField { root, path, .. } => {
                let storage = self.held.storage;
                let concerns = self.held.concerns;
                let base = Lineage {
                    root: *root,
                    segments: Vec::new(),
                };
                let established =
                    storage
                        .projection_type(&base, concerns)
                        .ok_or(crate::Unbound::Unsupported(
                            "logical data subject's record has no type",
                        ))?;
                let place = storage.actual_projection(&base, established, path, concerns)?;
                self.held.held_at(&place).observation(&place, scalar_type)
            }
            other => Ok(other.clone()),
        }
    }

    // A sum subject's case and payloads are those of the sum the application
    // gives it, held where the edge leaves: a formal's through the call-site
    // bindings, and an established sum's read in place.
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, crate::Unbound> {
        let actual = self.sum(root)?;
        if !self.is_formal(actual) {
            return Ok(actual);
        }
        crate::Bindings::whole_input(&mut self.held, actual)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.sum(root)?;
        if self.is_formal(actual) {
            return crate::Bindings::field(&mut self.held, version, actual, path, scalar_type);
        }
        let place = self.established(actual, path)?;
        self.held.held_at(&place).observation(&place, scalar_type)
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<CaseAnswer, crate::Unbound> {
        let actual = self
            .sum(root)
            .map_err(|_| crate::Unbound::Unsupported("a logical contract's clause tests a case"))?;
        if self.is_formal(actual) {
            return crate::Bindings::case(&mut self.held, actual, path, case);
        }
        let place = self.established(actual, path)?;
        self.held
            .held_at(&place)
            .case_at(&place, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the sum a theorem is applied to holds there",
            ))
    }
}

impl<'a> AtCall<'_, 'a> {
    fn actual(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        // The callee's root is one of its record formals; the actual is the
        // place at the same position of the structural lane.
        let formal = self
            .callee_formals
            .iter()
            .find(|parameter| parameter.place == root)
            .ok_or(crate::Unbound::Unsupported(
                "clause names storage that is no record formal of the callee",
            ))?;
        self.storage.actual_projection(
            self.contract_actual(formal)?,
            formal.structural_type,
            path,
            self.concerns,
        )
    }

    fn readable_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        if !terminal_psi::structural_access_covers(
            formal.access,
            terminal_psi::StructuralAccess::SharedBorrow,
        ) {
            return Err(crate::Unbound::Unsupported(
                "a clause reads a write-only input",
            ));
        }
        self.contract_actual(formal)
    }

    fn contract_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        usize::try_from(formal.position)
            .ok()
            .and_then(|position| self.places.get(position))
            .ok_or(crate::Unbound::Unsupported(
                "clause names storage that is no record formal of the callee",
            ))
    }

    pub(crate) fn observations(&mut self) -> CallObservations<'_, 'a> {
        let mut readable = Vec::new();
        for (position, formal) in self.callee_formals.iter().enumerate() {
            let Ok(actual) = self.readable_actual(formal) else {
                continue;
            };
            let mut place = actual.clone();
            for _ in 0..=self.storage.lowered.structural_places.len() {
                let source = self.transfer_source(&place);
                readable.push((place, position));
                let Some(source) = source else {
                    break;
                };
                place = source;
            }
        }
        readable.sort_unstable();
        CallObservations {
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            callee_formals: self.callee_formals,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
            readable,
            places: &self.places,
            extents: None,
            contents: BTreeMap::new(),
            projections: None,
            terms: Vec::new(),
        }
    }

    /// Trace the whole value at a root through copies and incoming edges
    /// to the input or operation that established it.
    fn reaching_whole_root(&mut self, root: PlaceId) -> Result<Reached, crate::Unbound> {
        let whole = Lineage {
            root,
            segments: Vec::new(),
        };
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        self.storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&whole),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)
    }

    /// An inline cell of a caller input that still holds its entry
    /// contents: a shared input always, a `@mutable` one when its whole
    /// contents reach this call from entry unchanged. A clause may name that
    /// cell even if no operation captures its index.
    fn entry_input_read(
        &mut self,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        let reached = self.reaching_whole_root(actual.root)?;
        let contents = if reached == Reached::Input(actual.root) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        if let Some(read) = self
            .storage
            .entry_read(self.tables, actual, path, ty, contents)
        {
            return Ok(Some(read));
        }
        // An actual whose whole value is still another input's entry value,
        // such as a slice lent on unchanged, names that input's storage. The
        // copy carries the descriptor, not the storage behind it, so the
        // source's own contents are traced separately: a `@mutable` source
        // is named only where no write has reached it on any path.
        let Reached::Input(source) = reached else {
            return Ok(None);
        };
        if source == actual.root {
            return Ok(None);
        }
        let source_reached = self.reaching_whole_root(source)?;
        let contents = if source_reached == Reached::Input(source) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        let source = Lineage {
            root: source,
            segments: actual.segments.clone(),
        };
        Ok(self
            .storage
            .entry_read(self.tables, &source, path, ty, contents))
    }

    /// Find the source named by the operation that established this actual.
    /// This only nominates a formal path. Its current contents are still
    /// checked at the actual, so copies do not carry facts across overwrites.
    fn transfer_source(&self, place: &Lineage) -> Option<Lineage> {
        let storage = self.storage;
        let StructuralPlaceKind::OperationResult { producer, .. } =
            storage.root_kind(place.root, self.concerns).ok()?
        else {
            return None;
        };
        let point = storage
            .graph
            .locate(ProgramPoint::AfterOperation(producer))
            .ok()?;
        let start = storage
            .log
            .partition_point(|row| (row.block, row.position) < point);
        storage.log[start..]
            .iter()
            .take_while(|row| (row.block, row.position) == point)
            .find_map(|row| {
                if row.backing.place.root != place.root || !row.backing.place.segments.is_empty() {
                    return None;
                }
                let Stored::Moved(source) = &row.stored else {
                    return None;
                };
                let mut source = source.clone();
                source.segments.extend_from_slice(&place.segments);
                (source != *place).then_some(source)
            })
    }

    fn held_at<'p>(&'p mut self, place: &'p Lineage) -> Held<'p, 'a> {
        Held {
            point: None,
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            place,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
        }
    }
}

/// Inference may encounter the same value in several facts. Its binding is
/// fixed for this call point, including observations that have no formal name.
pub(crate) struct CallObservations<'s, 'a> {
    storage: &'s Storage<'a>,
    references: &'s mut DescriptorAnalysis<'a>,
    tables: &'s MachineTables,
    callee_formals: &'s [terminal_psi::StructuralParameterDeclaration],
    block: BlockId,
    up_to: usize,
    concerns: Construct,
    readable: Vec<(Lineage, usize)>,
    places: &'s [Lineage],
    extents: Option<Vec<(Lineage, usize, ValueId)>>,
    contents: BTreeMap<(Lineage, ScalarType), Option<ScalarTerm>>,
    // Keep unvisited and unbound distinct. Only named observations keep a term.
    projections: Option<IdTable<ValueId, Option<Option<usize>>>>,
    terms: Vec<ScalarTerm>,
}

impl<'a> CallObservations<'_, 'a> {
    fn readable_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        if !terminal_psi::structural_access_covers(
            formal.access,
            terminal_psi::StructuralAccess::SharedBorrow,
        ) {
            return Err(crate::Unbound::Unsupported(
                "a clause reads a write-only input",
            ));
        }
        usize::try_from(formal.position)
            .ok()
            .and_then(|position| self.places.get(position))
            .ok_or(crate::Unbound::Unsupported(
                "clause names storage that is no record formal of the callee",
            ))
    }

    fn observed_place(&mut self, origin: ValueOrigin) -> Option<Lineage> {
        match origin {
            ValueOrigin::StorageContent { place, .. } => {
                lineage(self.storage.machine, &self.tables.places, place).ok()
            }
            ValueOrigin::Operation(operation) => {
                let operation = self.storage.operation(operation, self.concerns).ok()?;
                let leaf = self.storage.read_leaf(operation).ok()??;
                let (block, after) = self
                    .storage
                    .graph
                    .locate(ProgramPoint::AfterOperation(operation.id))
                    .ok()?;
                self.storage
                    .backing(
                        self.references,
                        &leaf,
                        block,
                        after.checked_sub(1)?,
                        self.concerns,
                    )
                    .ok()
                    .map(|backing| backing.place)
            }
            _ => None,
        }
    }

    fn held_at<'p>(&'p mut self, place: &'p Lineage) -> Held<'p, 'a> {
        Held {
            point: None,
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            place,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
        }
    }

    /// Each candidate value for a projected field sees the same contents at
    /// this call point. A different call, edge or storage version has its
    /// own observations.
    fn contents(&mut self, place: Lineage, ty: ScalarType) -> Option<ScalarTerm> {
        let key = (place, ty);
        if let Some(held) = self.contents.get(&key) {
            return held.clone();
        }
        let held = self.held_at(&key.0).observation(&key.0, ty).ok();
        self.contents.insert(key, held.clone());
        held
    }

    /// The input behind a shared borrow, where descriptor replay authenticates
    /// one fixed address in an immutable machine parameter.
    fn shared_input_origin(
        &mut self,
        actual: &Lineage,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Option<Lineage> {
        if formal.access != StructuralAccess::SharedBorrow {
            return None;
        }
        let backing = self
            .storage
            .backing(
                self.references,
                actual,
                self.block,
                self.up_to,
                self.concerns,
            )
            .ok()?;
        let origin = backing.single_place()?;
        let input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            origin.root,
        )?;
        (input.access == StructuralAccess::SharedBorrow
            && origin
                .segments
                .iter()
                .all(|segment| matches!(segment, Segment::Field(_) | Segment::FixedIndex(_)))
            && self.storage.projection_type(origin, self.concerns)? == formal.structural_type)
            .then(|| origin.clone())
    }

    /// An unnamed inline cell of a shared machine input has established
    /// contents but no entry value identity. A runtime-index child names the
    /// dynamic read, so it cannot supply a fixed index's entry identity.
    fn named_shared_indices(
        &self,
        origin: &Lineage,
        array: &[CanonicalStructuralPathSegment],
    ) -> Option<impl Iterator<Item = u64> + '_> {
        let array = extended(origin.clone(), array).ok()?;
        let places = &self.tables.places;
        let children = match self
            .storage
            .interned(self.tables, &array, self.concerns)
            .ok()?
        {
            Some(owner) => places.get(owner)?.children.as_slice(),
            None => &[],
        };
        Some(
            children
                .iter()
                .filter_map(|child| match places.get(*child)?.origin {
                    PlaceOrigin::Projection {
                        segment: Segment::FixedIndex(index),
                        ..
                    } => Some(index),
                    _ => None,
                }),
        )
    }

    /// Fixed-array element indices actually named in this machine's place table
    /// or write log, keyed by the enclosing `FixedArray`'s `StructuralTypeId`.
    ///
    /// `Held::observation` can yield a `ScalarTerm::Value` for a fixed-array
    /// element only when a concrete `Segment::FixedIndex(i)` exists in
    /// `tables.places` (entry or post-call snapshots) or in `storage.log`
    /// (array literals or indexed stores), possibly carried across whole moves.
    /// Walking every `0..length` index on non-shared actuals visits untouched
    /// nested fixed arrays combinatorially and fills `self.contents` with
    /// millions of `None` entries.
    fn observed_fixed_indices(&self) -> Vec<(StructuralTypeId, u64)> {
        let peel = |mut ty: StructuralTypeId| {
            while let Some(StructuralTypeShape::Reference { referent, .. }) =
                terminal_psi::find_structural_type(self.storage.types, ty).map(|d| &d.shape)
            {
                ty = *referent;
            }
            ty
        };
        let mut found: Vec<(StructuralTypeId, u64)> = Vec::new();
        for (_, row) in self.tables.places.iter() {
            let PlaceOrigin::Projection {
                parent,
                segment: Segment::FixedIndex(index),
            } = row.origin
            else {
                continue;
            };
            if let Ok(parent_lineage) = lineage(self.storage.machine, &self.tables.places, parent)
                && let Some(array_type) =
                    self.storage.projection_type(&parent_lineage, self.concerns)
            {
                found.push((peel(array_type), index));
            }
        }
        let mut record_lineage = |place: &Lineage| {
            if !place
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::FixedIndex(_)))
            {
                return;
            }
            for (pos, segment) in place.segments.iter().enumerate() {
                if let Segment::FixedIndex(index) = *segment {
                    let prefix = Lineage {
                        root: place.root,
                        segments: place.segments[..pos].to_vec(),
                    };
                    if let Some(array_type) = self.storage.projection_type(&prefix, self.concerns) {
                        found.push((peel(array_type), index));
                    }
                }
            }
        };
        for row in &self.storage.log {
            if !matches!(
                row.stored,
                Stored::Value(_) | Stored::ErasedScalar(_) | Stored::Moved(_) | Stored::Established
            ) {
                continue;
            }
            for address_index in 0..row.backing.address_count() {
                record_lineage(row.backing.address(address_index));
            }
            if let Stored::Moved(source) = &row.stored {
                record_lineage(source);
            }
        }
        for block in &self.storage.lowered.blocks {
            for operation in &block.operations {
                if let Ok(Some(leaf)) = self.storage.read_leaf(operation) {
                    record_lineage(&leaf);
                }
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// Callee names of the scalar fields, descriptor lengths and fixed array elements of each
    /// readable structural input, with the caller value each holds at this
    /// arrival.
    ///
    /// A value is named in the callee by the field it was read from. After
    /// `main.sp = main.k`, the value of `main.k` is also what `main.sp` holds,
    /// so a guard `main.sp < 8` before the call states its bound under the
    /// callee's `main.k` and the callee learns nothing of `main.sp`. Crossing
    /// each held field like a scalar formal lets the description state
    /// `main.sp == main.k` as well. An element of a fixed-length array
    /// crosses the same way, named by the read `items[0]` a call states for
    /// that cell, so a caller's guard `items[0] == 7` reaches a private
    /// helper that receives `@items`. This is inference only: every arrival
    /// still proves the resulting condition. Case payloads, elements of an
    /// input that is not a shared loan and elements of arrays whose length
    /// is not a literal are not walked, and at most a fixed number of leaves
    /// cross per arrival.
    pub(crate) fn field_crossings(&mut self) -> Vec<(ScalarTerm, ScalarTerm)> {
        enum Read {
            Scalar(ScalarType),
            Extent,
        }
        const MAXIMUM_FIELD_CROSSINGS: usize = 256;
        let mut crossings = Vec::new();
        let mut observed_indices: Option<Vec<(StructuralTypeId, u64)>> = None;
        let types = self.storage.types;
        let formals = self.callee_formals;
        let leaf_type =
            |structural_type| match terminal_psi::find_structural_type(types, structural_type)
                .map(|declaration| &declaration.shape)
            {
                Some(StructuralTypeShape::PrimitiveScalar(
                    scalar_type @ (ScalarType::Integer(_) | ScalarType::Boolean),
                )) => Some(*scalar_type),
                _ => None,
            };
        for declaration in formals {
            let Ok(actual) = self.readable_actual(declaration).cloned() else {
                continue;
            };
            let shared = self.shared_input_origin(&actual, declaration);
            let mut pending = vec![(declaration.structural_type, Vec::new())];
            while let Some((structural_type, path)) = pending.pop() {
                // Each scalar leaf directly below this storage, with its path.
                let mut leaves = Vec::new();
                match terminal_psi::find_structural_type(types, structural_type)
                    .map(|declaration| &declaration.shape)
                {
                    Some(StructuralTypeShape::Record { fields, .. }) => {
                        for field in fields {
                            let mut field_path: Vec<CanonicalStructuralPathSegment> = path.clone();
                            field_path.push(CanonicalStructuralPathSegment::Field(field.id));
                            match field.field_type {
                                StructuralFieldType::Scalar(
                                    scalar_type @ (ScalarType::Integer(_) | ScalarType::Boolean),
                                ) => leaves.push((field_path, Read::Scalar(scalar_type))),
                                ref field if is_stored_view(field) => {
                                    leaves.push((field_path, Read::Extent))
                                }
                                StructuralFieldType::Structural(nested) => {
                                    pending.push((nested, field_path));
                                }
                                _ => {}
                            }
                        }
                    }
                    // An element's name is the read a call or entry clause
                    // states for that cell, which exists only for a shared
                    // input (`Storage::entry_read`). Elements of other
                    // inputs would only add names nothing can match.
                    Some(StructuralTypeShape::FixedArray { element, length })
                        if declaration.access == StructuralAccess::SharedBorrow =>
                    {
                        let Some(length) = length.literal() else {
                            continue;
                        };
                        let scalar = leaf_type(*element);
                        let end = if scalar.is_some() {
                            length.min((MAXIMUM_FIELD_CROSSINGS - crossings.len()) as u64)
                        } else {
                            length
                        };
                        let positions: Vec<u64> = match shared
                            .as_ref()
                            .and_then(|origin| self.named_shared_indices(origin, &path))
                        {
                            Some(named) => named.take_while(|index| *index < end).collect(),
                            None => {
                                let observed = observed_indices
                                    .get_or_insert_with(|| self.observed_fixed_indices());
                                let mut actual_array_type = self
                                    .storage
                                    .actual_projection(
                                        &actual,
                                        declaration.structural_type,
                                        &path,
                                        self.concerns,
                                    )
                                    .ok()
                                    .and_then(|place| {
                                        self.storage.projection_type(&place, self.concerns)
                                    })
                                    .unwrap_or(structural_type);
                                while let Some(StructuralTypeShape::Reference {
                                    referent, ..
                                }) =
                                    terminal_psi::find_structural_type(types, actual_array_type)
                                        .map(|d| &d.shape)
                                {
                                    actual_array_type = *referent;
                                }
                                let start =
                                    observed.partition_point(|(ty, _)| *ty < actual_array_type);
                                observed[start..]
                                    .iter()
                                    .take_while(|(ty, index)| {
                                        *ty == actual_array_type && *index < length
                                    })
                                    .map(|(_, index)| *index)
                                    .collect()
                            }
                        };
                        for position in positions {
                            let mut element_path = path.clone();
                            element_path.push(CanonicalStructuralPathSegment::FixedIndex(position));
                            match scalar {
                                Some(scalar_type) => {
                                    leaves.push((element_path, Read::Scalar(scalar_type)))
                                }
                                None => pending.push((*element, element_path)),
                            }
                        }
                    }
                    Some(shape)
                        if shape.is_borrowed_byte_view()
                            || matches!(shape, StructuralTypeShape::ElementView { .. }) =>
                    {
                        leaves.push((path, Read::Extent))
                    }
                    _ => continue,
                }
                for (leaf_path, read) in leaves {
                    if crossings.len() == MAXIMUM_FIELD_CROSSINGS {
                        return crossings;
                    }
                    let Ok(leaf) = self.storage.actual_projection(
                        &actual,
                        declaration.structural_type,
                        &leaf_path,
                        self.concerns,
                    ) else {
                        continue;
                    };
                    let (name, held) = match read {
                        Read::Scalar(ty) => (
                            crossing_name(declaration.place, leaf_path, ty),
                            self.contents(leaf, ty)
                                .filter(|value| matches!(value, ScalarTerm::Value { .. })),
                        ),
                        Read::Extent => {
                            // The descriptor can supply its length without an explicit .length read.
                            // Every call must prove the inferred clause with the same observation.
                            let scalar_type = semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .expect("u64 is valid");
                            let held = self.held_at(&leaf).extent_of(&leaf, scalar_type).ok();
                            (
                                Some(ScalarTerm::ViewExtent {
                                    root: declaration.place,
                                    path: leaf_path,
                                    scalar_type,
                                }),
                                held,
                            )
                        }
                    };
                    if let (Some(name), Some(held)) = (name, held) {
                        crossings.push((name, held));
                    }
                }
            }
        }
        crossings
    }

    pub(crate) fn formal_observation(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        same: impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        if self.readable.is_empty() || matches!(scalar_type, ScalarType::Callable(_)) {
            return None;
        }
        let row = self.tables.values.get(value)?;
        if row.scalar_type != scalar_type {
            return None;
        }
        if self.projections.is_none() {
            self.projections = Some(self.tables.values.map(|_, _| None));
        }
        if let Some(projection) = *self.projections.as_ref()?.get(value)? {
            return projection.map(|index| self.terms[index].clone());
        }
        let origin = row.origin;
        let term = self.bind_observation(value, scalar_type, origin, same);
        let projection = term.as_ref().map(|term| {
            let index = self.terms.len();
            self.terms.push(term.clone());
            index
        });
        *self.projections.as_mut()?.get_mut(value)? = Some(projection);
        term
    }

    fn bind_observation(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        origin: ValueOrigin,
        mut same: impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        let observed = self.observed_place(origin);
        if let Some(recorded) = &observed
            && let Some(term) = self.bind_recorded(value, scalar_type, recorded, &mut same)
        {
            return Some(term);
        }
        // Where the value was read or stored need not be what this point
        // passes on. `vr_chk_a` stores `main.plug[main.x]` into `main.t` and
        // guards it, but the guard's `&&` hands `main` to a later block
        // through a block formal of its own: the fact names the earlier
        // read, and the edge passes the later formal. Try each place that
        // held the value, beneath each whole input this point passes.
        // `bind_recorded` admits one only where that field holds the value
        // here; a description is inference, and every arrival proves it.
        let storage = self.storage;
        let writes = storage.log.iter().filter_map(|row| {
            matches!(row.stored, Stored::Value(held) if held == value).then_some(&row.backing.place)
        });
        for (position, place) in observed.iter().chain(writes).enumerate() {
            if position > 0
                && let Some(term) = self.bind_recorded(value, scalar_type, place, &mut same)
            {
                return Some(term);
            }
            let mut rebased = None;
            for index in 0..self.readable.len() {
                let (actual, _) = &self.readable[index];
                if !actual.segments.is_empty() || actual.root == place.root {
                    continue;
                }
                let candidate = rebased.get_or_insert_with(|| place.clone());
                candidate.root = actual.root;
                if let Some(term) = self.bind_recorded(value, scalar_type, candidate, &mut same) {
                    return Some(term);
                }
            }
        }
        None
    }

    /// `value` as the callee's name for `recorded`, when `recorded` lies in
    /// an input the callee can read and holds `value` at this point.
    fn bind_recorded(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        recorded: &Lineage,
        same: &mut impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        let (formal, path, held) =
            if let Some((formal, path)) = formal_observation_path(&self.readable, recorded) {
                let declaration = &self.callee_formals[formal];
                let extent = matches!(recorded.segments.last(), Some(Segment::Extent));
                let actual_prefix = self.readable_actual(declaration).ok()?;
                let path = if path.is_empty() {
                    path
                } else {
                    let prefix_length = recorded.segments.len() - path.len() - usize::from(extent);
                    let origin = Lineage {
                        root: recorded.root,
                        segments: recorded.segments[..prefix_length].to_vec(),
                    };
                    terminal_semantics::call_projection::translate(
                        self.storage.types,
                        self.storage.projection_type(&origin, self.concerns)?,
                        declaration.structural_type,
                        &path,
                    )?
                };
                let mut actual = self
                    .storage
                    .actual_projection(
                        actual_prefix,
                        declaration.structural_type,
                        &path,
                        self.concerns,
                    )
                    .ok()?;
                if extent {
                    actual.segments.push(Segment::Extent);
                }
                let held = self.contents(actual, scalar_type)?;
                (formal, path, held)
            } else if let (Some(Segment::Extent), ScalarType::Integer(integer)) =
                (recorded.segments.last(), scalar_type)
            {
                // Reborrowed descriptors must carry the reaching extent value.
                if self.extents.is_none() {
                    let mut extents = Vec::new();
                    let formals = self.callee_formals;
                    for (formal, declaration) in formals.iter().enumerate() {
                        let Some(actual) = self.readable_actual(declaration).ok().cloned() else {
                            continue;
                        };
                        let Some(ScalarTerm::Value { id, .. }) =
                            self.held_at(&actual).extent_of(&actual, integer).ok()
                        else {
                            continue;
                        };
                        let Some(origin) = self.tables.values.get(id).map(|row| row.origin) else {
                            continue;
                        };
                        let Some(source) = self.observed_place(origin) else {
                            continue;
                        };
                        if matches!(source.segments.last(), Some(Segment::Extent)) {
                            extents.push((source, formal, id));
                        }
                    }
                    extents.sort_unstable();
                    self.extents = Some(extents);
                }
                let extents = self.extents.as_ref()?;
                let position = extents.partition_point(|(place, _, _)| place < recorded);
                let (place, formal, held) = extents.get(position)?;
                if place != recorded {
                    return None;
                }
                (*formal, Vec::new(), ScalarTerm::value(*held, scalar_type))
            } else {
                return None;
            };
        if !same(held, ScalarTerm::value(value, scalar_type)) {
            return None;
        }
        let root = self.callee_formals[formal].place;
        let version = semantic_vocabulary::ContentPlaceVersion::Entry;
        Some(match (recorded.segments.last(), scalar_type) {
            (_, ScalarType::Callable(_)) => return None,
            (Some(Segment::Extent), ScalarType::Integer(scalar_type)) => ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type,
            },
            (Some(Segment::Extent), _) => return None,
            (_, ScalarType::Boolean) => ScalarTerm::BooleanField {
                version,
                root,
                path,
            },
            (_, ScalarType::Integer(scalar_type)) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            (_, ScalarType::IeeeFloat(format)) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
        })
    }
}

fn canonical_segment(segment: &Segment) -> Option<CanonicalStructuralPathSegment> {
    match segment {
        Segment::Field(field) => Some(CanonicalStructuralPathSegment::Field(*field)),
        Segment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
        Segment::FixedIndex(index) => Some(CanonicalStructuralPathSegment::FixedIndex(*index)),
        Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
        _ => None,
    }
}

/// Only exact prefixes of this observation can name it. If several actuals
/// match, keep the first formal in declaration order, even across prefixes.
fn formal_observation_path(
    readable: &[(impl std::borrow::Borrow<Lineage>, usize)],
    recorded: &Lineage,
) -> Option<(usize, Vec<CanonicalStructuralPathSegment>)> {
    // A length is observed on the descriptor. Its formal term names that
    // descriptor, so the final extent marker is not a path projection.
    let subject = match recorded.segments.split_last() {
        Some((Segment::Extent, descriptor)) => descriptor,
        _ => &recorded.segments,
    };
    let segment = canonical_segment;
    // Any segment unavailable in a contract must lie inside the actual.
    let shortest = subject
        .iter()
        .rposition(|step| segment(step).is_none())
        .map_or(0, |position| position + 1);
    let (formal, prefix) = (shortest..=subject.len())
        .filter_map(|length| {
            let prefix = (recorded.root, &subject[..length]);
            let first = readable.partition_point(|(actual, _)| {
                let actual = actual.borrow();
                (actual.root, actual.segments.as_slice()) < prefix
            });
            let (actual, formal) = readable.get(first)?;
            let actual = actual.borrow();
            ((actual.root, actual.segments.as_slice()) == prefix).then_some((*formal, length))
        })
        .min()?;
    let path = subject[prefix..]
        .iter()
        .map(segment)
        .collect::<Option<Vec<_>>>()?;
    Some((formal, path))
}

/// The callee's name for one scalar leaf of a structural input. A path of
/// record fields names the field at entry; a path through an array element
/// names the read of that cell, with each position as a `u64` index, which
/// is the form `AtCall::structural_read` and `Storage::entry_read`
/// give the same cell at a call.
fn crossing_name(
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar_type: ScalarType,
) -> Option<ScalarTerm> {
    use semantic_vocabulary::ScalarReadProjection as Projection;
    let version = semantic_vocabulary::ContentPlaceVersion::Entry;
    if path
        .iter()
        .any(|segment| matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_)))
    {
        let index =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .ok()?;
        let read = path
            .into_iter()
            .map(|segment| match segment {
                CanonicalStructuralPathSegment::FixedIndex(position) => ScalarTerm::integer(
                    index,
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(position)),
                )
                .ok()
                .map(|position| Projection::Index(Box::new(position))),
                segment => Some(Projection::from(segment)),
            })
            .collect::<Option<Vec<_>>>()?;
        return ScalarTerm::structural_read(root, read, scalar_type).ok();
    }
    Some(match scalar_type {
        ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type,
        },
        _ => ScalarTerm::BooleanField {
            version,
            root,
            path,
        },
    })
}

impl crate::Bindings for AtCall<'_, '_> {
    type Error = crate::Unbound;

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        let actual = self.actual(subject.root(), subject.path())?;
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        let origin = match self
            .storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&actual),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?
        {
            Reached::Input(root) => {
                return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                    root,
                    Vec::new(),
                ));
            }
            Reached::InputProjection(exact) => {
                lineage(self.storage.machine, &self.tables.places, exact)
                    .map_err(crate::Unbound::Refused)?
            }
            _ if actual.segments.is_empty() => actual,
            _ => {
                return Err(crate::Unbound::Unproved(
                    "no single input supplies this projected value",
                ));
            }
        };
        let path = origin
            .segments
            .iter()
            .map(canonical_segment)
            .collect::<Option<Vec<_>>>()
            .ok_or(crate::Unbound::Unproved(
                "an identity operand has no static input path",
            ))?;
        Ok(semantic_vocabulary::StructuralCaseSubject::new(
            origin.root,
            path,
        ))
    }
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        let actual = self.actual(root, &[])?;
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        match self
            .storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&actual),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?
        {
            Reached::Input(parameter) => Ok(parameter),
            _ if actual.segments.is_empty() => Ok(actual.root),
            _ => Err(crate::Unbound::Unproved(
                "no single input supplies this whole value",
            )),
        }
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        crate::scalar_actual(&self.scalars, self.tables, id, scalar_type)
    }

    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual).observation(&actual, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let formal =
            terminal_psi::StructuralParameterDeclaration::find_by_place(self.callee_formals, root)
                .ok_or(crate::Unbound::Unsupported(
                    "indexed contract has no structural formal",
                ))?;
        let actual = self.readable_actual(formal)?.clone();
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self.bind_call_alignment(&actual, formal, location, ty);
        }
        let actual_type = self.storage.projection_type(&actual, self.concerns);
        if actual_type != Some(formal.structural_type)
            && !actual_type.is_some_and(|actual_type| {
                self.storage
                    .reads_as_lent_view(actual_type, formal.structural_type)
            })
            && !actual_type
                .zip(self.extent_owner)
                .is_some_and(|(actual_type, owner)| {
                    self.storage.module.machine(owner).is_some_and(|callee| {
                        terminal_semantics::calls::const_array_argument_matches(
                            self.storage.module,
                            self.storage.lowered,
                            callee,
                            &self.scalars,
                            actual_type,
                            formal.structural_type,
                        )
                    })
                })
        {
            return Err(crate::Unbound::Unproved(
                "indexed contract formal and actual need corresponding element projections",
            ));
        }
        let at = self
            .storage
            .block_point(self.block, self.up_to)
            .map_err(crate::Unbound::Refused)?;
        let observed = indexed_place(
            self.storage,
            self.references,
            self.tables,
            actual.clone(),
            path,
            at,
        )
        .and_then(|leaf| self.held_at(&leaf).observation(&leaf, ty));
        match observed {
            Err(error @ crate::Unbound::Unproved(_)) => {
                if let Some(read) = self.entry_input_read(&actual, path, ty)? {
                    return Ok(read);
                }
                if actual.segments.is_empty()
                    && let [semantic_vocabulary::ScalarReadProjection::Index(term)] = path
                    && let ScalarType::Integer(integer) = ty
                    && !integer.is_address()
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    && integer.bits() == Some(8)
                    && let Some(index) = index_literal(self.storage, self.tables, term)
                        .and_then(read_selectors::fixed_index)
                    && let Some(byte) = self
                        .storage
                        .literal_byte_at(actual.root, index, self.concerns)
                        .map_err(crate::Unbound::Refused)?
                {
                    return ScalarTerm::integer(
                        integer,
                        semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
                    )
                    .map_err(|err| {
                        crate::Unbound::Refused(self.storage.foreign(
                            self.concerns,
                            &format!("invalid literal byte scalar: {err:?}"),
                        ))
                    });
                }
                Err(error)
            }
            other => other,
        }
    }

    fn field_alternatives(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual)
            .observation_alternatives(&actual, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual).extent_of(&actual, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.storage.byte_source_at(
            self.references,
            self.tables,
            predicate,
            &actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        // A callee's `requires` that tests a case is owed like any other
        // clause: what was stored in the argument must show that case.
        let actual = self.actual(root, path)?;
        self.held_at(&actual)
            .case_at(&actual, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the argument a requires clause tests holds at this call",
            ))
    }
}

/// Block contracts use the same captured storage reads as call contracts. Their
/// scalar names are canonical IDs in this machine, rather than a callee lane.
pub(crate) struct AtJoin<'s, 'a> {
    inputs: AtCall<'s, 'a>,
    renaming: &'s [(ValueId, ValueId)],
}

impl<'a> AtJoin<'_, 'a> {
    /// Rebind the root and each index of the destination snapshot together.
    fn incoming_snapshot(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        path: &[Segment],
    ) -> Result<Lineage, crate::Unbound> {
        let mut leaf = self.inputs.readable_actual(formal)?.clone();
        for &step in path {
            let segment =
                if let Segment::RuntimeIndex { selector } = step {
                    let actual = self
                        .renaming
                        .iter()
                        .find(|(from, _)| *from == selector)
                        .map_or(selector, |(_, to)| *to);
                    let row = self.inputs.tables.values.get(actual).ok_or(
                        crate::Unbound::Unsupported("an incoming snapshot has no index value"),
                    )?;
                    index_segment(
                        self.inputs.storage,
                        self.inputs.tables,
                        &leaf,
                        &ScalarTerm::value(actual, row.scalar_type),
                        self.inputs
                            .storage
                            .block_point(self.inputs.block, self.inputs.up_to)
                            .map_err(crate::Unbound::Refused)?,
                    )?
                } else {
                    step
                };
            leaf.segments.push(segment);
        }
        Ok(leaf)
    }

    /// A direct arrival from machine entry may carry its original storage
    /// snapshots unchanged. Check the operations and cleanup on this actual
    /// edge before using an entry requirement as a current storage fact.
    pub(crate) fn preserves_entry_storage(&self, edge: EdgeId) -> Checked<bool> {
        let storage = self.inputs.storage;
        let block = self.inputs.block;
        if block != storage.lowered.entry
            || !storage.graph.predecessors(block)?.is_empty()
            || storage
                .cleanup_writes
                .iter()
                .any(|write| write.edge == edge)
        {
            return Ok(false);
        }
        let entry = storage.lowered.block(&block).ok_or_else(|| {
            storage.foreign(self.inputs.concerns, "the arrival has no entry block")
        })?;
        for operation in &entry.operations {
            if !storage.operation_changes(operation)?.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn observations(&mut self) -> CallObservations<'_, 'a> {
        self.inputs.observations()
    }
}

impl crate::Bindings for AtJoin<'_, '_> {
    type Error = crate::Unbound;

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.inputs.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let value = self
            .renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to);
        let actual = self
            .inputs
            .tables
            .values
            .checked(value, self.inputs.storage.machine, self.inputs.concerns)
            .map_err(crate::Unbound::Refused)?;
        if actual.scalar_type != scalar_type {
            return Err(crate::Unbound::Unsupported(
                "join argument has another scalar carrier",
            ));
        }
        if let ValueOrigin::StorageContent { place, after: None } = actual.origin {
            let observed = lineage(
                self.inputs.storage.machine,
                &self.inputs.tables.places,
                place,
            )
            .map_err(crate::Unbound::Refused)?;
            if let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                self.inputs.callee_formals,
                observed.root,
            ) {
                // Each incoming edge proves the destination predicate about
                // its own actual. It may not use the destination's snapshot
                // as if that binding already existed on the edge.
                if let Some((Segment::Extent, parent)) = observed.segments.split_last()
                    && let ScalarType::Integer(integer) = scalar_type
                {
                    let leaf = self.incoming_snapshot(formal, parent)?;
                    return self.inputs.held_at(&leaf).extent_of(&leaf, integer);
                }
                let leaf = self.incoming_snapshot(formal, &observed.segments)?;
                return self.inputs.held_at(&leaf).observation(&leaf, scalar_type);
            }
        }
        Ok(ScalarTerm::value(value, scalar_type))
    }

    fn value_alternatives(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Self::Error> {
        match self.value(value, scalar_type) {
            Ok(value) => return Ok(vec![value]),
            Err(crate::Unbound::Unproved(_)) => {}
            Err(error) => return Err(error),
        }
        let value = self
            .renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to);
        let actual = self
            .inputs
            .tables
            .values
            .checked(value, self.inputs.storage.machine, self.inputs.concerns)
            .map_err(crate::Unbound::Refused)?;
        let ValueOrigin::StorageContent { place, after: None } = actual.origin else {
            return Err(crate::Unbound::Unproved(
                "the join has no saved input observation",
            ));
        };
        let observed = lineage(
            self.inputs.storage.machine,
            &self.inputs.tables.places,
            place,
        )
        .map_err(crate::Unbound::Refused)?;
        let formal = terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            observed.root,
        )
        .ok_or(crate::Unbound::Unproved(
            "the join snapshot names no destination formal",
        ))?;
        let leaf = self.incoming_snapshot(formal, &observed.segments)?;
        self.inputs
            .held_at(&leaf)
            .observation_alternatives(&leaf, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            return crate::Bindings::field(&mut self.inputs, version, root, path, scalar_type);
        }
        // A subject outside the destination header keeps its existing
        // storage version. It is not a callee input to reread at this edge.
        Ok(match scalar_type {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path: path.to_vec(),
                scalar_type,
            },
            ScalarType::Boolean => ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
            },
            ScalarType::IeeeFloat(_) => {
                return Err(crate::Unbound::Unsupported(
                    "join field has no scalar observation",
                ));
            }
            ScalarType::Callable(_) => {
                return Err(crate::Unbound::Unsupported(
                    "an opaque callable value is not a mathematical clause term",
                ));
            }
        })
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            root,
        )
        .is_some()
        {
            self.inputs.structural_read(root, path, ty)
        } else {
            if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
                path.split_last()
            {
                let actual = Lineage {
                    root,
                    segments: Vec::new(),
                };
                return self.inputs.storage.bind_alignment(
                    self.inputs.tables,
                    &actual,
                    location,
                    ty,
                );
            }
            match terminal_semantics::substitution::clauses::bind_fixed_read(self, root, path, ty) {
                // A cell of this machine's shared input that no fixed
                // position names keeps its entry contents at every arrival,
                // so the join states it over that input as entry clauses do.
                Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_))
                    if let Some(read) = self.inputs.storage.entry_read(
                        self.inputs.tables,
                        &Lineage {
                            root,
                            segments: Vec::new(),
                        },
                        path,
                        ty,
                        EntryContents::MaybeWritten,
                    ) =>
                {
                    Ok(read)
                }
                other => other,
            }
        }
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            self.inputs
                .field_alternatives(version, root, path, scalar_type)
        } else {
            self.field(version, root, path, scalar_type)
                .map(|value| vec![value])
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::extent(&mut self.inputs, root, path, scalar_type)
        } else {
            Ok(ScalarTerm::ViewExtent {
                root,
                path: path.to_vec(),
                scalar_type,
            })
        }
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::byte_predicate(&mut self.inputs, predicate, root, path)
        } else {
            Ok(ScalarTerm::byte_sequence_predicate(
                predicate,
                root,
                path.to_vec(),
            ))
        }
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        let actual = self.inputs.actual(root, path)?;
        crate::Bindings::case(
            &mut self.inputs.held_at(&actual),
            terminal_check_tables::program::self_place().ok_or(crate::Unbound::Unsupported(
                "data clause has no self coordinate",
            ))?,
            &[],
            case,
        )
    }

    fn case_predicate(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            self.case(root, path, case)
                .map(crate::CaseAnswer::proposition)
        } else {
            Ok(Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::new(root, path.to_vec()),
                case,
            })
        }
    }
}

impl<'a> InputPlaces<'a> for AtCall<'_, 'a> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a> {
        self.references
    }

    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        self.actual(root, path)
    }
}

impl Held<'_, '_> {
    /// A selected case answers directly, and a sum that keeps the case it
    /// held at a storage boundary answers with that boundary's name of the
    /// case. Otherwise, each other declared case must be excluded on every
    /// arrival to the same storage.
    fn case_at(&mut self, sum: &Lineage, case: StructuralCaseId) -> Checked<Option<CaseAnswer>> {
        let storage = self.storage;
        let concerns = self.concerns;
        let mut read = |excluded, use_case_edges| {
            let mut budget = storage.budget();
            budget.used = self.point;
            budget.use_case_edges = use_case_edges;
            storage.reaching(
                self.references,
                self.tables,
                Asked::Case(sum, excluded),
                (self.block, self.up_to),
                &mut budget,
                concerns,
            )
        };
        let named = |place, after: Option<OperationId>| {
            let names = match after {
                None => Some(storage.boundaries.entry_cases.as_slice()),
                Some(call) => storage
                    .boundaries
                    .call_cases
                    .get(index(call.get()))
                    .map(Vec::as_slice),
            };
            names
                .and_then(|names| case_name(names, place, case))
                .map(CaseAnswer::Named)
        };
        match read(None, true)? {
            Reached::Case(selected) => return Ok(Some(CaseAnswer::Holds(selected == case))),
            Reached::NamedCase { place, after } => return Ok(named(place, after)),
            _ => {}
        }

        let Shape::Typed(sum_type) = storage.shape(sum, concerns)? else {
            return Ok(None);
        };
        let StructuralTypeShape::Sum { cases } = &storage.declaration(sum_type, concerns)?.shape
        else {
            return Ok(None);
        };
        if !cases.iter().any(|declared| declared.id == case) {
            return Ok(None);
        }
        if read(Some(case), true)? == Reached::ExcludedCase {
            return Ok(Some(CaseAnswer::Holds(false)));
        }
        for other in cases.iter().filter(|declared| declared.id != case) {
            if read(Some(other.id), true)? != Reached::ExcludedCase {
                // A case decision refines a boundary observation. When paths
                // disagree on that refinement, their unchanged boundary can
                // still identify the Boolean. Writes stay on the reaching walk.
                return Ok(match read(None, false)? {
                    Reached::NamedCase { place, after } => named(place, after),
                    _ => None,
                });
            }
        }
        Ok(Some(CaseAnswer::Holds(true)))
    }

    /// Scalar fields and descriptor lengths both use the contents reaching
    /// this observation point. A descriptor producer can supply its exact
    /// endpoint term without a new runtime measurement.
    fn observation(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let storage = self.storage;
        if !matches!(
            storage
                .shape(leaf, self.concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(declared) if declared == scalar_type
        ) {
            return Err(crate::Unbound::Unsupported(
                "a clause names storage with another scalar type",
            ));
        }
        let mut budget = storage.snapshot_budget();
        budget.used = self.point;
        let reached = storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(leaf),
                (self.block, self.up_to),
                &mut budget,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?;
        if let Reached::Extent(producer) = reached {
            let block = storage.block(self.block).map_err(crate::Unbound::Refused)?;
            let point = self
                .up_to
                .min(block.operations.len())
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                    ProgramPoint::AfterOperation(block.operations[previous].id)
                });
            return storage
                .extent_contents(
                    self.references,
                    self.tables,
                    producer,
                    point,
                    scalar_type,
                    &budget,
                )
                .map_err(crate::Unbound::Refused)?
                .ok_or(crate::Unbound::Unproved(
                    "the descriptor's extent has no current endpoint correspondence",
                ));
        }
        let Some((held, held_type)) = storage
            .reached_scalar_term(self.tables, reached, self.concerns)
            .map_err(crate::Unbound::Refused)?
        else {
            return Err(crate::Unbound::Unproved(
                "the clause's observation has no reaching value identity",
            ));
        };
        if held_type != scalar_type {
            return Err(crate::Unbound::Unsupported(
                "a clause's observation holds a value of another type than its term",
            ));
        }
        Ok(held)
    }

    /// A returned worker slice keeps its supplied bounds across private calls.
    /// Each incoming owner must lead to the same length; an open input or a
    /// recursive arrival needs its own contract.
    fn returned_byte_view_extent(&mut self, place: &Lineage) -> Option<u64> {
        use terminal_semantics::descriptor_results::DescriptorSourceOrigin;
        let storage = self.storage;
        let formed = storage.formed?;
        let calls = formed.private_call_sites?;
        let at = storage.descriptor_position((self.block, self.up_to))?;
        let origins = self.references.symbolic_source_origins(
            storage.machine,
            at,
            &place.descriptor_location()?,
        )?;
        if origins.is_empty()
            || !origins
                .iter()
                .any(|origin| matches!(origin, DescriptorSourceOrigin::OwnerBacking(_)))
        {
            return None;
        }
        let mut caller_references = calls.caller_borrowed_storage(formed, storage.machine)?;
        let mut work = vec![(storage.machine, Some(origins))];
        let mut expanding = arena::IdSet::new();
        let mut visited = std::collections::BTreeSet::new();
        let mut length = None;
        while let Some((machine, origins)) = work.pop() {
            let Some(origins) = origins else {
                expanding.remove(machine);
                continue;
            };
            if !expanding.insert(machine) {
                return None;
            }
            work.push((machine, None));
            let body = storage.module.machine(machine)?;
            for origin in origins {
                if !visited.insert((machine, origin.clone())) {
                    continue;
                }
                if let Some(found) = caller_references.fixed_byte_view_extent(machine, &origin) {
                    if length.replace(found).is_some_and(|prior| prior != found) {
                        return None;
                    }
                    continue;
                }
                terminal_semantics::incoming_view_occurrence(
                    storage.module,
                    body,
                    std::slice::from_ref(&origin),
                )
                .ok()?;
                calls.for_each_private_arrival(
                    storage.module,
                    machine,
                    |caller, position, owner| {
                        let actuals = caller_references
                            .substitute_call_source_at(caller, position, owner, &origin)?;
                        if actuals.is_empty() {
                            return None;
                        }
                        work.push((caller, Some(actuals)));
                        Some(())
                    },
                )?;
            }
        }
        length
    }

    fn extent_of(
        &mut self,
        place: &Lineage,
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        // A fixed array lends its declared extent. This is a type fact,
        // independent of its contents; loan and initialization checks still
        // decide whether the actual may supply the view.
        if let Shape::Typed(array) = self
            .storage
            .shape(place, self.concerns)
            .map_err(crate::Unbound::Refused)?
            && let StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } = self
                .storage
                .declaration(array, self.concerns)
                .map_err(crate::Unbound::Refused)?
                .shape
        {
            if scalar_type
                != semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is valid")
            {
                return Err(crate::Unbound::Unsupported(
                    "an array view extent that is not a u64",
                ));
            }
            return ScalarTerm::integer(
                scalar_type,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
            )
            .map_err(|error| {
                crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    &format!("invalid fixed-array extent: {error:?}"),
                ))
            });
        }
        let mut leaf = place.clone();
        leaf.segments.push(Segment::Extent);
        let observed = self.observation(&leaf, ScalarType::Integer(scalar_type));
        if !matches!(
            &observed,
            Ok(ScalarTerm::Value { .. }) | Err(crate::Unbound::Unproved(_))
        ) || ScalarType::Integer(scalar_type) != byte_views::count_type()
        {
            return observed;
        }
        let Some(length) = self.returned_byte_view_extent(place) else {
            return observed;
        };
        ScalarTerm::integer(
            scalar_type,
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
        )
        .map_err(|error| {
            crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                &format!("invalid returned byte view extent: {error:?}"),
            ))
        })
    }
}

/// A data clause may name an input of the machine that checks it. A record
/// read under that machine's rigid `const` or value binder (`Index<Limit>`
/// in `machine first<Limit: u32>`) states `value < Limit` over the input
/// standing for `Limit` (generics.md, "Value binders and const
/// requirements"). Stage 05 keys such a record by its checking machine, and
/// an input keeps its value for the whole invocation, so the clause means
/// the same at every point. Any other value refuses.
pub(crate) fn clause_input(
    tables: &MachineTables,
    value: ValueId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, crate::Unbound> {
    match tables.values.get(value) {
        Some(row)
            if matches!(row.origin, ValueOrigin::MachineParameter { .. })
                && row.rigid.is_none()
                && row.scalar_type == scalar_type =>
        {
            Ok(ScalarTerm::value(value, scalar_type))
        }
        _ => Err(crate::Unbound::Unsupported(
            "a data clause names a value that is no field of its own value",
        )),
    }
}

impl crate::Bindings for Held<'_, '_> {
    type Error = crate::Unbound;
    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        clause_input(self.tables, value, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.observation(&self.beneath(root, path)?, scalar_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.observation_alternatives(&self.beneath(root, path)?, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.extent_of(&self.beneath(root, path)?, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        // Membership selects a debt, never its proof. Only the existing byte
        // source judgment may supply a fact about these actual contents.
        let actual = self.beneath(root, path)?;
        self.storage.byte_source_at(
            self.references,
            self.tables,
            predicate,
            &actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let sum = self.beneath(root, path)?;
        self.case_at(&sum, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the storage a contract clause tests holds here",
            ))
    }
}

/// Records the places a data type's `requires` clause reads beneath the
/// value it is about, and changes nothing: a field stays the term it was.
/// A case test is recorded as its sum's place and left unstated, so that the
/// substitution follows every part of the connective around it.
struct Named<'s> {
    place: &'s Lineage,
    found: Vec<Lineage>,
}

impl Named<'_> {
    fn beneath(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(), crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Unsupported(
                "a data clause names storage other than its own value",
            ));
        }
        self.found.push(extended(self.place.clone(), path)?);
        Ok(())
    }
}

impl crate::Bindings for Named<'_> {
    type Error = crate::Unbound;
    /// An input the clause names is no storage beneath the value; the
    /// reading that binds the clause decides whether it may name it
    /// (`clause_input`).
    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Ok(ScalarTerm::value(value, scalar_type))
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.beneath(root, path)?;
        match scalar_type {
            ScalarType::Integer(scalar_type) => Ok(ScalarTerm::IntegerField {
                version,
                root,
                path: path.to_vec(),
                scalar_type,
            }),
            ScalarType::Boolean => Ok(ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
            }),
            ScalarType::IeeeFloat(_) => Err(crate::Unbound::Unsupported(
                "a clause term outside the scalar subset",
            )),
            ScalarType::Callable(_) => Err(crate::Unbound::Unsupported(
                "an opaque callable value is not a mathematical clause term",
            )),
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.beneath(root, path)?;
        Ok(ScalarTerm::ViewExtent {
            root,
            path: path.to_vec(),
            scalar_type,
        })
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        self.beneath(root, path)?;
        Ok(ScalarTerm::byte_sequence_predicate(
            predicate,
            root,
            path.to_vec(),
        ))
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        self.beneath(root, path)?;
        Err(crate::Unbound::Unproved(
            "a case test is recorded, not decided",
        ))
    }
}

/// The names of a data type's `requires` clause as one read observes them:
/// the leaf it read is its fresh result, and every other field is nothing
/// the read can speak for ("other fields and unselected cases provide no
/// premise"). A case test is what the walk establishes at the read, of the
/// place the read observes the value through (`selected`).
struct Observed<'s, 'a> {
    held: Held<'s, 'a>,
    /// The place of the clause's type on the observed path, when the type
    /// lies at or beneath the observed storage's root.
    selected: Option<&'s Lineage>,
    leaf: &'s Lineage,
    result: ScalarTerm,
    scalar_type: ScalarType,
}

impl crate::Bindings for Observed<'_, '_> {
    type Error = crate::Unbound;
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.held.value(id, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        if self.held.beneath(root, path)? != *self.leaf {
            return Err(crate::Unbound::Unproved(
                "a field other than the one read provides no premise",
            ));
        }
        if scalar_type != self.scalar_type {
            return Err(crate::Unbound::Unsupported(
                "a read has another type than its clause term",
            ));
        }
        Ok(self.result.clone())
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let place = self.selected.ok_or(crate::Unbound::Unproved(
            "the clause tests a case of a value above the storage the read observes",
        ))?;
        self.held.at_place(place).case(root, path, case)
    }
}

#[cfg(test)]
mod observation_tests {
    use super::*;
    use semantic_vocabulary::StructuralFieldId;

    #[test]
    fn call_observation_keeps_the_first_readable_formal_across_exact_prefixes() {
        let root = PlaceId::new(1).unwrap();
        let field = StructuralFieldId::new(2).unwrap();
        let sibling = StructuralFieldId::new(3).unwrap();
        let at = |root, segments| Lineage { root, segments };
        let whole = at(root, vec![]);
        let narrowed = at(root, vec![Segment::Field(field)]);
        let disjoint = at(root, vec![Segment::Field(sibling)]);
        let foreign = at(PlaceId::new(2).unwrap(), vec![]);
        let recorded = at(root, vec![Segment::Field(field), Segment::FixedIndex(4)]);

        let mut readable = [
            (&disjoint, 0),
            (&foreign, 1),
            (&whole, 4),
            (&narrowed, 3),
            (&narrowed, 2),
        ];
        readable.sort_unstable();
        assert_eq!(
            formal_observation_path(&readable, &recorded),
            Some((2, vec![CanonicalStructuralPathSegment::FixedIndex(4)]))
        );
        let readable = [(&whole, 1), (&narrowed, 2)];
        assert_eq!(
            formal_observation_path(&readable, &recorded),
            Some((
                1,
                vec![
                    CanonicalStructuralPathSegment::Field(field),
                    CanonicalStructuralPathSegment::FixedIndex(4)
                ]
            ))
        );
        assert_eq!(
            formal_observation_path(&[(&disjoint, 0), (&foreign, 1)], &recorded),
            None
        );
    }

    fn storage_fixture(source: &str) -> crate::lowering::Elaboration {
        let typed = crate::tests::rankings::typed_with_ranking_catalog(source);
        let typed = crate::prepare_fixture(typed);
        let root = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[root],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("lower the storage fixture")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("prepare the storage fixture");
        };
        prepared
            .closure
            .unwrap_or_else(|refusal| panic!("{}", refusal.detail))
    }

    #[test]
    fn borrowed_block_places_must_belong_to_their_parameter_position() {
        let original = storage_fixture(
            "data Point { x: u32; }
             machine entry(point: @Point, again: bool) -> u32 {
                 transition again { true -> entry(point, false), false -> point.x }
             }",
        );
        assert!(matches!(
            crate::judge(Ok(original.clone())).unwrap(),
            crate::RouteVerdict::Accepted(_)
        ));
        for change_block in [false, true] {
            let mut input = original.clone();
            let machine = &mut input.module.machines[0];
            let place = machine
                .structural_places
                .iter_mut()
                .find(|row| matches!(row.kind, StructuralPlaceKind::BlockParameter { .. }))
                .expect("loop entry has a borrowed structural block argument");
            let StructuralPlaceKind::BlockParameter { block, position } = &mut place.kind else {
                unreachable!()
            };
            if change_block {
                *block = BlockId::new(u64::from(u32::MAX)).unwrap();
            } else {
                *position = u32::MAX;
            }
            // The corrupted header is a defect of the lowered module, so the
            // checker refuses it either as unsupported storage flow or as a
            // foreign identity; it never accepts it.
            assert!(
                !matches!(
                    crate::judge(Ok(input)),
                    Ok(crate::RouteVerdict::Accepted(_))
                ),
                "a borrowed place outside its block header must refuse"
            );
        }
    }

    #[test]
    fn whole_array_initialization_preserves_partial_vacancies_and_aliasing() {
        check_partial_array_storage(
            "machine entry(cells: @mutable [u64; 4], spare: @mutable [u64; 4], index: u64) -> u64 requires index < 4 {
                cells[1] = 5;
                cells[index] = 7;
                cells[2]
            }",
        );
        check_partial_array_storage(
            "data Kind [copy] { case Empty; case Entry(value: u64); }
             data Cell [copy] { kind: Kind; value: u64; }
             machine entry(cells: @mutable [Cell; 4], spare: @mutable [Cell; 4], index: u64) -> u64 requires index < 4 {
                 cells[2].kind = Kind::Entry { value: 3 };
                 cells[1].value = 5;
                 cells[index].value = 7;
                 cells[2].value
             }",
        );
    }

    fn check_partial_array_storage(source: &str) {
        let input = storage_fixture(source);
        let module = &input.module;
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                !machine.structural_parameters.is_empty()
                    && machine.operations().any(|operation| {
                        operation
                            .kind
                            .structural_projections()
                            .iter()
                            .any(|projection| {
                                projection
                                    .path
                                    .iter()
                                    .any(|step| step.runtime_index().is_some())
                            })
                    })
            })
            .expect("the array writer");
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptors = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptors,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let mut storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();

        let array = Lineage {
            root: machine.structural_parameters[0].place,
            segments: Vec::new(),
        };
        // Whole storage proves the contents of the scalar or record array at
        // once. The field-level checks below still see a later vacancy.
        let mut checked_arrays = Vec::new();
        let encountered_leaf = storage
            .any_leaf(
                &array,
                Construct::Machine,
                &mut (),
                |_, place| {
                    checked_arrays.push(place.clone());
                    true
                },
                |_, _| Ok(true),
            )
            .unwrap();
        assert_eq!(checked_arrays.as_slice(), std::slice::from_ref(&array));
        assert!(!encountered_leaf);

        // A matching leaf ends semantic queries even when the element has
        // several fields and later array cells still have to be walked.
        let mut visits = 0;
        let found = storage
            .any_leaf(
                &array,
                Construct::Machine,
                &mut (),
                |_, _| false,
                |_, place| {
                    assert_eq!(visits, 0);
                    visits += 1;
                    Ok(matches!(
                        place.segments.first(),
                        Some(Segment::FixedIndex(0))
                    ))
                },
            )
            .unwrap();
        assert!(found);
        assert_eq!(visits, 1);
        let stores: Vec<_> = storage
            .log
            .iter()
            .enumerate()
            .filter_map(|(index, row)| {
                (row.destination.root == array.root
                    && !row.destination.segments.is_empty()
                    && matches!(row.stored, Stored::Value(_)))
                .then_some(index)
            })
            .collect();
        let [first, second] = stores.as_slice() else {
            panic!("expected both indexed stores")
        };
        let point = ProgramPoint::AfterOperation(storage.log[*second].operation);
        fn available<'a>(
            storage: &Storage<'a>,
            references: &mut DescriptorAnalysis<'a>,
            tables: &MachineTables,
            array: &Lineage,
            point: ProgramPoint,
        ) -> Checked<()> {
            let at = storage.graph.locate(point).unwrap();
            storage
                .judged(
                    references,
                    tables,
                    std::slice::from_ref(array),
                    &[],
                    at,
                    Touching::Whole,
                    point,
                    Construct::Machine,
                )
                .unwrap()
                .map(drop)
        }
        assert!(available(&storage, &mut references, tables, &array, point).is_ok());

        // Transfer an initialized cell from another lender. Its descendants
        // remain available, including unmodified neighbors in the destination.
        let mut source_cell = storage.log[*first].destination.clone();
        source_cell.root = machine.structural_parameters[1].place;
        let scalar_store = std::mem::replace(
            &mut storage.forming().log[*second].stored,
            Stored::Moved(source_cell),
        );
        fn whole<'a>(
            storage: &Storage<'a>,
            references: &mut DescriptorAnalysis<'a>,
            tables: &MachineTables,
            array: &Lineage,
            point: ProgramPoint,
        ) -> bool {
            let mut budget = storage.initialization_budget();
            budget.initialization = Initialization::WholeArray;
            budget.used = Some(point);
            storage
                .reaching(
                    references,
                    tables,
                    Asked::Contents(array),
                    storage.graph.locate(point).unwrap(),
                    &mut budget,
                    Construct::Machine,
                )
                .unwrap()
                != Reached::Unestablished
        }
        assert!(whole(&storage, &mut references, tables, &array, point));

        // One cell is moved out. A write through another evaluated index
        // cannot re-establish all cells of the array unless it names that cell.
        let mut moved = storage.log[*first].destination.clone();
        moved.segments[0] = Segment::FixedIndex(1);
        storage.forming().log[*first].backing = Backing::direct(moved.clone());
        storage.forming().log[*first].destination = moved.clone();
        storage.forming().log[*first].stored = Stored::Vacated;
        // The independent whole-array origin is insufficient after a vacancy,
        // even when a later transfer has an available source.
        assert!(!whole(&storage, &mut references, tables, &array, point));
        storage.forming().log[*second].stored = Stored::Moved(moved.clone());
        assert!(
            !storage
                .partial_write_preserves_initialization(
                    &mut references,
                    tables,
                    &storage.log[*second],
                    Construct::Machine,
                )
                .unwrap()
        );
        storage.forming().log[*second].stored = scalar_store;
        let refused = available(&storage, &mut references, tables, &array, point).unwrap_err();
        assert_eq!(refused.reason, RefusalReason::Unestablished);

        // Exact restoration can succeed via the ordinary per-element walk.
        storage.forming().log[*second].backing = Backing::direct(moved.clone());
        storage.forming().log[*second].destination = moved;
        assert!(available(&storage, &mut references, tables, &array, point).is_ok());

        // A write through a captured reference can reach either lender. The
        // two single-root inquiries and the unresolved family must see the
        // same ordered writes as the independently derived operation log.
        let spare = Lineage {
            root: machine.structural_parameters[1].place,
            segments: Vec::new(),
        };
        let origins = [array.root, spare.root]
            .map(
                |source| terminal_semantics::descriptor_results::DescriptorCallOrigin::Argument {
                    source,
                    projection: terminal_semantics::borrowed_storage::Projection::new(&[]),
                },
            )
            .to_vec();
        let captured = storage
            .captured_backing(&array, &[], origins, None, Construct::Machine)
            .unwrap();
        storage.forming().log[*second].backing = captured.clone();
        storage.index_reaching_writes();
        let row = &storage.log[*second];
        for watched in [Backing::direct(array), Backing::direct(spare), captured] {
            for at in [row.position - 1, row.position] {
                let expected: Vec<_> = storage
                    .log
                    .iter()
                    .enumerate()
                    .filter_map(|(id, write)| {
                        (write.block == row.block
                            && write.position <= at
                            && overlap(&watched, &write.backing))
                        .then_some(id)
                    })
                    .collect();
                let mut actual: Vec<_> = storage
                    .reaching_writes_rev(row.block, at, &watched)
                    .filter_map(|(id, write)| overlap(&watched, &write.backing).then_some(id))
                    .collect();
                actual.reverse();
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn indexed_store_correspondence_expires_with_its_selector_entry() {
        let source = r#"
data Placement requires count <= 16 { count: u64; }
data Plan { placements: [Placement; 2]; }
machine entry(plan: @mutable Plan, index: u64) -> u64 requires index < 2 {
    let selected: u64 = index + 0;
    plan.placements[selected].count = 1;
    plan.placements[selected].count
}
"#;
        let input = storage_fixture(source);
        let module = &input.module;
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                machine.operations().any(|operation| {
                    operation
                        .kind
                        .structural_projections()
                        .iter()
                        .any(|projection| {
                            projection
                                .path
                                .iter()
                                .any(|step| step.runtime_index().is_some())
                        })
                })
            })
            .expect("an actual indexed machine");
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let (operation, leaf) = machine
            .operations()
            .find_map(|operation| {
                let leaf = storage.read_leaf(operation).unwrap()?;
                leaf.segments
                    .iter()
                    .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
                    .then_some((operation, leaf))
            })
            .expect("the source reads the selected count");
        let selector = leaf
            .segments
            .iter()
            .find_map(|step| {
                if let Segment::RuntimeIndex { selector } = step {
                    Some(*selector)
                } else {
                    None
                }
            })
            .unwrap();
        let ValueOrigin::Operation(definition) = tables.values.get(selector).unwrap().origin else {
            panic!("the selected index must retain its evaluated operation");
        };
        let owner = graph
            .locate(ProgramPoint::AfterOperation(definition))
            .unwrap()
            .0;
        let (block, after) = graph
            .locate(ProgramPoint::AfterOperation(operation.id))
            .unwrap();
        let row = storage
            .log
            .iter()
            .find(|row| row.destination == leaf && matches!(row.stored, Stored::Value(_)))
            .unwrap();
        let Stored::Value(written) = row.stored else {
            unreachable!()
        };
        let backing = storage
            .backing(
                &mut references,
                &leaf,
                block,
                after - 1,
                Construct::Operation(operation.id),
            )
            .unwrap();
        assert!(
            !row.backing.definitely_contains(&backing),
            "physical containment must still require a captured selector"
        );
        let mut trace = storage.snapshot_budget();
        trace.used = Some(ProgramPoint::AfterOperation(operation.id));
        let current = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut trace,
                Construct::Operation(operation.id),
            )
            .unwrap();
        assert_eq!(current, Reached::Value(written));
        assert!(trace.selector_entries.contains(&owner));

        // Retire the entry after discovery as a different equation branch can
        // do. Reusing the completed query must not preserve the earlier seed.
        trace.crossed_entries[index(owner.get())] = true;
        let stale = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut trace,
                Construct::Operation(operation.id),
            )
            .unwrap();
        assert_ne!(
            stale,
            Reached::Value(written),
            "re-entry cannot reuse the old selector evaluation"
        );

        let mut before_definition = storage.snapshot_budget();
        before_definition.used = Some(ProgramPoint::BlockEntry(owner));
        assert!(
            storage
                .stored_scalar_suffix(
                    tables,
                    row,
                    &backing,
                    &mut before_definition,
                    Construct::Operation(operation.id)
                )
                .unwrap()
                .is_none(),
            "a selector cannot justify a use before its definition"
        );

        let mut missing = tables.clone();
        missing.values.get_mut(selector).unwrap().origin = ValueOrigin::MachineResult;
        let mut unknown = storage.snapshot_budget();
        unknown.used = Some(ProgramPoint::AfterOperation(operation.id));
        assert!(
            storage
                .stored_scalar_suffix(
                    &missing,
                    row,
                    &backing,
                    &mut unknown,
                    Construct::Operation(operation.id)
                )
                .unwrap()
                .is_none(),
            "an executable selector must retain its real definition"
        );
    }

    #[test]
    fn a_recaptured_index_cannot_identify_a_previous_iterations_cell() {
        let input = storage_fixture(include_str!(
            "../../tests/fixtures/ownership/run/recaptured_index/main.omg"
        ));
        let module = &input.module;
        let mut compared = false;
        for machine in &module.machines {
            let tables = input.tables.machines.get(machine.id).unwrap();
            let graph = Graph::new(machine.id, machine, tables).unwrap();
            let types = tables.values.map(|_, row| row.scalar_type);
            let descriptor_graph = reference_graph(module, machine.id).unwrap();
            let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &descriptor_graph,
            );
            let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            );
            let storage = Storage::new(
                machine.id,
                machine,
                module,
                &[],
                &graph,
                tables,
                &types,
                &type_index,
                &mut references,
            )
            .unwrap();
            for block in &machine.blocks {
                let mut reads = Vec::new();
                for (before, operation) in block.operations.iter().enumerate() {
                    let Some(leaf) = storage.read_leaf(operation).unwrap() else {
                        continue;
                    };
                    let address = storage
                        .backing(
                            &mut references,
                            &leaf,
                            block.id,
                            before,
                            Construct::Operation(operation.id),
                        )
                        .unwrap();
                    if address.possible_regions().any(|r| {
                        r.segments
                            .iter()
                            .any(|s| matches!(s, Segment::RuntimeIndex { .. }))
                    }) {
                        reads.push(address);
                    }
                }
                if let [saved, fresh] = reads.as_slice() {
                    for old in saved.captured_regions().filter(|p| p.place == fresh.place) {
                        compared = true;
                        assert!(
                            !old.same_single_region(fresh),
                            "a new iteration selected another cell"
                        );
                        assert!(
                            overlap(&old, fresh),
                            "both captures can still reach the array"
                        );
                        let crossed = vec![false; graph.block_count()];
                        assert_eq!(old.relative_suffix(fresh, &crossed), None);
                        assert_eq!(fresh.relative_suffix(fresh, &crossed), Some(&[][..]));
                    }
                }
            }
        }
        assert!(
            compared,
            "the saved and fresh reads must reach the recurring capture"
        );
    }

    #[test]
    fn a_runtime_index_can_name_an_actual_but_cannot_enter_a_formal_path() {
        let root = PlaceId::new(1).unwrap();
        let selector = ValueId::new(1).unwrap();
        let whole = Lineage {
            root,
            segments: Vec::new(),
        };
        let actual = Lineage {
            root,
            segments: vec![Segment::RuntimeIndex { selector }],
        };
        let mut recorded = actual.clone();
        recorded.segments.push(Segment::FixedIndex(4));

        assert_eq!(formal_observation_path(&[(&whole, 0)], &recorded), None);
        assert_eq!(
            formal_observation_path(&[(&whole, 0), (&actual, 1)], &recorded),
            Some((1, vec![CanonicalStructuralPathSegment::FixedIndex(4)]))
        );
    }

    #[test]
    fn a_copy_trace_scans_its_blocks_and_preserves_every_arrival() {
        let mut source = String::from("data Point { x: u32; y: u32; }\n");
        let count = 12;
        for step in 0..count {
            let next = step + 1;
            source.push_str(&format!(
                "machine hop{step}(p: Point, choose: bool) -> u32 {{\n\
                 transition choose {{ true -> left{step}(p, choose), false -> right{step}(p, choose) }}\n\
                 }}\n\
                 machine left{step}(p: Point, choose: bool) -> u32 {{ hop{next}(p, choose) }}\n\
                 machine right{step}(p: Point, choose: bool) -> u32 {{ hop{next}(p, choose) }}\n"
            ));
        }
        source.push_str(&format!("machine hop{count}(p: Point, choose: bool) -> u32 {{ transition choose {{ true -> p.x, false -> hop0(p, choose) }} }}\n"));
        let typed =
            crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(&source));
        let entry = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "hop0")
            .unwrap()
            .symbol;
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                calling: None,
                providers: None,
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("reconvergence must prepare");
        };
        let input = prepared
            .closure
            .unwrap_or_else(|error| panic!("{}", error.detail));
        let module = &input.module;
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::ScalarStructuralField { .. }
                            | OperationKind::PrimitiveScalarRead { .. }
                    )
                })
            })
            .unwrap();
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let mut storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let operation = machine
            .operations()
            .find(|operation| storage.read_leaf(operation).unwrap().is_some())
            .expect("final field read");
        let leaf = storage.read_leaf(operation).unwrap().unwrap();
        let (block, after) = graph
            .locate(ProgramPoint::AfterOperation(operation.id))
            .unwrap();
        let mut trace = storage.budget();
        let reached = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut trace,
                Construct::Operation(operation.id),
            )
            .unwrap();
        assert_eq!(reached, Reached::Established(1));
        let row_budget = storage.log.len() * graph.block_count();
        assert!(
            trace.scanned_rows <= row_budget,
            "exact contents revisited reconverging copy equations: {} rows, budget {row_budget}",
            trace.scanned_rows,
        );

        // Initialization must check every incoming value, but reconverging
        // copies must not multiply the work with every alternative path.
        let mut initialization = storage.initialization_budget();
        let initialized = storage
            .reaching(
                &mut references,
                tables,
                Asked::Contents(&leaf),
                (block, after - 1),
                &mut initialization,
                Construct::Operation(operation.id),
            )
            .unwrap();
        assert!(!matches!(
            initialized,
            Reached::Unestablished | Reached::Cycle
        ));
        eprintln!(
            "COPY_TRACE full_rows={} initialization_rows={} polynomial_row_budget={row_budget}",
            trace.scanned_rows, initialization.scanned_rows,
        );
        assert!(
            initialization.scanned_rows <= row_budget,
            "initialization revisited reconverging copy equations: {} rows, budget {row_budget}",
            initialization.scanned_rows,
        );

        let row_index = storage
            .log
            .iter()
            .position(|row| {
                row.block != graph.entry()
                    && row.backing.place.segments.is_empty()
                    && matches!(&row.stored, Stored::Moved(source) if source.segments.is_empty())
            })
            .expect("a branch copies its formal");
        let destination = storage.log[row_index].backing.clone();
        // One arrival transfers just the leaf. Its initial contents are the
        // same, but it carries no evidence for a newly enclosing record.
        let mut projected = destination.place.clone();
        projected.segments.extend_from_slice(&leaf.segments);
        storage.log[row_index].backing = Backing::direct(projected);
        if let Stored::Moved(source) = &mut storage.forming().log[row_index].stored {
            source.segments.extend_from_slice(&leaf.segments);
        }
        for initialization_only in [false, true] {
            let mut shallower = if initialization_only {
                storage.initialization_budget()
            } else {
                storage.budget()
            };
            let reached = storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut shallower,
                    Construct::Operation(operation.id),
                )
                .unwrap();
            if initialization_only {
                assert!(!matches!(reached, Reached::Unestablished | Reached::Cycle));
            } else {
                assert_eq!(reached, Reached::Established(0));
            }
        }
        storage.log[row_index].backing = destination;

        // That same arrival now supplies no contents. A valid sibling arrival
        // cannot establish the joined value on its behalf.
        storage.log[row_index].stored = Stored::Vacated;
        for mut missing in [storage.budget(), storage.initialization_budget()] {
            assert_eq!(
                storage
                    .reaching(
                        &mut references,
                        tables,
                        Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut missing,
                        Construct::Operation(operation.id)
                    )
                    .unwrap(),
                Reached::Unestablished
            );
        }

        // Disconnect the invocation's incoming edges from the equation graph.
        // Keep their identities so each cleanup still names its actual source.
        // The remaining backedges can carry contents but cannot initialize them.
        let mut unseeded = tables.clone();
        for (_, edge) in unseeded.edges.iter_mut() {
            if edge.source == graph.entry()
                && matches!(
                    edge.destination,
                    terminal_check_tables::edges::Destination::Block(_)
                )
            {
                edge.destination = terminal_check_tables::edges::Destination::Return;
            }
        }
        let cyclic_graph = Graph::new(machine.id, machine, &unseeded).unwrap();
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &cyclic_graph,
            &unseeded,
            &types,
            &type_index,
            &mut references,
        )
        .expect("the unseeded graph has its own incoming bindings");
        for mut cycle in [storage.budget(), storage.initialization_budget()] {
            assert_eq!(
                storage
                    .reaching(
                        &mut references,
                        &unseeded,
                        Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut cycle,
                        Construct::Operation(operation.id)
                    )
                    .unwrap(),
                Reached::Unestablished
            );
        }
    }

    #[test]
    fn a_saved_slice_cannot_use_a_later_iterations_endpoints() {
        let source = r#"
machine walk<'a>(bytes: @'a [u8], saved: @'a [u8], count: u64, first: bool) {
    let fresh: @'a [u8] = bytes[0..count];
    transition first {
        true -> inspect(bytes, fresh, count, fresh),
        false -> inspect(bytes, saved, count, fresh)
    }
}
machine inspect<'a>(bytes: @'a [u8], saved: @'a [u8], count: u64, fresh: @'a [u8]) {
    let current: u64 = fresh.length;
    let previous: u64 = saved.length;
    transition count > 1 {
        true -> walk(bytes, saved, count - 1, false),
        false -> done()
    }
    machine done() {}
}
machine entry() {
    let bytes: [u8; 3] = [11, 22, 33];
    walk(@bytes[..], @bytes[..], 3, true);
}
"#;
        let input = storage_fixture(source);
        let module = &input.module;
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. })
                })
            })
            .unwrap();
        let producer = machine
            .operations()
            .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. }))
            .unwrap()
            .id;
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptor_graph = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptor_graph,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();
        let mut current = 0;
        let mut saved = 0;
        let mut observations = Vec::new();
        for operation in machine.operations() {
            if !matches!(operation.kind, OperationKind::ByteSequenceLength { .. }) {
                continue;
            }
            let point = ProgramPoint::AfterOperation(operation.id);
            if !graph
                .dominates(ProgramPoint::AfterOperation(producer), point)
                .unwrap()
            {
                continue;
            }
            let leaf = storage.read_leaf(operation).unwrap().unwrap();
            let (block, after) = graph.locate(point).unwrap();
            // This query follows the underlying producer. Ordinary reads
            // instead retain their distinct block-entry snapshot identities.
            let mut trace = storage.budget();
            let reached = storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut trace,
                    Construct::Operation(operation.id),
                )
                .unwrap();
            let extent = storage
                .extent_contents(
                    &mut references,
                    tables,
                    producer,
                    point,
                    operation.result.scalar_ref().unwrap().scalar_type,
                    &trace,
                )
                .unwrap();
            if observations.len() < 8 {
                observations.push((
                    operation.id,
                    reached,
                    storage.current_extent(producer, &trace).unwrap(),
                    extent.is_some(),
                ));
            }
            if storage.current_extent(producer, &trace).unwrap()
                && reached == Reached::Extent(producer)
            {
                assert!(
                    extent.is_some(),
                    "the current slice keeps its actual endpoints"
                );
                current += 1;
            } else if !storage.current_extent(producer, &trace).unwrap() {
                assert!(
                    extent.is_none(),
                    "the saved slice must not borrow today's endpoint values"
                );
                saved += 1;
            }
        }
        assert!(
            current > 0,
            "the current descriptor must be exercised: machine {:?}, producer {:?}, observations {:?}",
            machine.id,
            producer,
            observations
        );
        assert!(
            saved > 0,
            "the descriptor captured before the backedge must be exercised"
        );
    }

    #[test]
    fn block_entry_snapshots_keep_arrivals_sound_across_vacated_single_and_merged_paths() {
        let prepare_storage = |source: &str| {
            let typed =
                crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(source));
            let root = typed
                .trees()
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == "entry")
                .unwrap()
                .symbol;
            let prepared = crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[root],
                    subjects: &[],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input")
            .program;
            let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
                prepared
            else {
                panic!("the block-entry snapshot test must prepare");
            };
            prepared
                .closure
                .unwrap_or_else(|error| panic!("{}", error.detail))
        };

        // Acyclic match join: merged distinct arrivals fall back to the
        // block-entry snapshot, a single upstream value survives, and an
        // uninitialized path still fails closed.
        let acyclic = prepare_storage(
            r#"
data Point { x: u32; y: u32; }
domain Point::Small requires self.x < 100u32;
machine entry(choose: bool, v: u32) -> u32 requires v < 50u32 {
    let raw: Point = match choose {
        true -> Point { x: v, y: 0u32 },
        false -> Point { x: 7u32, y: 0u32 }
    };
    let p: Point in Small = raw as +Small;
    let plain: Point = p as -Small;
    plain.x
}
"#,
        );
        {
            let module = &acyclic.module;
            let machine = &module.machines[0];
            let tables = acyclic.tables.machines.get(machine.id).unwrap();
            let graph = Graph::new(machine.id, machine, tables).unwrap();
            let types = tables.values.map(|_, row| row.scalar_type);
            let descriptor_graph = reference_graph(module, machine.id).unwrap();
            let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &descriptor_graph,
            );
            let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            );
            let mut storage = Storage::new(
                machine.id,
                machine,
                module,
                &[],
                &graph,
                tables,
                &types,
                &type_index,
                &mut references,
            )
            .unwrap();
            let operation = machine
                .operations()
                .find(|operation| storage.read_leaf(operation).unwrap().is_some())
                .expect("join reads p.x");
            let leaf = storage.read_leaf(operation).unwrap().unwrap();
            let (block, after) = graph
                .locate(ProgramPoint::AfterOperation(operation.id))
                .unwrap();
            assert!(!graph.in_cycle(block).unwrap());

            let mut snapshot = storage.snapshot_budget();
            let reached = storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut snapshot,
                    Construct::Operation(operation.id),
                )
                .unwrap();
            let Reached::Value(entry_value) = reached else {
                panic!(
                    "merged initialized arrivals must expose the block-entry snapshot: {reached:?}"
                );
            };
            assert!(matches!(
                tables.values.get(entry_value).unwrap().origin,
                ValueOrigin::StorageContent { after: None, .. }
            ));
            assert!(
                storage
                    .read_premises(&mut references, tables, operation)
                    .unwrap()
                    .is_empty(),
                "locally constructed values arriving at a block parameter are not inter-machine boundary contents"
            );

            let x_writes: Vec<usize> = storage
                .log
                .iter()
                .enumerate()
                .filter_map(|(pos, row)| {
                    (row.backing.place.segments == leaf.segments
                        && matches!(row.stored, Stored::Value(_)))
                    .then_some(pos)
                })
                .collect();
            assert_eq!(x_writes.len(), 2, "both branches initialize Point.x");
            let Stored::Value(shared_value) = storage.log[x_writes[0]].stored else {
                unreachable!()
            };
            let saved_second = std::mem::replace(
                &mut storage.forming().log[x_writes[1]].stored,
                Stored::Value(shared_value),
            );
            let mut single = storage.snapshot_budget();
            assert_eq!(
                storage
                    .reaching(
                        &mut references,
                        tables,
                        Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut single,
                        Construct::Operation(operation.id),
                    )
                    .unwrap(),
                Reached::Value(shared_value)
            );

            storage.log[x_writes[1]].stored = Stored::Vacated;
            for mut trace in [
                storage.snapshot_budget(),
                storage.provenance_budget(),
                storage.budget(),
                storage.initialization_budget(),
            ] {
                assert_eq!(
                    storage
                        .reaching(
                            &mut references,
                            tables,
                            Asked::Contents(&leaf),
                            (block, after - 1),
                            &mut trace,
                            Construct::Operation(operation.id),
                        )
                        .unwrap(),
                    Reached::Unestablished
                );
            }
            storage.log[x_writes[1]].stored = saved_second;
        }

        // Cyclic head: even with a single upstream write, a cycle member uses
        // its entry snapshot so inferred and declared head contracts apply,
        // while initialization checks still refuse a vacated arrival.
        let cyclic = prepare_storage(
            r#"
data Point requires self.x < 100u32 { x: u32; y: u32; }
machine entry(choose: bool, v: u32) -> u32 requires v < 50u32 {
    transition { _ -> block left(choose, v) }
    machine left(choose: bool, v: u32) -> u32 {
        transition { _ -> block step(Point { x: v, y: 0u32 }, choose, v) }
    }
    machine step(p: Point, choose: bool, v: u32) -> u32 {
        let found: u32 = p.x;
        transition choose {
            true -> found,
            false -> block left(choose, v)
        }
    }
}
"#,
        );
        {
            let module = &cyclic.module;
            let machine = module
                .machines
                .iter()
                .find(|machine| {
                    machine.operations().any(|operation| {
                        matches!(
                            operation.kind,
                            OperationKind::ScalarStructuralField { .. }
                                | OperationKind::PrimitiveScalarRead { .. }
                        )
                    })
                })
                .unwrap();
            let tables = cyclic.tables.machines.get(machine.id).unwrap();
            let graph = Graph::new(machine.id, machine, tables).unwrap();
            let types = tables.values.map(|_, row| row.scalar_type);
            let descriptor_graph = reference_graph(module, machine.id).unwrap();
            let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &descriptor_graph,
            );
            let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            );
            let mut storage = Storage::new(
                machine.id,
                machine,
                module,
                &[],
                &graph,
                tables,
                &types,
                &type_index,
                &mut references,
            )
            .unwrap();
            let operation = machine
                .operations()
                .find(|operation| storage.read_leaf(operation).unwrap().is_some())
                .expect("step reads p.x");
            let leaf = storage.read_leaf(operation).unwrap().unwrap();
            let (block, after) = graph
                .locate(ProgramPoint::AfterOperation(operation.id))
                .unwrap();
            assert!(graph.in_cycle(block).unwrap());
            let mut snapshot = storage.snapshot_budget();
            let Reached::Value(entry_value) = storage
                .reaching(
                    &mut references,
                    tables,
                    Asked::Contents(&leaf),
                    (block, after - 1),
                    &mut snapshot,
                    Construct::Operation(operation.id),
                )
                .unwrap()
            else {
                panic!("a cyclic head must expose its block-entry snapshot");
            };
            assert!(matches!(
                tables.values.get(entry_value).unwrap().origin,
                ValueOrigin::StorageContent { after: None, .. }
            ));

            let x_write = storage
                .log
                .iter()
                .position(|row| {
                    row.backing.place.segments == leaf.segments
                        && matches!(row.stored, Stored::Value(_))
                })
                .unwrap();
            storage.log[x_write].stored = Stored::Vacated;
            let mut init = storage.initialization_budget();
            assert_eq!(
                storage
                    .reaching(
                        &mut references,
                        tables,
                        Asked::Contents(&leaf),
                        (block, after - 1),
                        &mut init,
                        Construct::Operation(operation.id),
                    )
                    .unwrap(),
                Reached::Unestablished
            );
        }
    }
}
