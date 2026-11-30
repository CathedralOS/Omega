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

mod bindings;
mod lifecycle;
mod lineage;
mod loans;
mod log;
mod reaching;
mod reads;
mod structure;
mod views;

use reads::read_selectors::{index_literal, index_segment, indexed_place};
use views::Backing;

pub(crate) use bindings::{
    AtCall, AtEntry, AtJoin, CallObservations, InputPlaces, Returned, clause_input,
};
use bindings::{Held, Named, Observed, TheoremSubjects, extended, position_of};
pub(crate) use lineage::{Lineage, StorageAddresses, StorageBoundaries, lineage, overlap};
use lineage::{StorageEffect, asked_root, is_shared_view, is_stored_view, provider_value_scalar};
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
    reads: BTreeMap<reads::read_selectors::ReadCell, Vec<ObservedRead>>,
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
    arrivals: Vec<Vec<structure::arrivals::Arrival>>,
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
                        .map(|_| structure::arrivals::Arrival::default())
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

    fn nominal_result_matches(
        &self,
        site: OperationId,
        callee: MachineId,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
    ) -> bool {
        let key = (
            self.machine,
            terminal_psi::CallSite::Operation(site),
            terminal_psi::generic_calls::CallTypePosition::Result,
        );
        self.nominal_calls
            .binary_search_by_key(&key, |row| row.key())
            .ok()
            .and_then(|index| self.nominal_calls.get(index))
            .is_some_and(|row| {
                row.callee == callee && row.actual == actual && row.expected == expected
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
            ) if ty == actual.structural_type
                || call.structural_inputs().1.is_some_and(|callee| {
                    self.nominal_result_matches(site, callee, actual.structural_type, ty)
                }) =>
            {
                (
                    Some((
                        formal,
                        ty,
                        Lineage {
                            root: actual.place,
                            segments: Vec::new(),
                        },
                    )),
                    None,
                )
            }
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
                        declared.structural_type,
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
}

#[cfg(test)]
mod observation_tests;
