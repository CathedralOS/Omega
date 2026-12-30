// Storage place analysis for one machine: we answer what a place holds when an
// operation uses it — for read equations, copies, initialization, domain goals,
// and invariant windows — with one backward reaching walk (`Storage::reaching`)
// over three inputs: the store log we derive from lowered operations (`log`),
// the single overlap relation over place segments (`lineage::overlap`), and the
// control-flow graph (`Graph`).
//
// From the point before a use of one scalar leaf, the walk searches backward
// until it meets the last overlapping store on each path. Three things can
// supply a path:
// - a store of value `v` into the exact leaf supplies `v`;
// - a whole-storage transfer (whole copy, record operand, field store) supplies
//   what the matching leaf of its source held just before the store, and the
//   walk continues there (the exact declared call producing a root supplies its
//   initial logical identity when retained; other overlapping stores supply
//   contents without one);
// - a path reaching machine entry with no intervening store is supplied by the
//   place's entry content when its root is a formal (`fact_validity.md`), and
//   by nothing otherwise.
// A local declared without an initializer zero-constructs its scalar leaves and
// establishes the first declared case of each sum; for a gated type, zeroing
// opens an invariant window so observing a zeroed leaf while the window is open
// refuses as `Unestablished` (`Storage::consumptions`).
//
// Read equations (`fact_validity.md`, `control_flow.md`) assert `read == v`
// only when every arriving path supplies the same value `v`; disagreement or
// missing identity yields no equation rather than a refusal. Initialization
// (`Storage::uses`) requires every scalar leaf at or beneath a used place to be
// established on every path. Invariant windows (`Storage::consumptions`) ask
// the same walk which write a path meets last: the opening write leaves the
// window open, while a restoring store or whole write closes it.
//
// `StoragePlan` holds the machine-wide derived tables (store log, CSR write
// index, boundary snapshots, cleanup writes, and recorded reads) behind an
// `Arc` so multiple checking phases share one immutable plan while each phase
// keeps its own lazy per-view caches (`OnceCell`s and block-parameter arrivals)
// on `Storage`.

// Scope boundary: we derive stores directly from lowered operations instead of
// trusting elaboration's write log, because every goal over a field names the
// value its leaf holds — a mismatched log row would prove a different goal.
// Elaboration's place table and entry/call snapshots are authenticated against
// the lowered form before any query runs (`log`). Knowledge here names values
// only: we never emit propositions about places, and initialization and
// invariant-window checks are structural judgments with no proof evidence.

use arena::NumericId;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, EdgeId, InvocationSite, MachineId, ObligationId,
    OperationId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_check_tables::bindings::{PlaceOrigin, Segment};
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
use terminal_semantics::substitution::clauses::GoalValues;

use crate::graph::Graph;
use crate::{CaseAnswer, StorageUse, refusal};

#[path = "bindings/bindings.rs"]
pub(crate) mod bindings;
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

/// Machine-scoped dense table mapping interned `ExactPlaceId`s to their
/// resolved `(Shape, root PlaceId)` so entry and returned type-premise passes
/// avoid per-call allocations and repeated parent walks.
#[derive(Default)]
pub(crate) struct PlaceShapeTable<'a> {
    pub(in crate::storage::places) entries: Vec<Option<(Shape<'a>, PlaceId)>>,
}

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
            ScalarTerm::value(
                name.value,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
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
    let owner = lineage::root_of_place(lowered.id, &tables.places, place).ok()?;
    lowered
        .structural_places
        .get(index(owner.get()))
        .filter(|root| root.id == owner)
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

impl Owner {
    /// Order by captured storage and the declaration's clause identity.
    /// The source alias in DefaultRequirement is deliberately absent.
    pub(crate) fn key(&self) -> impl Ord + '_ {
        (
            &self.place,
            self.requirement.carrier,
            self.requirement.domain(),
            self.requirement.type_clause_index(),
        )
    }
}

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
pub(crate) struct Window<'writes> {
    pub(crate) obligation: ObligationId,
    /// The store or zero establishment that opened it.
    pub(crate) opened_by: OperationId,
    pub(crate) owner: Owner,
    pub(crate) backing: Backing,
    pub(crate) origin: WindowOrigin,
    /// Sorted stores that proved this clause of this place, shared by all
    /// windows with the same captured owner.
    pub(crate) restored: &'writes [OperationId],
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
pub(crate) struct BoundPayload<'a> {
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
        Segment::Field(_)
        | Segment::Case(_)
        | Segment::FixedRange { .. }
        | Segment::Extent
        | Segment::RepresentationView { .. }
        | Segment::Referent
        | Segment::AnyElement
        | Segment::UnknownContents => None,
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
    /// Shared per-module cache of `carried_writable_referents_indexed` keyed by
    /// `(StructuralTypeId, StructuralAccess, upgrade)` so deep nested struct
    /// types are traversed once per module instead of once per call argument.
    pub(crate) carried_referents: Option<&'a CarriedReferentsTable>,
    graph: &'a Graph,
    plan: std::sync::Arc<StoragePlan>, // Shared across phases; mutated only while `Arc::get_mut` succeeds during construction.
    arrival_offsets: Vec<u32>, // Indexed by `block.id - 1`; empty when the machine has zero structural block parameters.
    arrivals: Vec<structure::arrivals::Arrival>,
}

/// Lock-free per-module cache for `carried_writable_referents_indexed`,
/// indexed densely by `(type_id - 1) * 8 + access_slot * 2 + upgrade`.
pub(crate) struct CarriedReferentsTable {
    slots: Vec<
        std::sync::OnceLock<Option<terminal_semantics::borrowed_storage::CarriedWritableReferents>>,
    >,
}

impl CarriedReferentsTable {
    pub(crate) fn new(type_count: usize) -> Self {
        let len = type_count.saturating_mul(8);
        let mut slots = Vec::with_capacity(len);
        slots.resize_with(len, std::sync::OnceLock::new);
        Self { slots }
    }

    #[inline]
    fn slot_index(
        structural_type: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
        upgrade: bool,
    ) -> Option<usize> {
        let access_slot = match access {
            terminal_psi::StructuralAccess::Owned => 0usize,
            terminal_psi::StructuralAccess::SharedBorrow => 1usize,
            terminal_psi::StructuralAccess::MutableBorrow => 2usize,
            terminal_psi::StructuralAccess::WriteOnlyBorrow => 3usize,
        };
        let type_slot = usize::try_from(structural_type.get().checked_sub(1)?).ok()?;
        type_slot
            .checked_mul(8)?
            .checked_add(access_slot * 2 + usize::from(upgrade))
    }

    pub(crate) fn get_or_compute(
        &self,
        type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
        upgrade: bool,
    ) -> Option<std::borrow::Cow<'_, terminal_semantics::borrowed_storage::CarriedWritableReferents>>
    {
        if let Some(slot) = Self::slot_index(structural_type, access, upgrade)
            .and_then(|slot_index| self.slots.get(slot_index))
        {
            let entry = slot.get_or_init(|| {
                terminal_semantics::borrowed_storage::carried_writable_referents_indexed(
                    type_index,
                    structural_type,
                    access,
                    upgrade,
                )
            });
            return entry.as_ref().map(std::borrow::Cow::Borrowed);
        }
        terminal_semantics::borrowed_storage::carried_writable_referents_indexed(
            type_index,
            structural_type,
            access,
            upgrade,
        )
        .map(std::borrow::Cow::Owned)
    }
}

type FieldKey = (
    StructuralTypeId,
    Option<semantic_vocabulary::StructuralCaseId>,
    semantic_vocabulary::StructuralFieldId,
);

/// Per-module dense bitsets summarizing which structural types declare
/// `requires` clauses directly or anywhere in their transitively reachable
/// field/case/referent/element subgraph. Unknown or missing type IDs fail
/// closed (`true`).
pub(crate) struct ModuleTypeClauses {
    // Only fields outside their natural slot need an entry. Case IDs are local to a type.
    field_slots: Box<[(FieldKey, usize)]>,
    present: InlineBitset,
    direct: InlineBitset,
    subtree: InlineBitset,
    type_count: usize,
}

impl ModuleTypeClauses {
    pub(crate) fn new(structural_types: &[terminal_psi::StructuralTypeDeclaration]) -> Self {
        let mut field_slots = Vec::new();
        for declaration in structural_types {
            let mut record_fields = |case, fields: &[StructuralFieldDeclaration]| {
                for (slot, field) in fields.iter().enumerate() {
                    if field.id.get() != slot as u64 + 1 {
                        field_slots.push(((declaration.id, case, field.id), slot));
                    }
                }
            };
            if let Some(fields) = declaration.shape.direct_fields() {
                record_fields(None, fields);
            }
            for case in declaration.shape.sum_cases().unwrap_or_default() {
                record_fields(Some(case.id), &case.fields);
            }
        }
        field_slots.sort_unstable();
        let field_slots = field_slots.into_boxed_slice();
        let max_slot = structural_types
            .iter()
            .map(|decl| decl.id.get() as usize)
            .max()
            .unwrap_or(0);
        // Guard against wildly sparse synthetic IDs: fail closed beyond 4x density.
        let max_allowed = structural_types.len().saturating_mul(4).max(1024);
        if max_slot == 0 || max_slot > max_allowed {
            return Self {
                field_slots,
                present: InlineBitset::new(),
                direct: InlineBitset::new(),
                subtree: InlineBitset::new(),
                type_count: 0,
            };
        }
        let mut present = InlineBitset::new();
        let mut direct = InlineBitset::new();
        for decl in structural_types {
            let slot = (decl.id.get() - 1) as usize;
            present.insert(slot);
            if !decl.requires.is_empty() {
                direct.insert(slot);
            }
        }
        let mut subtree = direct.clone();
        let mut in_degree_counts = vec![0u32; max_slot];
        fn visit_children(
            decl: &terminal_psi::StructuralTypeDeclaration,
            mut on_child: impl FnMut(StructuralTypeId),
        ) {
            let mut walk_fields = |fields: &[StructuralFieldDeclaration]| {
                for field in fields {
                    match field.field_type {
                        StructuralFieldType::Structural(child) => on_child(child),
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. } => {}
                    }
                }
            };
            match &decl.shape {
                StructuralTypeShape::Reference { referent, .. } => on_child(*referent),
                StructuralTypeShape::ElementView { element, .. }
                | StructuralTypeShape::FixedArray { element, .. } => on_child(*element),
                StructuralTypeShape::Record { fields, .. } => walk_fields(fields),
                StructuralTypeShape::Sum { cases } => {
                    for case in cases {
                        walk_fields(&case.fields);
                    }
                }
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    walk_fields(fields);
                    for case in cases {
                        walk_fields(&case.fields);
                    }
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        for decl in structural_types {
            let parent_slot = (decl.id.get() - 1) as usize;
            visit_children(decl, |child| {
                let child_slot = usize::try_from(child.get() - 1).unwrap_or(usize::MAX);
                if child_slot < max_slot && present.contains(child_slot) {
                    in_degree_counts[child_slot] = in_degree_counts[child_slot].saturating_add(1);
                } else {
                    subtree.insert(parent_slot);
                }
            });
        }
        let mut rev_offsets = vec![0usize; max_slot + 1];
        for slot in 0..max_slot {
            rev_offsets[slot + 1] = rev_offsets[slot] + in_degree_counts[slot] as usize;
        }
        let mut rev_edges = vec![0u32; rev_offsets[max_slot]];
        let mut write_cursors = rev_offsets[..max_slot].to_vec();
        for decl in structural_types {
            let parent_slot = (decl.id.get() - 1) as u32;
            visit_children(decl, |child| {
                let child_slot = usize::try_from(child.get() - 1).unwrap_or(usize::MAX);
                if child_slot < max_slot && present.contains(child_slot) {
                    let write_position = write_cursors[child_slot];
                    rev_edges[write_position] = parent_slot;
                    write_cursors[child_slot] = write_position + 1;
                }
            });
        }
        fn propagate_up(set: &mut InlineBitset, rev_offsets: &[usize], rev_edges: &[u32]) {
            let mut worklist: Vec<u32> = set
                .iter_ones()
                .filter_map(|slot| u32::try_from(slot).ok())
                .collect();
            while let Some(child_slot) = worklist.pop() {
                let start = rev_offsets[child_slot as usize];
                let end = rev_offsets[child_slot as usize + 1];
                for &parent_slot in &rev_edges[start..end] {
                    if set.insert(parent_slot as usize) {
                        worklist.push(parent_slot);
                    }
                }
            }
        }
        propagate_up(&mut subtree, &rev_offsets, &rev_edges);
        Self {
            field_slots,
            present,
            direct,
            subtree,
            type_count: max_slot,
        }
    }

    #[inline]
    pub(crate) fn has_direct(&self, id: StructuralTypeId) -> bool {
        let slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
        if slot >= self.type_count || !self.present.contains(slot) {
            return true;
        }
        self.direct.contains(slot)
    }

    #[inline]
    pub(crate) fn has_subtree(&self, id: StructuralTypeId) -> bool {
        let slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
        if slot >= self.type_count || !self.present.contains(slot) {
            return true;
        }
        self.subtree.contains(slot)
    }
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
    formal_slots: arena::FlatFnvMap<(u32, u64), usize>,
    field_overlaps: std::sync::Arc<terminal_psi::OverlappingFields>,
    pub(crate) type_clauses: std::sync::Arc<ModuleTypeClauses>,
    boundaries: std::sync::Arc<StorageBoundaries>,
    log: Vec<Logged>, // Ordered by `(block, position)` once `record_retained_mutable_loan_writes` finishes.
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
    cleanup_writes: Vec<crate::owned_cleanup::Write>, // Sorted by `(edge, action_ordinal)` for `partition_point` slices.
    /// Physical roots that appear as `backing.root` or `captured.root` in `cleanup_writes`.
    cleanup_written_roots: InlineBitset,
    observations: Vec<BlockObservations>, // Indexed by `block.id - 1`.
    default_operations: IdTable<
        OperationId,
        Vec<terminal_semantics::structural_qualifications::DefaultRequirement>,
    >,
    /// True when any structural parameter/result carries domain qualifications or
    /// any structural type reachable from this machine's places has `requires`
    /// clauses (or fails type lookup, fail-closed).
    pub(crate) has_type_clauses_or_domains: bool,
}

fn machine_may_have_defaults(
    lowered: &TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    type_clauses: &ModuleTypeClauses,
) -> bool {
    for block in &lowered.blocks {
        for operation in &block.operations {
            if matches!(
                operation.kind,
                OperationKind::EstablishZeroedStructural { .. }
            ) {
                return true;
            }
            for (used, _) in operation.kind.storage_uses() {
                let segments: &[terminal_psi::StructuralPathSegment] = match used {
                    terminal_psi::StructuralStorageUse::Projection(projection) => projection.path,
                    terminal_psi::StructuralStorageUse::Element { descriptor, path } => {
                        for segment in descriptor.path {
                            if let terminal_psi::StructuralPathSegment::RepresentationView {
                                structural_type,
                                ..
                            } = *segment
                                && type_clauses.has_subtree(structural_type)
                            {
                                return true;
                            }
                        }
                        path
                    }
                    terminal_psi::StructuralStorageUse::Type(target) => {
                        if type_clauses.has_subtree(target) {
                            return true;
                        }
                        continue;
                    }
                    terminal_psi::StructuralStorageUse::Place(_)
                    | terminal_psi::StructuralStorageUse::Canonical { .. }
                    | terminal_psi::StructuralStorageUse::ObservedField { .. } => continue,
                };
                for segment in segments {
                    if let terminal_psi::StructuralPathSegment::RepresentationView {
                        structural_type,
                        ..
                    } = *segment
                        && type_clauses.has_subtree(structural_type)
                    {
                        return true;
                    }
                }
            }
            for argument in operation.kind.structural_arguments() {
                for segment in &argument.path {
                    if let terminal_psi::StructuralPathSegment::RepresentationView {
                        structural_type,
                        ..
                    } = *segment
                        && type_clauses.has_subtree(structural_type)
                    {
                        return true;
                    }
                }
            }
            if (matches!(operation.kind, OperationKind::StructuralLeafCopy { .. })
                || operation.declared_invocation().is_some()
                || operation.kind.callable_invocation().is_some())
                && operation
                    .result
                    .as_structural()
                    .is_some_and(|result| type_index.has_borrowed_storage(result.structural_type))
            {
                return true;
            }
        }
    }
    false
}

fn machine_has_type_clauses_or_domains(
    lowered: &TerminalMachine,
    type_clauses: &ModuleTypeClauses,
) -> bool {
    for formal in &lowered.structural_parameters {
        if !formal.qualifications.is_empty()
            || !formal.projected_qualifications.is_empty()
            || type_clauses.has_subtree(formal.structural_type)
        {
            return true;
        }
    }
    if let TerminalMachineResult::Structural(result) = &lowered.result
        && type_clauses.has_subtree(result.structural_type)
    {
        return true;
    }
    for block in &lowered.blocks {
        for formal in &block.structural_parameters {
            if !formal.qualifications.is_empty()
                || !formal.projected_qualifications.is_empty()
                || type_clauses.has_subtree(formal.structural_type)
            {
                return true;
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.as_structural()
                && (!result.qualifications.is_empty()
                    || !result.projected_qualifications.is_empty()
                    || type_clauses.has_subtree(result.structural_type))
            {
                return true;
            }
        }
    }
    for place in &lowered.structural_places {
        match place.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            }
            | StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } => {
                if type_clauses.has_subtree(structural_type) {
                    return true;
                }
            }
            StructuralPlaceKind::ProviderAttachment { .. } => return true,
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result => {}
        }
    }
    false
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
        let total_parameters: usize = lowered
            .blocks
            .iter()
            .map(|block| block.structural_parameters.len())
            .sum();
        let (arrival_offsets, arrivals) = if total_parameters == 0 {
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
            let mut flat = Vec::with_capacity(total_parameters);
            flat.resize_with(total_parameters, structure::arrivals::Arrival::default);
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
            carried_referents: None,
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

    pub(in crate::storage::places) fn carried_writable_referents(
        &self,
        structural_type: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
        upgrade: bool,
    ) -> Option<std::borrow::Cow<'_, terminal_semantics::borrowed_storage::CarriedWritableReferents>>
    {
        if let Some(cache) = self.carried_referents {
            return cache.get_or_compute(self.type_index, structural_type, access, upgrade);
        }
        terminal_semantics::borrowed_storage::carried_writable_referents_indexed(
            self.type_index,
            structural_type,
            access,
            upgrade,
        )
        .map(std::borrow::Cow::Owned)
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
            None,
            None,
            None,
            None,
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
        carried_referents: Option<&'a CarriedReferentsTable>,
        shared_field_overlaps: Option<
            &'a Result<std::sync::Arc<terminal_psi::OverlappingFields>, &'static str>,
        >,
        shared_type_clauses: Option<&'a std::sync::Arc<ModuleTypeClauses>>,
        shared_cleanup_catalog: Option<&'a Result<crate::owned_cleanup::Catalog<'a>, &'static str>>,
        references: &mut DescriptorAnalysis<'a>,
        boundaries: std::sync::Arc<StorageBoundaries>,
    ) -> Checked<Self> {
        let field_overlaps = match shared_field_overlaps {
            Some(Ok(overlaps)) => overlaps.clone(),
            Some(Err(reason)) => {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    reason,
                ));
            }
            None => std::sync::Arc::new(
                terminal_psi::OverlappingFields::from_applications(
                    &module.layouts.target_layout_applications,
                )
                .map_err(|reason| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Machine,
                        reason,
                    )
                })?,
            ),
        };
        let type_clauses = match shared_type_clauses {
            Some(clauses) => clauses.clone(),
            None => std::sync::Arc::new(ModuleTypeClauses::new(&module.types.structural_types)),
        };
        let has_type_clauses_or_domains =
            machine_has_type_clauses_or_domains(lowered, &type_clauses);
        let may_have_defaults = has_type_clauses_or_domains
            || machine_may_have_defaults(lowered, type_index, &type_clauses);
        let mut default_operations = IdTable::default();
        if may_have_defaults {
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
            if defaults.machine_has_any_defaults().map_err(|error| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    error.detail,
                )
            })? {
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
            }
        }
        let mut formal_slots = arena::FlatFnvMap::new();
        for (slot, parameter) in lowered.structural_parameters.iter().enumerate().rev() {
            if parameter.position as usize != slot {
                formal_slots.insert((parameter.position, parameter.place.get()), slot);
            }
        }
        let plan = StoragePlan {
            formal_slots,
            field_overlaps,
            type_clauses,
            boundaries,
            log: Vec::new(),
            fixed_write_indices: IdTable::default(),
            writes_by_block: log::BlockWriteIndex::default(),
            written_roots: InlineBitset::new(),
            block_log_ranges: Vec::new(),
            last_root_writes: None,
            cleanup_writes: Vec::new(),
            cleanup_written_roots: InlineBitset::new(),
            observations: (0..graph.block_count())
                .map(|_| BlockObservations::default())
                .collect(),
            default_operations,
            has_type_clauses_or_domains,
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
        storage.carried_referents = carried_referents;
        storage.initial_contents_are_declared(references, tables)?;
        storage.forming().log = storage.stores(references, tables, value_types)?;
        let mut cleanup_writes = crate::owned_cleanup::writes_with_catalog(
            module,
            lowered,
            type_index,
            shared_cleanup_catalog,
            references,
        )?;
        if cleanup_writes.len() > 1
            && !cleanup_writes.is_sorted_by_key(|write| (write.edge, write.action_ordinal))
        {
            cleanup_writes.sort_by_key(|write| (write.edge, write.action_ordinal));
        }
        let mut cleanup_written_roots = InlineBitset::new();
        for write in &cleanup_writes {
            cleanup_written_roots.insert(index(write.backing.root.get()));
            cleanup_written_roots.insert(index(write.captured.root.get()));
        }
        storage.forming().cleanup_writes = cleanup_writes;
        storage.forming().cleanup_written_roots = cleanup_written_roots;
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
