// Checker tables for the lowered form: the unsealed Terminal Psi module that
// structure-only elaboration hands to the lowered-form checker
// (`wiki/drafts/designs/check_on_lowered_form.md`). Each machine gets its own
// `MachineTables` holding dense-ID tables for scalar values (`MachineValues`),
// knowledge rows (`MachineKnowledge`), hash-consed propositions
// (`MachinePropositions`), projected places (`bindings::PlaceRow`), conserved
// and proof obligations (`obligations::ObligationRow`), CFG edges and
// invocations (`edges`), and core collection contracts (`contracts`).
//
// Wherever the lowered form already mints an identity (values, blocks, edges,
// operations, machines, obligations, root places), we reuse the exact ID from
// `semantic_vocabulary` so the checker and emitted Terminal Psi refer to the
// same rows by array index instead of scanning or hashing maps. This module
// defines its own dense `NonZeroU64` IDs (`ExactPlaceId`, `KnowledgeId`,
// `InvocationId`, `CollectionContractId`) only where Terminal Psi has no
// corresponding row identity. Every lookup returns `Checked<T>` (a row or a
// typed `Refusal`), never a silent `None`.

// Scope boundary: semantic rows here never identify a fact, place, or
// obligation by authored spelling, printed expression, or source span. Source
// coordinates and display names live separately in `program::MachineSources`
// and `names::MachineNames` so no proof judgment can accidentally depend on
// formatting or text.

// Design note: `CrashSummaryTable` starts as a flat `Vec` scanned linearly up
// to `CRASH_SUMMARY_INLINE_LIMIT` (16) entries and only allocates an
// open-addressed hash table (`slots`) past that threshold. Most machines call
// only a handful of local callees with narrowed crash summaries, so avoiding a
// bucket allocation keeps the common case to a single cache-friendly scan.

mod cold_codec;
pub use cold_codec::{ColdCodecError, ColdMachineTablesBlob};
mod knowledge;
pub use knowledge::MachineKnowledge;
mod machine_values;
mod propositions;
pub use machine_values::MachineValues;
mod indices;
mod place_rows;
pub use place_rows::PlaceRows;
pub use propositions::{FactView, MachinePropositions, PropId, ScalarTermView, TermId};
mod shared_rows;
pub use shared_rows::{CheckingRows, LoopCheckingRows};

pub mod bindings;
pub mod contracts;
pub mod edges;
pub mod obligations;
pub mod values;

use std::num::NonZeroU64;

pub use arena::{IdTable, NumericId};
pub use semantic_vocabulary::{
    BlockId, EdgeId, InvocationSite, MachineId, ObligationId, OperationId, PlaceId, ValueId,
};

macro_rules! check_id {
    ($name:ident, $doc:literal) => {
        #[doc = $doc]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(NonZeroU64);

        impl NumericId for $name {
            fn new(raw: u64) -> Option<Self> {
                NonZeroU64::new(raw).map(Self)
            }

            fn get(self) -> u64 {
                self.0.get()
            }
        }
    };
}

check_id!(
    ExactPlaceId,
    "One exact projected place: a root place or a parent place plus one segment \
     (`bindings::PlaceRow`). The lowered form's `PlaceId` names roots only."
);
check_id!(
    KnowledgeId,
    "One knowledge row over value identities (`values::KnowledgeRow`)."
);
check_id!(
    InvocationId,
    "One invocation entry, ordinary or terminal (`edges::InvocationRow`). \
     `InvocationSite` is its coordinate in the lowered form, not a dense identity."
);
check_id!(
    CollectionContractId,
    "One core collection operation contract occurrence (`contracts::CollectionOperationContract`)."
);

/// Point in a machine's lowered graph where a row becomes available.
///
/// `wiki/spec/terminal-psi/fact_validity.md`: "A premise must dominate its use
/// and remain valid on every path to it." Making these points explicit turns
/// dominance into a graph check over IDs instead of source order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProgramPoint {
    /// Entry to a block, after binding its parameters.
    BlockEntry(BlockId),
    /// Normal continuation of an operation. fact_validity.md: "A partial
    /// operation establishes its result equation only on its normal successor,
    /// after its safety obligation is discharged."
    AfterOperation(OperationId),
    /// On an edge, after transfers and cleanup and before destination binding.
    /// fact_validity.md: "Each successor applies its own argument-to-parameter
    /// substitution."
    Edge(EdgeId),
    /// After capturing successor operands and completing earlier cleanup
    /// actions, before running `action_ordinal`.
    BeforeCleanup { edge: EdgeId, action_ordinal: u32 },
    /// After `action_ordinal` completes normally, before the next cleanup action.
    AfterCleanup { edge: EdgeId, action_ordinal: u32 },
}

/// Lowered construct a refusal refers to.
///
/// Diagnostics resolve source spans once through `LoweredSourceCustody` rather
/// than duplicating them here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Construct {
    Machine,
    Block(BlockId),
    Operation(OperationId),
    Edge(EdgeId),
    Value(ValueId),
    Place(ExactPlaceId),
    Obligation(ObligationId),
    Invocation(InvocationId),
}

impl From<terminal_psi::CallSite> for Construct {
    fn from(site: terminal_psi::CallSite) -> Self {
        match site {
            terminal_psi::CallSite::Operation(id) => Self::Operation(id),
            terminal_psi::CallSite::Edge(id) => Self::Edge(id),
        }
    }
}

/// Why a requested borrow conflicts with existing access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoanConflict {
    /// Both loans are exclusive.
    TwiceExclusive,
    /// One is exclusive and the other shared.
    ExclusiveAndShared,
    /// An exclusive loan of storage this machine holds only shared.
    ExclusiveOfShared,
    /// Observation bypasses a live exclusive descriptor.
    ObserveWhileExclusive,
    /// A write or move conflicts with a retained loan.
    ChangeWhileBorrowed,
    /// A parent is disposed before its children close.
    ReleaseBeforeChildren,
    /// The actual projected source does not grant the requested access.
    AccessExceedsParent,
}

/// Why a checking step refused the program. Add new variants here rather than
/// using free-form codes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefusalReason {
    /// Construct outside what this checker supports; fails closed.
    Unsupported,
    /// Proof evidence did not verify; the typed cause lets diagnostics report
    /// it without parsing `detail`.
    Unproved(UnprovedCause),
    /// Storage read on a path where nothing initialized it (compile error).
    /// Uninitialized locals are zero-constructed when zero satisfies the type
    /// (`local-without-initializer`); gated types require explicit setup
    /// (`wiki/spec/language/dependent_values.md`: "If zero satisfies the
    /// default domain, the value is zero-constructible. Otherwise the type is
    /// gated: construction or checked qualification must establish the domain
    /// before observation."). Structural check with no proof evidence.
    ///
    /// Also covers two sum checks: reading a case payload without proving that
    /// case on every path (structural_access.md: "Each `Case` step requires
    /// source admission to establish the selected case for the same root and
    /// prefix at the read's observation epoch."), and missing a dispatch arm
    /// (`wiki/spec/language/patterns.md`: "Every dispatch must cover the
    /// admitted subject. Missing runtime coverage is a compile error, not an
    /// implicit trap or fallthrough.").
    Unestablished,
    /// Edge did not account for an incoming conserved resource exactly once.
    /// ownership.md: "every incoming owned obligation occurs exactly once in
    /// the edge's transfer map, explicit terminal consumption, eligible
    /// automatic cleanup, or validated no-code affine discard."
    NotConserved,
    /// Two live resources or accesses conflict (overlap, aliasing, or access mode).
    Conflict,
    /// Access conflict at a successor forwarding existing storage without
    /// necessarily creating a new loan.
    ConflictingLoan(LoanConflict),
    /// ID is past the end of the table it was looked up in; see `row`.
    ForeignIdentity,
    /// Program violates a language rule (such as mismatched domains or an
    /// unauthorized cast). Published as a rejection (`detail` states the rule),
    /// never as unsupported. Use `Unsupported` if the checker merely cannot
    /// check a valid form.
    Violation,
    /// A call exceeds the named axis of its caller’s published contract.
    ExceededCeiling(contracts::CeilingAxis),
}

/// Why proof evidence did not verify.
///
/// None of these claims the goal is false (`wiki/spec/build/compiler_request.md`:
/// "Failure to find a proof is not proof of falsehood", "Diagnostics distinguish
/// failed source checking, invalid proof, unavailable evidence and
/// receiving-policy refusal."). Every cause except `NoRuleForGoalForm` and the
/// budget exhaustions publishes `Reject` (`wiki/spec/packages/review.md`:
/// "Unproved source contracts reject in Psi checking"). `NoRuleForGoalForm`
/// publishes `Incomplete` (`unproved-goal-form-outcome`), and
/// `GoalStepsExhausted` publishes `Incomplete` at its resource code
/// (`wiki/spec/build/configuration.md`: "Exhaustion leaves an unproved
/// obligation and a resource diagnostic; it grants no ... runtime fallback").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnprovedCause {
    /// The prover supports this goal form but found no derivation from
    /// available facts.
    NoDerivation,
    /// The prover found no derivation and produced an order counterexample
    /// witness for this obligation.
    OrderCounterexample,
    /// Proof search or kernel conversion hit its configured work limit.
    BudgetExhausted,
    /// Proof search for one goal hit its step budget (`limit` steps,
    /// `proof_search_goal_steps`, code 37).
    GoalStepsExhausted { limit: u32 },
    /// The attempted record-index expansion needs more summands than Build granted.
    IndexExpansionTermsExhausted { limit: u64, requested: u64 },
    /// The prover has no rule for this goal form (such as non-integer orders or
    /// unsupported propositions) and cannot decide it.
    NoRuleForGoalForm,
    /// The proof kernel refused the proof evidence ("an invalid proof evidence record is `Reject`").
    KernelRefused,
    /// A normal return failed to prove a published `ensures` clause.
    ReturnDoesNotEstablish,
}

impl UnprovedCause {
    /// Diagnostic text for this cause. Keep wording stable for tests; state
    /// what was not proved, never that the goal is false.
    pub const fn describe(self) -> &'static str {
        match self {
            Self::BudgetExhausted | Self::IndexExpansionTermsExhausted { .. } => {
                "mathematical proof budget exhausted"
            }
            Self::GoalStepsExhausted { .. } => "proof search step budget exhausted",
            Self::NoDerivation | Self::OrderCounterexample => {
                "no proof found from the facts available here"
            }
            Self::NoRuleForGoalForm => "the prover has no rule for this form of goal",
            Self::KernelRefused => "invalid proof: the proof kernel refused the proof evidence",
            Self::ReturnDoesNotEstablish => "not shown to hold on every normal return",
        }
    }

    /// True when the outcome is `Incomplete` rather than `Reject`.
    pub const fn is_incomplete(self) -> bool {
        matches!(
            self,
            Self::NoRuleForGoalForm
                | Self::BudgetExhausted
                | Self::GoalStepsExhausted { .. }
                | Self::IndexExpansionTermsExhausted { .. }
        )
    }
}

/// The source of a checking question. Static declarations and whole-program
/// judgments can exist in a Product that has no executable machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefusalSite {
    Machine(MachineId, Construct),
    Declaration(symbols::SymbolHandle),
    Program,
}

impl RefusalSite {
    pub const fn in_machine(self) -> Option<(MachineId, Construct)> {
        match self {
            Self::Machine(machine, concerns) => Some((machine, concerns)),
            Self::Declaration(_) | Self::Program => None,
        }
    }
}

impl From<MachineId> for RefusalSite {
    fn from(machine: MachineId) -> Self {
        Self::Machine(machine, Construct::Machine)
    }
}

/// Failure result from a checking step, with its reason, site, and optional source span.
#[must_use]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub reason: RefusalReason,
    pub site: RefusalSite,
    /// Source span when the authored construct carries one.
    pub source_span: Option<source_text::SourceSpan>,
    /// Diagnostic text only; never branch on or compare it.
    pub detail: Box<str>,
    /// Unproved check ID when `site` names its owner instead of the check itself.
    pub obligation: Option<ObligationId>,
}

impl Refusal {
    pub fn at(reason: RefusalReason, site: RefusalSite, detail: impl Into<String>) -> Self {
        Self {
            reason,
            site,
            source_span: None,
            detail: detail.into().into_boxed_str(),
            obligation: None,
        }
    }

    /// Returns the unproved check ID from `site`, or falls back to `self.obligation`.
    pub const fn unproved_obligation(&self) -> Option<ObligationId> {
        match self.site {
            RefusalSite::Machine(_, Construct::Obligation(obligation)) => Some(obligation),
            RefusalSite::Machine(..) | RefusalSite::Declaration(_) | RefusalSite::Program => {
                self.obligation
            }
        }
    }

    pub fn with_source_span(mut self, source_span: Option<source_text::SourceSpan>) -> Self {
        self.source_span = source_span;
        self
    }
}

/// Every later checking step returns `Checked<T>`: a row or a refusal.
pub type Checked<T> = Result<T, Refusal>;

/// Looks up a row, refusing any ID past the end of `table`.
///
/// IDs are machine-local integers without a machine tag, so this cannot catch
/// an in-range ID from another machine. Instead, APIs enforce isolation
/// structurally: every checking function accepts one `MachineTables` and only
/// IDs from it, and cross-machine calls go through `InvocationRow` (which
/// stores `MachineId` and positions, never callee-local IDs).
pub trait RowLookup<Id: NumericId, T> {
    fn lookup_row(&self, identity: Id) -> Option<&T>;
}

impl<Id: NumericId, T> RowLookup<Id, T> for IdTable<Id, T> {
    #[inline]
    fn lookup_row(&self, identity: Id) -> Option<&T> {
        self.get(identity)
    }
}

impl<Id: NumericId, T> RowLookup<Id, T> for CheckingRows<Id, T> {
    #[inline]
    fn lookup_row(&self, identity: Id) -> Option<&T> {
        self.get(identity)
    }
}

pub fn row<Id: NumericId, T, Table: RowLookup<Id, T> + ?Sized>(
    table: &Table,
    identity: Id,
    machine: MachineId,
    concerns: Construct,
) -> Checked<&T> {
    checked_row(table.lookup_row(identity), machine, concerns)
}

fn checked_row<T>(value: Option<T>, machine: MachineId, concerns: Construct) -> Checked<T> {
    value.ok_or_else(|| Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: crate::RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: Box::from("identity is past the end of this machine's table"),
        obligation: None,
    })
}

/// The term a record or case literal supplies for one erased scalar field.
/// Terminal Psi omits the field from runtime construction, so the checker
/// reads its value from here.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ErasedFieldTerm {
    pub operation: semantic_vocabulary::OperationId,
    pub field: semantic_vocabulary::StructuralFieldId,
    pub term: semantic_vocabulary::ScalarTerm,
}

/// An Identity of two classes of a quotient of data that has storage, and
/// the quotient's relation read at their two representatives. The checker
/// may prove the Identity from a proof of the relation by the quotient's
/// soundness (wiki/spec/proofs/quotients.md, "Set-quotient foundation":
/// `sound`), an assumption its receipt counts.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct QuotientSoundness {
    pub classes: semantic_vocabulary::ClauseIdentity,
    pub related: semantic_vocabulary::ClauseIdentity,
}

/// Return-value equation for a called machine, stated over its formals (such as
/// `Identity<bool>(CoinByValue::equals(left, right), result)` for a comparison).
/// Repeated pure calls with unchanged arguments produce the same result
/// (wiki/spec/proofs/contracts.md, "Equality bridges and comparison facts":
/// "Repeated admitted pure comparisons with the same selected operation and
/// exact unchanged arguments have the same Boolean denotation"). This defines
/// the operation's meaning, not a guarantee the callee body must prove.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AppliedOperation {
    pub callee: semantic_vocabulary::MachineId,
    /// When `Some(site)`, applies only to that exact call site (e.g. a
    /// forwarded generic call whose callback binders vary per site).
    pub site: Option<semantic_vocabulary::InvocationSite>,
    pub statement: semantic_vocabulary::Proposition,
}

/// Extra `ensures` clause written on an implementation member beyond its
/// requirement's contract. Calls to `callee` within the same implementation
/// gain this guarantee on normal return (wiki/spec/proofs/contracts.md,
/// "Equality bridges and comparison facts": "the final selected implementation
/// of that member", "through checked contracts"). The member's conformance
/// proof verifies it; external callers still see only the requirement contract
/// ("Private strengthening does not become a public guarantee").
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RealizedGuarantee {
    pub callee: semantic_vocabulary::MachineId,
    /// Position of the clause among the member's own `ensures`.
    pub clause: u32,
    pub statement: semantic_vocabulary::Proposition,
}

/// Static operands of a record index equality. A generic form names scalar inputs
/// by their binders. Its specialization binds those same binders to literals and
/// each abstract requirement to the operation selected by the supplied record.
#[derive(Debug, Clone, Default, Hash)]
pub struct IndexArguments {
    pub scalars: Vec<(symbols::SymbolHandle, semantic_vocabulary::ScalarTerm)>,
    pub operations: Vec<(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::ClauseDeclaration,
    )>,
}

/// Checker tables for one machine. Value, place, claim, and edge IDs are
/// machine-local in the lowered form (ownership.md: "Claim identities stay
/// machine-local"), so these tables are machine-local too.
const CRASH_SUMMARY_INLINE_LIMIT: usize = 16;

fn hash_crash_summary_machine(machine: semantic_vocabulary::MachineId) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(machine)
}

#[derive(Debug, Clone, Default)]
struct CrashSummaryInner {
    entries: Vec<(
        semantic_vocabulary::MachineId,
        Vec<terminal_psi::CrashRouteBucket>,
    )>,
    slots: Option<std::sync::Arc<[Option<usize>]>>, // `None` while `entries.len() <= 16`; power-of-two open-addressed index into `entries` once promoted.
}

impl CrashSummaryInner {
    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        let mask = capacity - 1;
        for (entry_index, &(entry_machine, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (hash_crash_summary_machine(entry_machine) as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

#[derive(Debug, Clone, Default)]
pub struct CrashSummaryTable {
    inner: Option<Box<CrashSummaryInner>>,
}

const _: () = assert!(std::mem::size_of::<CrashSummaryTable>() == 8);

impl std::hash::Hash for CrashSummaryTable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match &self.inner {
            Some(inner) => inner.entries.as_slice().hash(state),
            None => (&[] as &[(
                semantic_vocabulary::MachineId,
                Vec<terminal_psi::CrashRouteBucket>,
            )])
                .hash(state),
        }
    }
}

impl CrashSummaryTable {
    pub fn len(&self) -> usize {
        self.inner.as_deref().map_or(0, |inner| inner.entries.len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn entries(
        &self,
    ) -> &[(
        semantic_vocabulary::MachineId,
        Vec<terminal_psi::CrashRouteBucket>,
    )] {
        self.inner
            .as_deref()
            .map_or(&[], |inner| inner.entries.as_slice())
    }

    pub fn get(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&[terminal_psi::CrashRouteBucket]> {
        let inner = self.inner.as_deref()?;
        let Some(slots) = &inner.slots else {
            return inner
                .entries
                .iter()
                .find(|(entry_machine, _)| *entry_machine == machine)
                .map(|(_, routes)| routes.as_slice());
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash_crash_summary_machine(machine) as usize) & mask;
        loop {
            let entry_index = slots[slot_position]?;
            let (entry_machine, routes) = &inner.entries[entry_index];
            if *entry_machine == machine {
                return Some(routes.as_slice());
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    pub fn upsert(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        routes: Vec<terminal_psi::CrashRouteBucket>,
    ) {
        let inner = self
            .inner
            .get_or_insert_with(|| Box::new(CrashSummaryInner::default()));
        if inner.slots.is_none() {
            if let Some((_, existing_routes)) = inner
                .entries
                .iter_mut()
                .find(|(entry_machine, _)| *entry_machine == machine)
            {
                *existing_routes = routes;
                return;
            }
            inner.entries.push((machine, routes));
            if inner.entries.len() > CRASH_SUMMARY_INLINE_LIMIT {
                inner.rebuild_slots((CRASH_SUMMARY_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        if let Some(slots) = &inner.slots
            // Keep open-addressed load factor <= 70% using integer math to avoid division.
            && (inner.entries.len() + 1) * 10 > slots.len() * 7
        {
            inner.rebuild_slots(slots.len() * 2);
        }
        let slot_capacity = inner.slots.as_ref().expect("promoted slots exist").len();
        let mask = slot_capacity - 1;
        let mut slot_position = (hash_crash_summary_machine(machine) as usize) & mask;
        loop {
            match inner.slots.as_ref().expect("promoted slots exist")[slot_position] {
                Some(entry_index) if inner.entries[entry_index].0 == machine => {
                    inner.entries[entry_index].1 = routes;
                    return;
                }
                Some(_) => slot_position = (slot_position + 1) & mask,
                None => {
                    let entry_index = inner.entries.len();
                    inner.entries.push((machine, routes));
                    if let Some(slots) = inner.slots.as_mut().and_then(std::sync::Arc::get_mut) {
                        slots[slot_position] = Some(entry_index);
                    } else {
                        inner.rebuild_slots(slot_capacity);
                    }
                    return;
                }
            }
        }
    }

    fn rehome_compact(&mut self) {
        let Some(inner) = self.inner.as_deref_mut() else {
            return;
        };
        if inner.entries.is_empty() {
            self.inner = None;
            return;
        }
        rehome_vec(&mut inner.entries);
        for (_, routes) in &mut inner.entries {
            rehome_vec(routes);
            for route in routes.iter_mut() {
                rehome_vec(&mut route.alternatives);
            }
        }
        if let Some(slots) = &mut inner.slots {
            *slots = std::sync::Arc::from(slots.as_ref());
        }
    }
}

fn rehome_vec<T>(items: &mut Vec<T>) {
    if items.is_empty() {
        if items.capacity() != 0 {
            *items = Vec::new();
        }
        return;
    }
    let mut moved = Vec::with_capacity(items.len());
    moved.append(items);
    *items = moved;
}

#[derive(Debug, Clone, Default)]
pub struct MachineTables {
    /// Non-guaranteed ISA requirements carried by each lowered packed instruction.
    pub cpu_obligations: Vec<(
        OperationId,
        language_core::cpu_features::CpuFeature,
        language_core::cpu_features::CpuFeaturePolicy,
    )>,
    /// The entry retains the premises and guarantees that the mathematical
    /// signature reads from the body. A routed entry may have another contract.
    pub has_body_law_contract: bool,
    pub values: MachineValues,
    pub knowledge: MachineKnowledge,
    /// Propositions stored for knowledge rows, allocated by `push`. Terminal
    /// Psi stores contract propositions inline and has no separate table.
    pub propositions: MachinePropositions,
    pub places: PlaceRows,
    /// Maps each dense root `PlaceId` to its `ExactPlaceId` in O(1).
    pub roots: CheckingRows<PlaceId, ExactPlaceId>,
    pub obligations: CheckingRows<ObligationId, obligations::ObligationRow>,
    pub edges: CheckingRows<EdgeId, edges::EdgeRow>,
    pub invocations: CheckingRows<InvocationId, edges::InvocationRow>,
    pub collection_contracts:
        CheckingRows<CollectionContractId, contracts::CollectionOperationContract>,
    pub erased_field_terms: Vec<ErasedFieldTerm>,
    /// Literals whose omitted defaults initialize mutable storage; their
    /// default predicates remain due until that storage is consumed.
    pub mutable_omission_constructions: Vec<OperationId>,
    /// Maps each omitted-default literal to its direct assignment store.
    /// Copying a local holding such a literal is an ordinary use.
    pub mutable_omission_stores: Vec<(OperationId, OperationId)>,
    /// Synthesized zero initializers for fields of a mutable literal. Any
    /// unproved predicate stays on that field once construction completes.
    pub omitted_field_initializations: Vec<(
        OperationId,
        OperationId,
        semantic_vocabulary::StructuralFieldId,
    )>,
    /// Normal arm exits that end a local home even for copyable types needing
    /// no runtime cleanup. The checker fences pending initialization there.
    pub omission_scope_exits: Vec<(BlockId, PlaceId)>,
    /// Quotient class equalities in this machine's contracts and their relations.
    pub quotient_soundness: Vec<QuotientSoundness>,
    /// Callees named by operation in this machine's clauses, with return equations.
    pub applied_operations: Vec<AppliedOperation>,
    /// `ensures` positions this machine states over a closed member's call as
    /// written, each with the position of the same clause with the call
    /// unfolded to its body. A normal return proves the written clause by
    /// proving the unfolded one: a total, pure call denotes its body
    /// (domains.md, "Total, pure machines may appear as denotational terms
    /// inside propositions").
    pub restated_ensures: Vec<(u32, u32)>,
    /// Sibling implementation members and their extra `ensures` (`RealizedGuarantee`).
    pub realized_guarantees: Vec<RealizedGuarantee>,
    /// Index equalities required by same-family record transport
    /// (`wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport`).
    pub record_index_equalities: Vec<semantic_vocabulary::Proposition>,
    pub index_arguments: Option<std::sync::Arc<IndexArguments>>,
    /// Crash routes proved from the bodies of machines in this verification
    /// unit that are narrower than their authored ceilings:
    /// this machine's own, which its crash sites must stay within, and those
    /// of the machines it calls, which its call sites read in place of the
    /// callee's ceiling. effects.md, "Guarded crashes": "Only a body in the
    /// same fingerprinted verification unit may supply a local summary". The
    /// published contract keeps the authored ceiling.
    pub crash_summaries: CrashSummaryTable,
    /// Callee record binders a generic call forwards from this machine's own,
    /// by call site: `(site, callee binder, caller binder)`. A call's clauses
    /// read with the callee binder renamed to the caller's.
    pub forwarded_suppliers: Vec<(semantic_vocabulary::InvocationSite, (u32, u32), (u32, u32))>,
}

impl std::hash::Hash for MachineTables {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let Self {
            cpu_obligations,
            has_body_law_contract,
            values,
            knowledge,
            propositions,
            places,
            roots,
            obligations,
            edges,
            invocations,
            collection_contracts,
            erased_field_terms,
            mutable_omission_constructions,
            mutable_omission_stores,
            omitted_field_initializations,
            omission_scope_exits,
            quotient_soundness,
            applied_operations,
            restated_ensures,
            realized_guarantees,
            record_index_equalities,
            index_arguments,
            crash_summaries,
            forwarded_suppliers,
        } = self;
        cpu_obligations.len().hash(state);
        for (operation, feature, policy) in cpu_obligations {
            operation.hash(state);
            feature.hash(state);
            let policy_tag: u8 = match policy {
                language_core::cpu_features::CpuFeaturePolicy::Runtime => 0,
                language_core::cpu_features::CpuFeaturePolicy::Guaranteed => 1,
                language_core::cpu_features::CpuFeaturePolicy::Disabled => 2,
            };
            policy_tag.hash(state);
        }
        has_body_law_contract.hash(state);
        values.hash(state);
        knowledge.hash(state);
        propositions.hash(state);
        places.hash(state);
        roots.hash(state);
        obligations.hash(state);
        edges.hash(state);
        invocations.hash(state);
        collection_contracts.hash(state);
        erased_field_terms.hash(state);
        mutable_omission_constructions.hash(state);
        mutable_omission_stores.hash(state);
        omitted_field_initializations.hash(state);
        omission_scope_exits.hash(state);
        quotient_soundness.hash(state);
        applied_operations.hash(state);
        restated_ensures.hash(state);
        realized_guarantees.hash(state);
        record_index_equalities.hash(state);
        index_arguments.hash(state);
        crash_summaries.hash(state);
        forwarded_suppliers.hash(state);
    }
}

impl MachineTables {
    /// The crash routes this machine's checks read for `machine`: its local
    /// summary when one was proved, otherwise `published`.
    pub fn crash_routes<'a>(
        &'a self,
        machine: semantic_vocabulary::MachineId,
        published: &'a [terminal_psi::CrashRouteBucket],
    ) -> &'a [terminal_psi::CrashRouteBucket] {
        self.crash_summaries.get(machine).unwrap_or(published)
    }

    /// Records `routes` as the local crash summary of `machine`.
    #[cfg(test)]
    pub fn summarize_crashes(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        routes: Vec<terminal_psi::CrashRouteBucket>,
    ) {
        self.crash_summaries.upsert(machine, routes);
    }

    /// Reclaims excess backing-vector capacity across uniquely owned tables.
    pub fn compact_storage(&mut self) {
        fn trim_vec<T>(items: &mut Vec<T>) {
            let count = items.len();
            let capacity = items.capacity();
            if capacity > count && (capacity >= 8 || count == 0) {
                items.shrink_to_fit();
            }
        }
        self.values.compact();
        self.places.compact();
        self.roots.compact();
        self.obligations.compact();
        self.edges.compact();
        self.invocations.compact();
        self.collection_contracts.compact();
        trim_vec(&mut self.cpu_obligations);
        trim_vec(&mut self.erased_field_terms);
        trim_vec(&mut self.mutable_omission_constructions);
        trim_vec(&mut self.mutable_omission_stores);
        trim_vec(&mut self.omitted_field_initializations);
        trim_vec(&mut self.omission_scope_exits);
        trim_vec(&mut self.quotient_soundness);
        trim_vec(&mut self.applied_operations);
        trim_vec(&mut self.restated_ensures);
        trim_vec(&mut self.realized_guarantees);
        trim_vec(&mut self.record_index_equalities);
        trim_vec(&mut self.forwarded_suppliers);
    }

    /// Releases all heap-backed storage for this machine once Stage 06 has
    /// finished checking it, restoring zero-alloc default shells.
    /// Compresses and clears cold columns (`places`, `roots`,
    /// `crash_summaries`, `omission_scope_exits`, `restated_ensures`,
    /// `cpu_obligations`) that optimization and Pass-2 pure reuse never read.
    pub fn extract_cold_tables(&mut self) -> Option<ColdMachineTablesBlob> {
        cold_codec::extract_cold_tables(self)
    }

    /// Restores cold columns previously extracted by [`Self::extract_cold_tables`].
    pub fn restore_cold_tables(
        &mut self,
        blob: &ColdMachineTablesBlob,
    ) -> Result<(), ColdCodecError> {
        cold_codec::restore_cold_tables(self, blob)
    }

    pub fn clear_storage(&mut self) {
        let has_body_law_contract = self.has_body_law_contract;
        *self = Self {
            has_body_law_contract,
            ..Self::default()
        };
    }

    fn is_core_packed(&self) -> bool {
        self.places.is_packed()
            && self.values.is_packed()
            && self.knowledge.is_packed()
            && self.propositions.is_packed()
            && self.roots.is_packed()
            && self.obligations.is_packed()
            && self.edges.is_packed()
            && self.invocations.is_packed()
            && self.collection_contracts.is_packed()
    }

    fn rehome_auxiliary_vecs(&mut self) {
        self.crash_summaries.rehome_compact();
        rehome_vec(&mut self.cpu_obligations);
        rehome_vec(&mut self.erased_field_terms);
        rehome_vec(&mut self.mutable_omission_constructions);
        rehome_vec(&mut self.mutable_omission_stores);
        rehome_vec(&mut self.omitted_field_initializations);
        rehome_vec(&mut self.omission_scope_exits);
        rehome_vec(&mut self.quotient_soundness);
        rehome_vec(&mut self.applied_operations);
        rehome_vec(&mut self.restated_ensures);
        rehome_vec(&mut self.realized_guarantees);
        rehome_vec(&mut self.record_index_equalities);
        rehome_vec(&mut self.forwarded_suppliers);
    }
}

/// One checked mathematical-evidence field citation in a record or
/// operation-record literal (`wiki/spec/proofs/mathematical_bindings.md`,
/// "Logical hypotheses and machine use"). Stage 06 verifies that `cited` is a
/// pure logical machine whose contract establishes `expected` for every
/// admitted input without unaccounted premises.
#[derive(Debug, Clone)]
pub struct EvidenceFieldCitation {
    pub owner: MachineId,
    pub field_name: Box<str>,
    pub expected: terminal_psi::TheoremContract,
    pub cited: MachineId,
    pub source_span: Option<source_text::SourceSpan>,
}

/// The module: one `MachineTables` per machine.
#[derive(Debug, Clone, Default)]
pub struct CheckTables {
    pub machines: IdTable<MachineId, MachineTables>,
    pub evidence_field_citations: Vec<EvidenceFieldCitation>,
}

impl CheckTables {
    pub fn compact_storage(&mut self) {
        let machine_count = self.machines.len();
        let cap = self.machines.capacity();
        if cap >= 16 && cap > machine_count + machine_count / 8 {
            self.machines.shrink_to_fit();
        }
        for (_, machine) in self.machines.iter_mut() {
            machine.compact_storage();
        }
    }

    /// Releases per-machine heap storage for a verified wave of machines so
    /// Stage 06 can shed checking tables incrementally without dropping the
    /// `IdTable` slot map.
    pub fn release_machine_wave(&mut self, machines: &[MachineId]) {
        for &machine in machines {
            if let Some(tables) = self.machines.get_mut(machine) {
                tables.clear_storage();
            }
        }
    }

    /// Wave-packs the checking-table columns that stay read-only across Stage 05b
    /// (`places`, `roots`, `invocations`, `collection_contracts`, plus any already
    /// populated `knowledge` / `propositions`) right inside Stage 05a so Stage
    /// 05a/05b never stack hundreds of thousands of unpacked per-machine vecs,
    /// while leaving `obligations`, `edges`, and `values` mutable until `pack_for_checking`.
    pub fn pack_stage05a_immutable_wave(wave: &mut [MachineTables]) {
        if wave.is_empty() {
            return;
        }
        let mut shared_places = arena::FlatFnvMap::default();
        PlaceRows::pack_wave(wave, &mut shared_places);
        CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.roots));
        if !wave.iter().all(|machine| machine.invocations.is_packed()) {
            terminal_psi::pack_slab_ranges(
                wave.iter_mut()
                    .flat_map(|machine| machine.invocations.values_mut())
                    .map(|invocation| &mut invocation.actuals),
            );
            terminal_psi::pack_slab_ranges(
                wave.iter_mut()
                    .flat_map(|machine| machine.invocations.values_mut())
                    .map(|invocation| &mut invocation.requirements),
            );
            CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.invocations));
        }
        CheckingRows::pack_wave(
            wave.iter_mut()
                .map(|machine| &mut machine.collection_contracts),
        );
        MachineKnowledge::pack_wave(wave);
        MachinePropositions::pack_wave(wave.iter_mut().map(|machine| &mut machine.propositions));
    }

    /// True when every machine's core checking rows are already wave-packed.
    pub fn is_packed_for_checking(&self) -> bool {
        self.machines.values().all(MachineTables::is_core_packed)
    }

    /// Wave-packs `PlaceRows`, `MachineValues`, `MachineKnowledge`,
    /// `MachinePropositions`, and `CheckingRows` slabs onto clean pages so
    /// Stage 05 worker pages can be purged before Stage 06 checking begins.
    /// Already wave-packed tables and waves are skipped in O(1).
    pub fn pack_for_checking(&mut self) {
        const PARALLEL_PACK_CHUNK: usize = 256;
        if self.is_packed_for_checking()
            && self.machines.capacity() == self.machines.len()
            && self.evidence_field_citations.capacity() == self.evidence_field_citations.len()
        {
            return;
        }
        if self.machines.capacity() != self.machines.len() {
            self.machines.rehome_exact();
        }
        if self.evidence_field_citations.capacity() != self.evidence_field_citations.len() {
            rehome_vec(&mut self.evidence_field_citations);
        }

        let machines = self.machines.values_mut();
        let parallel = machines.len() > PARALLEL_PACK_CHUNK && worker_budget::current_workers() > 1;
        let pack_chunk = |wave: &mut [MachineTables]| {
            let mut shared_places = arena::FlatFnvMap::default();
            let mut value_state = machine_values::MachineValueRehomeState::default();
            Self::pack_checking_wave(wave, &mut shared_places, &mut value_state);
        };
        if parallel {
            use worker_budget::prelude::*;
            machines
                .par_chunks_mut(PARALLEL_PACK_CHUNK)
                .for_each(pack_chunk);
        } else {
            let mut shared_places = arena::FlatFnvMap::default();
            let mut value_state = machine_values::MachineValueRehomeState::default();
            for wave in machines.chunks_mut(PARALLEL_PACK_CHUNK) {
                Self::pack_checking_wave(wave, &mut shared_places, &mut value_state);
            }
        }
    }

    /// Like [`Self::pack_for_checking`], invoking `on_wave` after each wave so
    /// callers can purge freed thread-local allocator pages incrementally.
    pub fn pack_for_checking_with_wave_hook(&mut self, mut on_wave: impl FnMut(usize)) {
        const PLACE_PACK_WAVE: usize = 512;
        if self.is_packed_for_checking()
            && self.machines.capacity() == self.machines.len()
            && self.evidence_field_citations.capacity() == self.evidence_field_citations.len()
        {
            return;
        }
        if self.machines.capacity() != self.machines.len() {
            self.machines.rehome_exact();
        }
        if self.evidence_field_citations.capacity() != self.evidence_field_citations.len() {
            rehome_vec(&mut self.evidence_field_citations);
        }

        let mut shared_places = arena::FlatFnvMap::default();
        let mut value_state = machine_values::MachineValueRehomeState::default();

        for (wave_index, wave) in self
            .machines
            .values_mut()
            .chunks_mut(PLACE_PACK_WAVE)
            .enumerate()
        {
            if Self::pack_checking_wave(wave, &mut shared_places, &mut value_state) {
                on_wave(wave_index);
            }
        }
    }

    fn pack_checking_wave(
        wave: &mut [MachineTables],
        shared_places: &mut arena::FlatFnvMap<(u64, u64), PlaceRows>,
        value_state: &mut machine_values::MachineValueRehomeState,
    ) -> bool {
        if wave.iter().all(MachineTables::is_core_packed) {
            return false;
        }
        PlaceRows::pack_wave(wave, shared_places);
        CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.roots));
        CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.obligations));
        if !wave.iter().all(|machine| machine.edges.is_packed()) {
            terminal_psi::pack_slab_ranges(
                wave.iter_mut()
                    .flat_map(|machine| machine.edges.values_mut())
                    .map(|edge| &mut edge.dispositions),
            );
            CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.edges));
        }
        if !wave.iter().all(|machine| machine.invocations.is_packed()) {
            terminal_psi::pack_slab_ranges(
                wave.iter_mut()
                    .flat_map(|machine| machine.invocations.values_mut())
                    .map(|invocation| &mut invocation.actuals),
            );
            terminal_psi::pack_slab_ranges(
                wave.iter_mut()
                    .flat_map(|machine| machine.invocations.values_mut())
                    .map(|invocation| &mut invocation.requirements),
            );
            CheckingRows::pack_wave(wave.iter_mut().map(|machine| &mut machine.invocations));
        }
        CheckingRows::pack_wave(
            wave.iter_mut()
                .map(|machine| &mut machine.collection_contracts),
        );
        MachineValues::pack_wave(wave, value_state);
        MachineKnowledge::pack_wave(wave);
        MachinePropositions::pack_wave(wave.iter_mut().map(|machine| &mut machine.propositions));
        for machine in wave.iter_mut() {
            machine.rehome_auxiliary_vecs();
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pushed_identities_are_dense_from_one() {
        let mut table: IdTable<KnowledgeId, char> = IdTable::default();
        let first = table.push('a');
        let second = table.push('b');
        assert_eq!((first.get(), second.get()), (1, 2));
        assert_eq!(table.get(second), Some(&'b'));
    }

    #[test]
    fn an_identity_past_the_end_is_refused() {
        let machine = MachineId::new(1).unwrap();
        let mut small: IdTable<ExactPlaceId, ()> = IdTable::default();
        let mut large: IdTable<ExactPlaceId, ()> = IdTable::default();
        small.push(());
        large.push(());
        let foreign = large.push(());
        let refusal = row(&small, foreign, machine, Construct::Place(foreign)).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.site.in_machine().unwrap().1,
            Construct::Place(foreign)
        );
    }

    #[test]
    fn summarize_crashes_preserves_sorted_order_across_tail_and_middle_updates() {
        let mut tables = MachineTables::default();
        let m = |raw| MachineId::new(raw).unwrap();
        let trap = terminal_psi::CrashRouteBucket {
            cause: semantic_vocabulary::CrashCause::Trap,
            alternatives: Vec::new(),
        };
        let abort = terminal_psi::CrashRouteBucket {
            cause: semantic_vocabulary::CrashCause::Abort,
            alternatives: Vec::new(),
        };
        tables.summarize_crashes(m(2), vec![trap.clone()]);
        tables.summarize_crashes(m(5), vec![trap.clone(), abort.clone()]);
        tables.summarize_crashes(m(5), vec![abort.clone()]);
        tables.summarize_crashes(m(3), vec![]);
        assert_eq!(tables.crash_summaries.len(), 3);
        assert_eq!(
            tables.crash_routes(m(2), std::slice::from_ref(&abort)),
            std::slice::from_ref(&trap)
        );
        assert_eq!(tables.crash_routes(m(3), std::slice::from_ref(&abort)), &[]);
        assert_eq!(
            tables.crash_routes(m(5), std::slice::from_ref(&trap)),
            std::slice::from_ref(&abort)
        );
        assert_eq!(
            tables.crash_routes(m(9), std::slice::from_ref(&trap)),
            std::slice::from_ref(&trap)
        );

        // Promote past inline threshold with reverse-order inserts and updates.
        for raw in (10..=36u64).rev() {
            tables.summarize_crashes(m(raw), vec![trap.clone()]);
        }
        assert!(
            tables
                .crash_summaries
                .inner
                .as_ref()
                .is_some_and(|inner| inner.slots.is_some())
        );
        assert_eq!(tables.crash_summaries.len(), 30);
        tables.summarize_crashes(m(20), vec![abort.clone()]);
        assert_eq!(tables.crash_summaries.len(), 30);
        assert_eq!(
            tables.crash_routes(m(20), std::slice::from_ref(&trap)),
            std::slice::from_ref(&abort)
        );
        assert_eq!(
            tables.crash_routes(m(99), std::slice::from_ref(&trap)),
            std::slice::from_ref(&trap)
        );
    }

    #[test]
    fn pack_for_checking_parallel_matches_single_worker_across_waves() {
        let mut baseline = CheckTables::default();
        for index in 0..600u64 {
            let mut machine = MachineTables::default();
            let block = semantic_vocabulary::BlockId::new(1).unwrap();
            let op = semantic_vocabulary::OperationId::new(index + 1).unwrap();
            let value = semantic_vocabulary::ValueId::new(1).unwrap();
            let obligation = machine.obligations.push(crate::obligations::ObligationRow {
                kind: crate::obligations::ObligationKind::IntegerWidthPositive { parameter: value },
                created_at: crate::ProgramPoint::BlockEntry(block),
            });
            machine.invocations.push(crate::edges::InvocationRow {
                site: semantic_vocabulary::InvocationSite::Operation(op),
                callee: crate::edges::Callee::Declared(
                    semantic_vocabulary::TargetMachineCallable::Machine(MachineId::new(1).unwrap()),
                ),
                required_contract: None,
                actuals: vec![crate::edges::Actual::Value(value)].into(),
                requirements: vec![obligation].into(),
            });
            let _ = baseline.machines.push(machine);
        }
        let mut parallel = baseline.clone();

        worker_budget::ExecutionBudget::with_workers(1)
            .expect("single worker budget")
            .run(|| baseline.pack_for_checking());
        worker_budget::ExecutionBudget::with_workers(16)
            .expect("sixteen worker budget")
            .run(|| parallel.pack_for_checking());

        assert_eq!(baseline.machines.len(), 600);
        assert_eq!(parallel.machines.len(), 600);
        for (left, right) in baseline.machines.iter().zip(parallel.machines.iter()) {
            assert_eq!(left.0, right.0);
            assert_eq!(left.1.obligations.len(), right.1.obligations.len());
            assert_eq!(left.1.invocations.len(), right.1.invocations.len());
            for (l_inv, r_inv) in left.1.invocations.iter().zip(right.1.invocations.iter()) {
                assert_eq!(l_inv, r_inv);
            }
        }
    }

    #[test]
    fn stage05a_immutable_wave_skips_repacking_places_and_release_wave_clears_storage() {
        use std::hash::BuildHasher;
        let mut tables = CheckTables::default();
        let mut ids = Vec::new();
        for index in 0..8u64 {
            let mut machine = MachineTables::default();
            machine.places.push(crate::bindings::PlaceRow {
                origin: crate::bindings::PlaceOrigin::Root(
                    semantic_vocabulary::PlaceId::new(index + 1).unwrap(),
                ),
                children: crate::bindings::Children::Empty,
            });
            machine.values.push(crate::values::ValueRow {
                scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                origin: crate::values::ValueOrigin::MachineParameter {
                    position: index as u32,
                },
                rigid: None,
            });
            let prop = machine
                .propositions
                .intern(semantic_vocabulary::Proposition::Truth);
            machine.propositions.share_body();
            machine.knowledge.push(crate::values::KnowledgeRow {
                proposition: prop,
                available_from: crate::ProgramPoint::BlockEntry(
                    semantic_vocabulary::BlockId::new(1).unwrap(),
                ),
                justification: crate::values::Justification::EntryRequirement { clause: 0 },
                premises: Vec::new(),
            });
            machine.obligations.push(crate::obligations::ObligationRow {
                kind: crate::obligations::ObligationKind::IntegerWidthPositive {
                    parameter: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                created_at: crate::ProgramPoint::BlockEntry(
                    semantic_vocabulary::BlockId::new(1).unwrap(),
                ),
            });
            ids.push(tables.machines.push(machine));
        }

        let hashes_before: Vec<u64> = tables
            .machines
            .values()
            .map(|machine| arena::BuildIndexHasher.hash_one(machine))
            .collect();

        // Seal immutable columns in Stage 05a.
        CheckTables::pack_stage05a_immutable_wave(tables.machines.values_mut());
        assert!(tables.machines.values().all(|m| m.places.is_packed()));
        assert!(tables.machines.values().all(|m| m.knowledge.is_packed()));
        assert!(tables.machines.values().all(|m| m.propositions.is_packed()));
        let places_snapshot = tables.machines.get(ids[0]).unwrap().places.clone();

        // Final `pack_for_checking` seals remaining columns without copying `places`.
        tables.pack_for_checking();
        assert!(tables.is_packed_for_checking());
        assert!(
            tables
                .machines
                .get(ids[0])
                .unwrap()
                .places
                .shares_storage(&places_snapshot)
        );
        for (machine, expected_hash) in tables.machines.values().zip(hashes_before) {
            assert_eq!(arena::BuildIndexHasher.hash_one(machine), expected_hash);
        }

        // Repeat `pack_for_checking` is a fast no-op.
        tables.pack_for_checking();
        assert!(
            tables
                .machines
                .get(ids[0])
                .unwrap()
                .places
                .shares_storage(&places_snapshot)
        );

        // Incremental wave release resets storage cleanly without breaking table IDs.
        tables.release_machine_wave(&ids[..4]);
        for &id in &ids[..4] {
            let released = tables.machines.get(id).unwrap();
            assert!(released.places.is_empty());
            assert!(released.values.is_empty());
            assert!(released.knowledge.is_empty());
            assert!(released.propositions.is_empty());
            assert!(released.obligations.is_empty());
        }
        assert!(!tables.machines.get(ids[4]).unwrap().places.is_empty());
    }
}
