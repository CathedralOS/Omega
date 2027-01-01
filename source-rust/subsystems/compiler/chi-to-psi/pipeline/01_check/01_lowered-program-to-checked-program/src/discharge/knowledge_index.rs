// Dominating-knowledge indexing, cone narrowing, proof-evidence search, and
// direct premise lookup for Stage 06 discharge.
//
// Directory map (`knowledge_index/`):
// - `knowledge_index.rs`: shared index/scratch/pool/premise structs, `definition`, and unit tests.
// - `build.rs`: `SharedKnowledgeIndex` construction, dominance counting, and hypothesis materialization.
// - `narrowing.rs`: `KnowledgeIndex` incremental updates, pooling, cone narrowing, and `connected`.
// - `search_evidence.rs`: proof-evidence search dispatch, counterexamples, and observation axioms.
// - `direct_proof.rs`: direct premise lookup, `DirectPremiseIndex`, and symmetric equality proofs.

use arena::NumericId;
use std::hash::BuildHasher;
// Indexes dominating knowledge rows for fast variable-component and cone-of-influence narrowing, and runs proof evidence search.

use super::goals::concrete;
use super::refusal;
use super::substitution::knowledge_proposition;
use super::verification::Hypotheses;
use crate::ProofSearchActivity;
use crate::control_flow::graph::Graph;
use crate::proofs::{known, prove};
use proof_admission::{
    PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
    decide_primitive,
};
use prove::PropositionSlice;
use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext,
    ScalarTerm, ValueId,
};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};

#[derive(Clone, Copy)]
pub(in crate::discharge) enum DirectMatchKind {
    Exact,
    Symmetric,
    Weakened,
}

#[derive(Clone, Copy)]
pub(in crate::discharge) struct DirectDominatingMatch {
    pub(in crate::discharge) row_idx: u32,
    pub(in crate::discharge) is_axiom: bool,
    pub(in crate::discharge) kind: DirectMatchKind,
    pub(in crate::discharge) path_len: u8,
    pub(in crate::discharge) path: [u16; 6],
}

fn filter_invalidated_cpu_supports(
    shared: &SharedKnowledgeIndex,
    graph: &Graph,
    used_block: BlockId,
    used_pos: usize,
    rows: &mut Vec<u32>,
) {
    if !graph.has_vector_control_writes() {
        return;
    }
    rows.retain(|&row_idx| {
        let row = &shared.rows[row_idx as usize];
        let mentions_cpu = row.flags & ROW_FLAG_CPU_SUPPORTS != 0;
        !mentions_cpu
            || !graph.vector_control_write_between(row.available_from, used_block, used_pos)
    });
}

/// Whether a knowledge row defines a value the way an operation's equation
/// does. A callee guarantee `result == expression` over the call's own
/// result is such a definition: two calls with that guarantee and the same
/// arguments return equal values, and a bound on one expression is a bound
/// on every value it defines. The expression must not name the result, and a
/// guarantee that the result is another value stays an ordinary equality.
/// The optional result is the unique defined value used for cone narrowing.
/// An operation remains an axiom even if it has no unique result.
pub(super) fn definition(
    tables: &MachineTables,
    row: &terminal_check_tables::values::KnowledgeRow,
    values: &[ValueId],
) -> (bool, Option<ValueId>) {
    match row.justification {
        Justification::OperationSemantics(operation_id) => {
            let mut defined = None;
            for &value in values {
                if matches!(
                    tables.values.get(value).map(|entry| entry.origin),
                    Some(terminal_check_tables::values::ValueOrigin::Operation(origin))
                        if origin == operation_id
                ) {
                    match defined {
                        None => defined = Some(value),
                        Some(prev) if prev == value => {}
                        Some(_) => return (true, None),
                    }
                }
            }
            (true, defined)
        }
        Justification::CalleeGuarantee { invocation, .. } => {
            let Some(id) = tables.propositions.defined_value(row.proposition) else {
                return (false, None);
            };
            if matches!(
                (
                    tables.invocations.get(invocation).map(|entry| entry.site),
                    tables.values.get(id).map(|value| value.origin),
                ),
                (
                    Some(semantic_vocabulary::InvocationSite::Operation(call_operation)),
                    Some(terminal_check_tables::values::ValueOrigin::Operation(origin)),
                ) if origin == call_operation
            ) {
                (true, Some(id))
            } else {
                (false, None)
            }
        }
        Justification::EntryRequirement { .. }
        | Justification::FormalType
        | Justification::TheoremGuarantee { .. }
        | Justification::CallCongruence { .. }
        | Justification::RealizationGuarantee { .. }
        | Justification::BranchCondition { .. }
        | Justification::DispatchBinding { .. }
        | Justification::ExcludedDispatchCase { .. }
        | Justification::BlockInvariant { .. }
        | Justification::Derived { .. } => (false, None),
    }
}

/// A choice defines a parameter only if every input valuation admits an arm.
fn join_definition(
    graph: &Graph,
    tables: &MachineTables,
    row: &terminal_check_tables::values::KnowledgeRow,
) -> Option<ValueId> {
    let Justification::BlockInvariant { block } = row.justification else {
        return None;
    };
    if row.available_from != ProgramPoint::BlockEntry(block) || graph.in_cycle(block).ok()? {
        return None;
    }
    let facts = &tables.propositions;
    let terminal_check_tables::FactView::Disjunction(arms) = facts.view(row.proposition)? else {
        return None;
    };
    let (first, rest) = arms.split_first()?;

    let owns_parameter = |value| {
        matches!(
            tables.values.get(value).map(|entry| entry.origin),
            Some(terminal_check_tables::values::ValueOrigin::BlockParameter { block: owner, .. }) if owner == block
        )
    };
    let (inputs, complete) = facts.value_inputs(row.proposition)?;
    if !complete {
        return None;
    }
    let mut targets = inputs
        .iter()
        .copied()
        .filter(|&value| owns_parameter(value));
    let parameter = targets.next()?;
    if targets.next().is_some() {
        return None;
    }
    let assigns = |part| facts.equal_lhs_value_not_in_rhs(part) == Some(parameter);
    if assigns(*first) {
        return rest.iter().copied().all(assigns).then_some(parameter);
    }
    use terminal_check_tables::{FactView, ScalarTermView};
    // Permit repeated facts and reflexive value equalities. A second distinct
    // assignment or guard could restrict the inputs even on the selected arm.
    let guarded = |arm| {
        let mut assignment = None;
        let mut guard = None;
        for &part in facts.view(arm)?.conjunction()? {
            let view = facts.view(part)?;
            if matches!(view, FactView::Truth)
                || matches!(view, FactView::Equal(left, right) if left == right
                    && matches!(facts.scalar_view(left)?, ScalarTermView::Value(_,
                        semantic_vocabulary::ScalarType::UnsizedBoolean | semantic_vocabulary::ScalarType::BooleanBits(_) | semantic_vocabulary::ScalarType::Integer(_))))
            {
                continue;
            }
            let slot = if assigns(part) {
                &mut assignment
            } else {
                &mut guard
            };
            if slot.replace(part).is_some_and(|previous| previous != part) {
                return None;
            }
        }
        Some((assignment?, guard?))
    };
    let (_, first_guard) = guarded(*first)?;
    if let FactView::Case { subject_row, .. } = facts.view(first_guard)? {
        let Proposition::StructuralCaseMembership { subject, .. } = &facts.get(first_guard)? else {
            return None;
        };
        if !subject.path().is_empty()
            || !matches!(
                tables.values.get(parameter)?.scalar_type,
                semantic_vocabulary::ScalarType::UnsizedBoolean
                    | semantic_vocabulary::ScalarType::BooleanBits(_)
            )
        {
            return None;
        }
        let root = *tables.roots.get(subject.root())?;
        // Storage::case_name_premises checks each boundary against the sum
        // declaration. Never infer the domain from the observed arms.
        let mut cases = Vec::with_capacity(arms.len());
        for &arm in arms {
            let (assignment, guard) = guarded(arm)?;
            let FactView::Case {
                subject_row: other,
                case,
            } = facts.view(guard)?
            else {
                return None;
            };
            let (_, rhs) = facts.view(assignment)?.equality()?;
            if other != subject_row
                || !matches!(facts.scalar_view(rhs)?, ScalarTermView::Boolean(_))
            {
                return None;
            }
            cases.push(case);
        }
        cases.sort_unstable();
        if cases.windows(2).any(|pair| pair[0] == pair[1]) {
            return None;
        }
        // Entry case names are validated in (place, boundary, case) order.
        let declared = tables.values.iter().filter_map(|(_, value)| {
            if let terminal_check_tables::values::ValueOrigin::StorageCase {
                place,
                case,
                after: None,
            } = value.origin
                && place == root
            {
                return Some(case);
            }
            None
        });
        return declared.eq(cases).then_some(parameter);
    }
    let boolean_guard = |guard| {
        let (subject, literal) = facts.view(guard)?.equality()?;
        let ScalarTermView::Value(
            value,
            semantic_vocabulary::ScalarType::UnsizedBoolean
            | semantic_vocabulary::ScalarType::BooleanBits(_),
        ) = facts.scalar_view(subject)?
        else {
            return None;
        };
        let ScalarTermView::Boolean(polarity) = facts.scalar_view(literal)? else {
            return None;
        };
        (value != parameter && tables.values.get(value)?.scalar_type.is_boolean())
            .then_some((value, polarity))
    };
    let &[other] = rest else { return None };
    let (value, polarity) = boolean_guard(first_guard)?;
    (boolean_guard(guarded(other)?.1)? == (value, !polarity)).then_some(parameter)
}

pub(crate) enum NarrowedKnowledge<Assumption = Proposition, Axiom = Proposition> {
    Narrowed(Hypotheses<Assumption, Axiom>),
    All(Hypotheses<Assumption, Axiom>),
}

#[derive(Clone, Copy)]
pub(in crate::discharge) struct BlockKnowledgeRow {
    pub(in crate::discharge) position: usize,
    pub(in crate::discharge) row_idx: u32,
}

#[derive(Clone, Copy)]
enum RowLocation {
    Block {
        block: semantic_vocabulary::BlockId,
        position: usize,
    },
    EdgeDominated {
        target: semantic_vocabulary::BlockId,
    },
    ExactEdge,
    Cleanup,
}

#[derive(Clone, Copy)]
struct ValueRowRef {
    traversal_start: usize,
    position: usize,
    row_idx: u32,
}

const ROW_FLAG_CPU_SUPPORTS: u8 = 1 << 0;
const ROW_FLAG_IS_AXIOM: u8 = 1 << 1;
const ROW_FLAG_IS_INCOMPLETE: u8 = 1 << 2;

#[derive(Default)]
struct RowLink {
    row: u32,
    next: arena::Handle<RowLink>,
}

struct IndexedRow {
    defined: u32,
    next_in_block: u32,
    id: KnowledgeId,
    fact: terminal_check_tables::PropId,
    available_from: ProgramPoint,
    location: RowLocation,
    val_range: (u32, u32),
    case_range: (u32, u32),
    flags: u8,
    // Lazily cached nonzero hash of `proposition` (0 = uncomputed).
    prop_hash: std::sync::atomic::AtomicU64,
}

impl IndexedRow {
    #[inline]
    fn is_axiom(&self) -> bool {
        self.flags & ROW_FLAG_IS_AXIOM != 0
    }

    #[inline]
    fn is_incomplete(&self) -> bool {
        self.flags & ROW_FLAG_IS_INCOMPLETE != 0
    }
}

#[derive(Clone, Copy)]
struct IndexedBlock {
    first_extra: u32,
    last_extra: u32,
    block_rows: (u32, u32),
    edge_target_rows: (u32, u32),
    strict_dom_block_count: usize,
    strict_dom_edge_count: usize,
}

#[derive(Clone, Copy)]
struct IndexedValue {
    constrained: bool,
    extra: arena::Handle<RowLink>,
    id: ValueId,
    direct_rows: (u32, u32),
    cone_rows: (u32, u32),
}

#[derive(Clone, Copy)]
struct IndexedCaseSubject {
    extra: arena::Handle<RowLink>,
    subject_row: u32,
    direct_rows: (u32, u32),
}

/// Assumptions and axioms point into the current wave's immutable knowledge index.
pub(crate) type BorrowedHypotheses<'a> = Hypotheses<&'a Proposition, &'a Proposition>;
pub(crate) type BorrowedNarrowedKnowledge<'a> = NarrowedKnowledge<&'a Proposition, &'a Proposition>;

// Reserve only a page directory for the PropId domain. Proof search may
// never inspect a given subformula, or even any predicate in this machine.
#[derive(Default)]
struct ExpandedFacts {
    pages: Vec<std::sync::OnceLock<Vec<std::sync::OnceLock<Proposition>>>>,
}

impl ExpandedFacts {
    const PAGE_LEN: usize = 4096 / std::mem::size_of::<std::sync::OnceLock<Proposition>>();

    fn include(&mut self, fact: terminal_check_tables::PropId) {
        let pages = fact.offset() / Self::PAGE_LEN + 1;
        if pages > self.pages.len() {
            self.pages.resize_with(pages, std::sync::OnceLock::new);
        }
    }

    fn resolve(&self, tables: &MachineTables, fact: terminal_check_tables::PropId) -> &Proposition {
        let page = self.pages[fact.offset() / Self::PAGE_LEN].get_or_init(|| {
            (0..Self::PAGE_LEN)
                .map(|_| std::sync::OnceLock::new())
                .collect()
        });
        page[fact.offset() % Self::PAGE_LEN].get_or_init(|| {
            tables
                .propositions
                .get(fact)
                .expect("validated proposition")
        })
    }
}

/// Cached dominator-tree CSR children and roots computed lazily once per
/// `SharedKnowledgeIndex` for `verify_trail` walks.
pub(in crate::discharge) struct DominatorTreeCsr {
    pub(in crate::discharge) offsets: Box<[u32]>,
    pub(in crate::discharge) children: Box<[u32]>,
    pub(in crate::discharge) roots: Box<[u32]>,
}

/// Immutable per-machine knowledge index built once per wave or discharge pass
/// and shared by workers with independent narrowing scratch.
pub(crate) struct SharedKnowledgeIndex {
    rows: Vec<IndexedRow>,
    trail: terminal_semantics::control_graph::DominatorTrail,
    // Lazily cached dominator-tree CSR children reused across join waves and
    // obligation trail passes without rebuilding per call.
    dom_tree_csr: std::sync::OnceLock<DominatorTreeCsr>,
    // Only proof rules that read a predicate need its vocabulary form.
    // Duplicate rows share one expansion, but retain distinct origins.
    expanded: ExpandedFacts,
    bad_rows: Vec<(KnowledgeId, ProgramPoint)>,
    blocks: Vec<IndexedBlock>,
    block_rows: Vec<BlockKnowledgeRow>,
    edge_target_rows: Vec<u32>,
    exact_edge_rows: Vec<(semantic_vocabulary::EdgeId, u32)>,
    cleanup_rows: Vec<u32>,
    has_edge_or_cleanup_rows: bool,
    values: Vec<IndexedValue>,
    val_dense: Vec<u32>,
    val_rows: Vec<ValueRowRef>,
    cone_val_rows: Vec<ValueRowRef>,
    has_cone_rows: bool,
    row_vals: Vec<u32>,
    case_subjects: Vec<IndexedCaseSubject>,
    case_dense: Vec<u32>,
    case_rows: Vec<ValueRowRef>,
    row_cases: Vec<u32>,
    always_kept: Vec<u32>,
    extra_rows: Vec<u32>,
    links: arena::Arena<RowLink>,
    has_incomplete_rows: bool,
}

pub(crate) struct KnowledgeIndex {
    shared: std::sync::Arc<SharedKnowledgeIndex>,
    scratch: NarrowingScratch,
    goal_vals: Vec<ValueId>, // Reusable scratch buffer for ValueIds extracted from the goal.
    goal_cases: Vec<u32>, // Reusable scratch buffer for StructuralCaseSubject row IDs extracted from the goal.
}

/// Walk state of one narrowing query, reused by the next one.
struct NarrowingScratch {
    reached_values: arena::EpochMarks, // Dense value ids connected to the query so far.
    reached_cases: arena::EpochMarks,  // Dense case-subject ids connected to the query so far.
    considered_rows: arena::EpochMarks, // Rows tested for dominance, whether or not they were kept.
    kept_marks: arena::EpochMarks,     // Membership form of `kept_rows`.
    pending_values: Vec<u32>,          // Reached values whose rows are still unread.
    pending_cases: Vec<u32>,           // Reached case subjects whose rows are still unread.
    kept_rows: Vec<u32>,               // Dominating row indices, sorted once the walk ends.
}

impl NarrowingScratch {
    fn new() -> Self {
        Self {
            reached_values: arena::EpochMarks::new(0),
            reached_cases: arena::EpochMarks::new(0),
            considered_rows: arena::EpochMarks::new(0),
            kept_marks: arena::EpochMarks::new(0),
            pending_values: Vec::new(),
            pending_cases: Vec::new(),
            kept_rows: Vec::new(),
        }
    }

    /// Starts a query. Rows appended since the last one get slots here.
    fn begin(&mut self, value_count: usize, case_count: usize, row_count: usize) {
        self.reached_values.clear_and_resize(value_count);
        self.reached_cases.clear_and_resize(case_count);
        self.considered_rows.clear_and_resize(row_count);
        self.kept_marks.clear_and_resize(row_count);
        self.pending_values.clear();
        self.pending_cases.clear();
        self.kept_rows.clear();
    }

    #[inline]
    fn reach_values(&mut self, values: &[u32]) {
        for &value in values {
            if self.reached_values.mark(value) {
                self.pending_values.push(value);
            }
        }
    }

    #[inline]
    fn reach_cases(&mut self, cases: &[u32]) {
        for &case_subject in cases {
            if self.reached_cases.mark(case_subject) {
                self.pending_cases.push(case_subject);
            }
        }
    }

    #[inline]
    fn reaches_any(&self, values: &[u32]) -> bool {
        values
            .iter()
            .any(|&value| self.reached_values.is_marked(value))
    }

    #[inline]
    fn reaches_any_case(&self, cases: &[u32]) -> bool {
        cases
            .iter()
            .any(|&case_subject| self.reached_cases.is_marked(case_subject))
    }

    #[inline]
    fn keep(&mut self, row_index: u32) {
        self.considered_rows.mark(row_index);
        self.kept_marks.mark(row_index);
        self.kept_rows.push(row_index);
    }

    fn sort_kept(&mut self) {
        if self.kept_rows.len() > 1 && !self.kept_rows.is_sorted() {
            self.kept_rows.sort_unstable();
        }
    }
}

/// The program point a query asks about, located once in the dominator tree.
#[derive(Clone, Copy)]
struct UsePoint<'graph> {
    graph: &'graph Graph,
    point: ProgramPoint,
    block: BlockId,
    position: usize,
    dominance: &'graph terminal_semantics::control_graph::DominanceInterval,
}

impl<'graph> UsePoint<'graph> {
    fn locate(graph: &'graph Graph, point: ProgramPoint) -> Checked<Self> {
        let (block, position, dominance) = graph.locate_with_dominance_info(point)?;
        Ok(Self {
            graph,
            point,
            block,
            position,
            dominance,
        })
    }
}

/// Closes a set of values over the dominating rows that mention them. Every
/// narrowing query runs this walk; they differ only in what they seed and in
/// which adjacency they follow. The kept set does not depend on visit order.
struct NarrowingWalk<'index> {
    shared: &'index SharedKnowledgeIndex,
    use_point: UsePoint<'index>,
    use_cone: bool,
    value_rows: &'index [ValueRowRef],
}

impl NarrowingWalk<'_> {
    fn dominates(&self, row_index: u32) -> Checked<bool> {
        let UsePoint {
            graph,
            point,
            block,
            position,
            dominance,
        } = self.use_point;
        self.shared
            .dominates_row(graph, row_index as usize, point, block, position, dominance)
    }

    /// Follows pending values and case subjects until no reachable row is left.
    fn follow(&self, scratch: &mut NarrowingScratch) -> Checked<()> {
        let use_order = (
            self.use_point.dominance.traversal_start(),
            self.use_point.position,
        );
        while !scratch.pending_values.is_empty() || !scratch.pending_cases.is_empty() {
            while let Some(value) = scratch.pending_values.pop() {
                let indexed = self.shared.values[value as usize];
                let (start, end) = if self.use_cone {
                    indexed.cone_rows
                } else {
                    indexed.direct_rows
                };
                let entries = &self.value_rows[start as usize..end as usize];
                let limit = entries
                    .partition_point(|entry| (entry.traversal_start, entry.position) <= use_order);
                for row in entries[..limit].iter().map(|entry| entry.row_idx).chain(
                    self.shared.linked_rows(indexed.extra).filter(|&row| {
                        let defined = self.shared.rows[row as usize].defined;
                        !self.use_cone
                            || defined == u32::MAX
                            || defined == value
                            || self.shared.values[defined as usize].constrained
                    }),
                ) {
                    if scratch.considered_rows.mark(row) && self.dominates(row)? {
                        scratch.keep(row);
                        scratch.reach_values(self.shared.row_values(row));
                        scratch.reach_cases(self.shared.row_cases(row));
                    }
                }
            }
            while let Some(case_subject) = scratch.pending_cases.pop() {
                let indexed = self.shared.case_subjects[case_subject as usize];
                let (start, end) = indexed.direct_rows;
                let entries = &self.shared.case_rows[start as usize..end as usize];
                let limit = entries
                    .partition_point(|entry| (entry.traversal_start, entry.position) <= use_order);
                for row in entries[..limit].iter().map(|entry| entry.row_idx).chain(
                    self.shared.linked_rows(indexed.extra).filter(|&row| {
                        let defined = self.shared.rows[row as usize].defined;
                        !self.use_cone
                            || defined == u32::MAX
                            || self.shared.values[defined as usize].constrained
                    }),
                ) {
                    if scratch.considered_rows.mark(row) && self.dominates(row)? {
                        scratch.keep(row);
                        scratch.reach_values(self.shared.row_values(row));
                        scratch.reach_cases(self.shared.row_cases(row));
                    }
                }
            }
        }
        Ok(())
    }

    /// Completes a seeded query: follows its values and case subjects, adds the
    /// rows every query keeps, and follows whatever values or case subjects
    /// those bring in. An incomplete row hides some of its dependencies, so
    /// once the component touches one, all of them are kept.
    fn close(&self, scratch: &mut NarrowingScratch, seeded_incomplete: bool) -> Checked<()> {
        self.follow(scratch)?;
        let shared = self.shared;
        let mut touched_incomplete = seeded_incomplete;
        if shared.has_incomplete_rows && !touched_incomplete {
            for &row_idx in &shared.always_kept {
                if shared.rows[row_idx as usize].is_incomplete()
                    && (scratch.reaches_any(shared.row_values(row_idx))
                        || scratch.reaches_any_case(shared.row_cases(row_idx)))
                    && self.dominates(row_idx)?
                {
                    touched_incomplete = true;
                    break;
                }
            }
        }
        for &row_idx in &shared.always_kept {
            let incomplete = shared.rows[row_idx as usize].is_incomplete();
            if (incomplete && !touched_incomplete)
                || scratch.considered_rows.is_marked(row_idx)
                || !self.dominates(row_idx)?
            {
                continue;
            }
            scratch.keep(row_idx);
            if incomplete {
                scratch.reach_values(shared.row_values(row_idx));
                scratch.reach_cases(shared.row_cases(row_idx));
            }
        }
        self.follow(scratch)?;
        scratch.sort_kept();
        Ok(())
    }
}

mod build;
mod direct_proof;
mod narrowing;
mod search_evidence;

use direct_proof::try_direct_proof;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use narrowing::connected;
pub(crate) use search_evidence::{
    SearchFailureStatus, extra_observation_axioms, formed_observation_axioms,
    search_proof_evidence, search_proof_evidence_compact_fast_path_status,
    search_proof_evidence_full_budget, search_proof_evidence_full_budget_status,
    search_proof_evidence_speculative_status, search_proof_evidence_with_witnesses, unproved,
};

/// Searches with the full goal budget while omitting diagnostic refusal
/// classification (`diagnose = false`). Used for required obligations on
/// narrowed hypothesis sets so complex proofs do not artificially exhaust the
/// speculative join budget and fall back to full knowledge.
#[derive(Clone, Copy)]
enum SearchBudget {
    Full,
    Speculative,
    CompactFastPath,
}

struct DirectPremiseEntry<'premise> {
    hash: u64,
    proposition: &'premise Proposition,
    parent: u32,
    index_or_conjunct: u32,
    is_assumption: bool,
    built_node: Option<std::sync::Arc<ProofNode>>,
}

struct DirectPremiseIndex<'premise> {
    entries: Vec<DirectPremiseEntry<'premise>>,
    proposition_slots: Vec<u32>,
    symmetric_equal_slots: Vec<u32>,
}

#[test]
fn only_independent_result_expressions_define_a_value() {
    use semantic_vocabulary::ScalarType;
    let mut facts = terminal_check_tables::MachinePropositions::default();
    let result = ValueId::new(1).unwrap();
    let input = ValueId::new(2).unwrap();
    let value = |id| {
        ScalarTerm::value(
            id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let negated = |id| ScalarTerm::BooleanNot {
        operand: Box::new(value(id)),
    };
    let equation = |expression| Proposition::Equal(value(result), expression);
    let definition = facts.intern(equation(negated(input)));
    let alias = facts.intern(equation(value(input)));
    let recursive = facts.intern(equation(negated(result)));
    let conjunction = facts.intern(Proposition::Conjunction(vec![equation(negated(input))]));
    assert_eq!(facts.defined_value(definition), Some(result));
    assert_eq!(facts.defined_value(alias), None);
    assert_eq!(facts.defined_value(recursive), None);
    assert_eq!(facts.defined_value(conjunction), None);
    facts.share_body();
    assert_eq!(definition, facts.intern(equation(negated(input))));
    assert_eq!(facts.defined_value(definition), Some(result));
}

// Short-circuit guards from the constant-folding dispatch create both
// single-entry blocks and edges whose facts must stop at a merge.
#[test]
fn arrival_knowledge_matches_pointwise_dominance() {
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(opcode: u8, left: u64, right: u64, known: @[bool8]) -> u64 {
    let left_known: bool8 = left < known.length && known[left];
    let right_known: bool8 = right < known.length && known[right];
    transition {
        left_known && right_known && opcode == 2u8 -> left +% right,
        left_known && right_known && opcode == 3u8 -> left -% right,
        left == right && opcode == 4u8 -> 0u64,
        _ -> right
    }
}
"#,
    );
    let results = crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .unwrap();
    let checked = results.machines.get(machine.id).unwrap();
    assert!(checked.verdicts.values().all(Result::is_ok));
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let index = SharedKnowledgeIndex::new(&graph, tables).unwrap();
    assert!(index.expanded.pages.iter().all(|page| page.get().is_none()));
    let fact = index.rows.first().expect("branch knowledge").fact;
    let predicate = index.expanded.resolve(tables, fact);
    assert!(std::ptr::eq(
        predicate,
        index.expanded.resolve(tables, fact)
    ));
    assert_eq!(Some(predicate), tables.propositions.get(fact).as_ref());
    assert!(!index.edge_target_rows.is_empty());
    assert!(index.exact_edge_rows.len() > index.edge_target_rows.len());
    for edge in tables.edges.keys() {
        let point = ProgramPoint::Edge(edge);
        let (block, position, dominance) = graph.locate_with_dominance_info(point).unwrap();
        let mut expected = 0;
        for (row, entry) in index.rows.iter().enumerate() {
            let visible = graph.dominates(entry.available_from, point).unwrap();
            assert_eq!(
                index
                    .dominates_row(&graph, row, point, block, position, dominance)
                    .unwrap(),
                visible
            );
            expected += usize::from(visible);
        }
        assert_eq!(
            index
                .count_dominating(&graph, point, block, position, dominance)
                .unwrap(),
            expected
        );
    }
}

#[test]
fn direct_premise_index_proves_wide_conjunction_sharing_parent_arc_and_matching_kernel() {
    use semantic_vocabulary::{IntegerSign, IntegerType, PropositionId, ScalarType};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let scalar_type = ScalarType::Integer(integer);
    let value_id = |raw: u64| ValueId::new(raw).expect("nonzero value id");
    let value_term = |raw: u64| ScalarTerm::value(value_id(raw), scalar_type);
    let atom = |raw: u64| Proposition::Atom(PropositionId::new(raw).expect("nonzero atom id"));

    let nested_conjunction = Proposition::Conjunction(vec![
        atom(10),
        Proposition::Equal(value_term(1), value_term(2)),
    ]);
    let mut wide_parts = vec![
        atom(1),
        atom(2),
        atom(3),
        atom(4),
        nested_conjunction,
        atom(5),
    ];
    for extra in 100..115 {
        wide_parts.push(atom(extra));
    }
    let wide_premise = Proposition::Conjunction(wide_parts);
    let assumptions = [wide_premise, atom(1)];
    let axioms = [atom(20)];
    let context = PropositionContext::from_value_types([
        (value_id(1), scalar_type),
        (value_id(2), scalar_type),
        (value_id(3), scalar_type),
    ])
    .expect("value types");

    let mut goal_parts = vec![
        atom(1),
        atom(2),
        atom(3),
        atom(10),
        Proposition::Equal(value_term(2), value_term(1)),
        Proposition::Equal(value_term(3), value_term(3)),
        atom(20),
        Proposition::Truth,
    ];
    for extra in 100..115 {
        goal_parts.push(atom(extra));
    }
    let goal = Proposition::Conjunction(goal_parts);
    let proof = try_direct_proof(
        &context,
        &goal,
        PropositionSlice::Contiguous(&assumptions),
        PropositionSlice::Contiguous(&axioms),
        0,
    )
    .expect("wide conjunction goal must prove via DirectPremiseIndex");

    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
        .expect("direct proof from DirectPremiseIndex must pass kernel verification");

    let ProofRule::ConjunctionIntroduction(subproofs) = &proof.rule else {
        panic!("expected ConjunctionIntroduction root");
    };
    let ProofRule::ConjunctionElimination {
        conjunction: first_parent,
        ..
    } = &subproofs[0].rule
    else {
        panic!("expected first conjunct to use ConjunctionElimination");
    };
    let ProofRule::ConjunctionElimination {
        conjunction: second_parent,
        ..
    } = &subproofs[1].rule
    else {
        panic!("expected second conjunct to use ConjunctionElimination");
    };
    assert!(
        std::sync::Arc::ptr_eq(first_parent, second_parent),
        "conjunction eliminations from the same premise must share one Arc<ProofNode>"
    );

    // Negative twin: adding one unproved conjunct must fail closed with None.
    let mut unprovable_parts: Vec<Proposition> = (100..115).map(atom).collect();
    unprovable_parts.push(atom(1));
    unprovable_parts.push(atom(99));
    let unprovable_goal = Proposition::Conjunction(unprovable_parts);
    assert!(
        try_direct_proof(
            &context,
            &unprovable_goal,
            PropositionSlice::Contiguous(&assumptions),
            PropositionSlice::Contiguous(&axioms),
            0,
        )
        .is_none(),
        "unproved conjunct must return None from try_direct_proof"
    );
}

#[test]
fn try_push_block_entry_row_registers_fresh_value_and_matches_full_rebuild() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};

    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(a: u64, b: u64, flag: bool8) -> u64 requires a < 100u64 && b < 100u64 {
    let chosen: u64 = match flag {
        true -> a,
        false -> b
    };
    chosen
}
"#,
    );
    let _results = crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .expect("entry machine")
        .clone();
    let tables = input.tables.machines.get_mut(machine.id).expect("tables");
    let graph = Graph::new(machine.id, &machine, tables).expect("graph");
    let mut incremental = KnowledgeIndex::new(&graph, tables).expect("initial index");

    let fresh_value = ValueId::new(tables.values.keys().map(|id| id.get()).max().unwrap_or(0) + 10)
        .expect("fresh value id");
    let join_block = machine.blocks.last().expect("block").id;
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let scalar_type = ScalarType::Integer(integer);
    let proposition = Proposition::LessThan(
        ScalarTerm::value(fresh_value, scalar_type),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(42)).expect("42"),
    );
    let fact_id = tables.propositions.intern(proposition);
    let row_id = tables
        .knowledge
        .push(terminal_check_tables::values::KnowledgeRow {
            proposition: fact_id,
            available_from: ProgramPoint::BlockEntry(join_block),
            justification: Justification::BlockInvariant { block: join_block },
            premises: Vec::new(),
        });

    let pushed = incremental
        .try_push_block_entry_row(&graph, tables, join_block, row_id)
        .expect("push succeeds");
    assert!(
        pushed,
        "fresh ValueId in block-entry row must register incrementally without full rebuild"
    );

    let rebuilt = KnowledgeIndex::new(&graph, tables).expect("rebuilt index");
    let first = rebuilt.shared.expanded.resolve(tables, fact_id);
    assert!(std::ptr::eq(
        first,
        rebuilt.shared.expanded.resolve(tables, fact_id)
    ));
    assert_eq!(Some(first), tables.propositions.get(fact_id).as_ref());
    let query_point = ProgramPoint::BlockEntry(join_block);
    let (block, position, dominance) = graph
        .locate_with_dominance_info(query_point)
        .expect("locate");
    assert_eq!(
        incremental
            .shared
            .count_dominating(&graph, query_point, block, position, dominance)
            .expect("incremental count"),
        rebuilt
            .shared
            .count_dominating(&graph, query_point, block, position, dominance)
            .expect("rebuilt count")
    );
    let dense_slot = (fresh_value.get() - 1) as usize;
    assert_ne!(
        incremental
            .shared
            .val_dense
            .get(dense_slot)
            .copied()
            .unwrap_or(u32::MAX),
        u32::MAX,
        "fresh ValueId must be mapped in val_dense"
    );
    assert_eq!(incremental.shared.values.len(), rebuilt.shared.values.len());
}

#[test]
fn structural_case_subject_narrowing_partitions_disjoint_matches_and_connects_same_subject() {
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType, StructuralCaseId,
        StructuralCaseSubject,
    };

    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(flag: bool8) -> u64 {
    transition flag {
        true -> 1u64,
        false -> 2u64
    }
}
"#,
    );
    let _results = crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .expect("entry machine")
        .clone();
    let tables = input.tables.machines.get_mut(machine.id).expect("tables");
    let entry_block = machine.entry;
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let scalar_u64 = ScalarType::Integer(integer);
    let base_raw = tables.values.keys().map(|id| id.get()).max().unwrap_or(0);
    let val_a = ValueId::new(base_raw + 1).expect("val_a");
    let val_b = ValueId::new(base_raw + 2).expect("val_b");
    let subject_a = StructuralCaseSubject::new(PlaceId::new(101).expect("place_a"), Vec::new());
    let subject_b = StructuralCaseSubject::new(PlaceId::new(102).expect("place_b"), Vec::new());
    let case_one = StructuralCaseId::new(1).expect("case 1");
    let case_two = StructuralCaseId::new(2).expect("case 2");

    // Component A: sum-type match invariant linking `subject_a` and `val_a`, plus
    // two conflicting case facts on `subject_a`.
    let inv_a = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::StructuralCaseMembership {
                subject: subject_a.clone(),
                case: case_one,
            },
            Proposition::Equal(
                ScalarTerm::value(val_a, scalar_u64),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).expect("1"),
            ),
        ]),
        Proposition::Conjunction(vec![
            Proposition::StructuralCaseMembership {
                subject: subject_a.clone(),
                case: case_two,
            },
            Proposition::Equal(
                ScalarTerm::value(val_a, scalar_u64),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(2)).expect("2"),
            ),
        ]),
    ]);
    let case_a_one = Proposition::StructuralCaseMembership {
        subject: subject_a.clone(),
        case: case_one,
    };
    let case_a_two = Proposition::StructuralCaseMembership {
        subject: subject_a.clone(),
        case: case_two,
    };
    // Component B: completely disjoint sum-type match on `subject_b` and `val_b`.
    let inv_b = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::StructuralCaseMembership {
                subject: subject_b.clone(),
                case: case_one,
            },
            Proposition::Equal(
                ScalarTerm::value(val_b, scalar_u64),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(10)).expect("10"),
            ),
        ]),
        Proposition::Conjunction(vec![
            Proposition::StructuralCaseMembership {
                subject: subject_b.clone(),
                case: case_two,
            },
            Proposition::Equal(
                ScalarTerm::value(val_b, scalar_u64),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(20)).expect("20"),
            ),
        ]),
    ]);
    let case_b_one = Proposition::StructuralCaseMembership {
        subject: subject_b.clone(),
        case: case_one,
    };

    let push_entry = |tables: &mut MachineTables, proposition: Proposition| {
        let fact = tables.propositions.intern(proposition);
        tables
            .knowledge
            .push(terminal_check_tables::values::KnowledgeRow {
                proposition: fact,
                available_from: ProgramPoint::BlockEntry(entry_block),
                justification: Justification::BlockInvariant { block: entry_block },
                premises: Vec::new(),
            })
    };
    let row_inv_a = push_entry(tables, inv_a);
    let row_case_a1 = push_entry(tables, case_a_one.clone());
    let row_case_a2 = push_entry(tables, case_a_two);
    let row_inv_b = push_entry(tables, inv_b);
    let row_case_b1 = push_entry(tables, case_b_one);

    let graph = Graph::new(machine.id, &machine, tables).expect("graph");
    let mut index = KnowledgeIndex::new(&graph, tables).expect("knowledge index");
    // None of the sum-type match rows should collapse into `always_kept`.
    for row_id in [row_inv_a, row_case_a1, row_case_a2, row_inv_b, row_case_b1] {
        let row_slot = (row_id.get() - 1) as u32;
        assert!(
            !index.shared.always_kept.contains(&row_slot),
            "StructuralCaseMembership row {row_slot} must be indexed in case_rows, not always_kept"
        );
    }

    // Positive: narrowing to `val_a` pulls in component A (`row_inv_a`, `row_case_a1`,
    // `row_case_a2`) via `case_rows[subject_a]`, while excluding disjoint component B.
    let goal_a = Proposition::Equal(
        ScalarTerm::value(val_a, scalar_u64),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).expect("1"),
    );
    let narrowed_a = index
        .narrowed_or_full(
            &graph,
            tables,
            machine.id,
            Construct::Machine,
            ProgramPoint::BlockEntry(entry_block),
            &goal_a,
        )
        .expect("narrowed_a");
    let NarrowedKnowledge::Narrowed(hypotheses_a) = narrowed_a else {
        panic!("expected component A to stay narrowed away from disjoint component B");
    };
    assert!(hypotheses_a.assumption_rows.contains(&row_inv_a));
    assert!(
        hypotheses_a.assumption_rows.contains(&row_case_a1)
            && hypotheses_a.assumption_rows.contains(&row_case_a2),
        "conflicting case facts on the same StructuralCaseSubject must stay connected"
    );
    assert!(
        !hypotheses_a.assumption_rows.contains(&row_inv_b)
            && !hypotheses_a.assumption_rows.contains(&row_case_b1),
        "disjoint sum-type match on subject_b must stay excluded from component A"
    );

    // Negative/same-subject goal: querying directly for `StructuralCaseMembership`
    // on `subject_a` pulls in both conflicting `subject_a` rows and excludes `subject_b`.
    let narrowed_case = index
        .narrowed_or_full(
            &graph,
            tables,
            machine.id,
            Construct::Machine,
            ProgramPoint::BlockEntry(entry_block),
            &case_a_one,
        )
        .expect("narrowed_case");
    let NarrowedKnowledge::Narrowed(hypotheses_case) = narrowed_case else {
        panic!("expected case goal on subject_a to narrow away disjoint subject_b");
    };
    assert!(hypotheses_case.assumption_rows.contains(&row_case_a1));
    assert!(hypotheses_case.assumption_rows.contains(&row_case_a2));
    assert!(!hypotheses_case.assumption_rows.contains(&row_case_b1));
}

#[test]
fn appended_join_choices_stay_directed_until_constrained_and_reach_the_trail() {
    use terminal_check_tables::values::{KnowledgeRow, ValueOrigin};
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(first: u64, second: u64, flag: bool8) -> u64 {
    transition flag { true -> choose(first), false -> choose(second) }
    machine choose(chosen: u64) -> u64 { chosen }
}
"#,
    );
    crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .unwrap();
    let tables = input.tables.machines.get_mut(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    // Trivial source joins can be folded away. Model the two incoming
    // scalar choices explicitly in the same table the index consumes.
    let block = machine.blocks.last().unwrap().id;
    let scalar_type = machine.parameters[0].scalar_type;
    let mut add_parameter = |position| {
        let id = tables.values.push(terminal_check_tables::values::ValueRow {
            scalar_type,
            origin: ValueOrigin::BlockParameter { block, position },
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    };
    let parameter = add_parameter(0);
    let sibling = add_parameter(1);
    let formal = |position: usize| {
        let argument = machine.parameters[position];
        ScalarTerm::value(argument.id, argument.scalar_type)
    };
    let first = formal(0);
    let second = formal(1);
    let point = ProgramPoint::BlockEntry(block);
    let choice = Proposition::Disjunction(vec![
        Proposition::Equal(parameter.clone(), first.clone()),
        Proposition::Equal(parameter.clone(), second.clone()),
    ]);
    let sibling_choice = Proposition::Disjunction(vec![
        Proposition::Equal(sibling.clone(), first.clone()),
        Proposition::Equal(sibling, second.clone()),
    ]);
    let bound = Proposition::LessThan(parameter.clone(), second.clone());
    let reverse = Proposition::LessThan(second.clone(), parameter.clone());
    let context = PropositionContext::from_value_types(
        tables.values.iter().map(|(id, row)| (id, row.scalar_type)),
    )
    .unwrap();
    // Isolate the join from other facts inferred during discharge.
    tables.knowledge = Default::default();
    let seed = Proposition::Equal(first.clone(), first.clone());
    let append = |tables: &mut MachineTables, goal: &Proposition| {
        tables.knowledge.push(KnowledgeRow {
            proposition: tables.propositions.intern_ref(goal),
            available_from: point,
            justification: Justification::BlockInvariant { block },
            premises: Vec::new(),
        })
    };
    append(tables, &seed);
    let mut index = KnowledgeIndex::new(&graph, tables).unwrap();
    let choice_id = append(tables, &choice);
    assert!(
        index
            .try_push_block_entry_row(&graph, tables, block, choice_id)
            .unwrap()
    );
    let sibling_id = append(tables, &sibling_choice);
    assert!(
        index
            .try_push_block_entry_row(&graph, tables, block, sibling_id)
            .unwrap()
    );
    let cone = |index: &mut KnowledgeIndex, tables: &MachineTables, goal: &Proposition| match index
        .narrowed_cone(&graph, tables, machine.id, Construct::Machine, point, goal)
        .unwrap()
    {
        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows.assumption_rows,
    };
    let mut rebuilt = KnowledgeIndex::new(&graph, tables).unwrap();
    for current in [&mut index, &mut rebuilt] {
        assert!(!cone(current, tables, &seed).contains(&choice_id));
        let relevant = cone(current, tables, &choice);
        assert!(relevant.contains(&choice_id));
        assert!(!relevant.contains(&sibling_id));
    }
    let bound_id = append(tables, &bound);
    for current in [&mut index, &mut rebuilt] {
        assert!(
            current
                .try_push_block_entry_row(&graph, tables, block, bound_id)
                .unwrap()
        );
        let rows = cone(current, tables, &seed);
        assert!(rows.contains(&choice_id) && rows.contains(&bound_id));
    }
    let hits = index
        .shared
        .verify_trail(
            &mut Default::default(),
            &context,
            &graph,
            tables,
            vec![
                (point, &choice, None),
                (point, &bound, None),
                (point, &reverse, None),
            ],
        )
        .unwrap();
    let verified = |index| hits.iter().flatten().any(|hit| hit.index == index);
    assert!(verified(0) && verified(1));
    assert!(!verified(2));
}

#[test]
fn only_exhaustive_boolean_join_guards_leave_inputs_unconstrained() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
    use terminal_check_tables::values::{KnowledgeRow, ValueOrigin, ValueRow};
    let mut input = crate::test_pipeline::lower_entry_with_core(
        "machine entry(flag: bool8, other: bool8, number: u64) -> bool8 { flag && other }",
    );
    let machine = input
        .module
        .machines
        .iter()
        .find(|body| body.parameters.len() == 3)
        .unwrap();
    let tables = input.tables.machines.get_mut(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let block = machine.blocks.last().unwrap().id;
    let point = ProgramPoint::BlockEntry(block);
    let argument = |position: usize| {
        let arg = machine.parameters[position];
        ScalarTerm::value(arg.id, arg.scalar_type)
    };
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let number = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
    for (scalar_type, guard, low, high, first, second, directed) in [
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            argument(0),
            ScalarTerm::Boolean(false),
            ScalarTerm::Boolean(true),
            ScalarTerm::Boolean(false),
            argument(1),
            true,
        ),
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            argument(0),
            ScalarTerm::Boolean(false),
            ScalarTerm::Boolean(false),
            ScalarTerm::Boolean(false),
            argument(1),
            false,
        ),
        (
            ScalarType::Integer(integer),
            argument(2),
            number(0),
            number(1),
            number(1),
            number(2),
            false,
        ),
    ] {
        tables.knowledge = Default::default();
        let parameter = tables.values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::BlockParameter { block, position: 0 },
            rigid: None,
        });
        let target = ScalarTerm::value(parameter, scalar_type);
        let arm = |rhs, literal| {
            Proposition::Conjunction(vec![
                Proposition::Equal(target.clone(), rhs),
                Proposition::Equal(guard.clone(), literal),
            ])
        };
        let choice = Proposition::Disjunction(vec![arm(first, low.clone()), arm(second, high)]);
        let seed = Proposition::Equal(guard.clone(), guard.clone());
        tables.knowledge.push(KnowledgeRow {
            proposition: tables.propositions.intern_ref(&seed),
            available_from: point,
            justification: Justification::BlockInvariant { block },
            premises: Vec::new(),
        });
        let mut incremental = KnowledgeIndex::new(&graph, tables).unwrap();
        let row = KnowledgeRow {
            proposition: tables.propositions.intern_ref(&choice),
            available_from: point,
            justification: Justification::BlockInvariant { block },
            premises: Vec::new(),
        };
        assert_eq!(
            join_definition(&graph, tables, &row),
            directed.then_some(parameter)
        );
        if directed {
            for (extra, expected) in [
                (
                    Proposition::Equal(argument(1), argument(1)),
                    Some(parameter),
                ),
                (
                    Proposition::Equal(argument(1), ScalarTerm::Boolean(true)),
                    None,
                ),
            ] {
                let mut extended = choice.clone();
                let Proposition::Disjunction(arms) = &mut extended else {
                    unreachable!()
                };
                let Proposition::Conjunction(parts) = &mut arms[0] else {
                    unreachable!()
                };
                parts.push(extra);
                let extended_row = KnowledgeRow {
                    proposition: tables.propositions.intern_ref(&extended),
                    available_from: point,
                    justification: Justification::BlockInvariant { block },
                    premises: Vec::new(),
                };
                assert_eq!(join_definition(&graph, tables, &extended_row), expected);
            }
        }
        let key = tables.knowledge.push(row);
        assert!(
            incremental
                .try_push_block_entry_row(&graph, tables, block, key)
                .unwrap()
        );
        let mut rebuilt = KnowledgeIndex::new(&graph, tables).unwrap();
        let query = Proposition::Equal(guard, low);
        for index in [&mut incremental, &mut rebuilt] {
            let rows = match index
                .narrowed_cone(
                    &graph,
                    tables,
                    machine.id,
                    Construct::Machine,
                    point,
                    &query,
                )
                .unwrap()
            {
                NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => {
                    rows.assumption_rows
                }
            };
            assert_eq!(rows.contains(&key), !directed);
        }
    }
}

#[test]
fn case_join_requires_the_whole_declared_subject_domain() {
    use semantic_vocabulary::{BooleanWidth, ScalarType, StructuralCaseSubject};
    use terminal_check_tables::values::{KnowledgeRow, ValueOrigin, ValueRow};
    let mut input = crate::test_pipeline::lower_entry_with_core(
        "data Mode [copy] { case Status; case Bench; case Qualify; }
         machine entry(mode: Mode) -> bool8 {
             let status: bool8 = match mode { Mode::Status -> true, Mode::Bench -> false, Mode::Qualify -> false };
             status
         }",
    );
    let (machine, root, place) = input
        .module
        .machines
        .iter()
        .find_map(|machine| {
            let tables = input.tables.machines.get(machine.id)?;
            tables.values.iter().find_map(|(_, value)| {
                let ValueOrigin::StorageCase {
                    place, after: None, ..
                } = value.origin
                else {
                    return None;
                };
                let (root, _) = tables.roots.iter().find(|(_, exact)| **exact == place)?;
                Some((machine, root, place))
            })
        })
        .unwrap();
    let tables = input.tables.machines.get_mut(machine.id).unwrap();
    let cases: Vec<_> = tables
        .values
        .iter()
        .filter_map(|(_, value)| {
            if let ValueOrigin::StorageCase {
                place: owner,
                case,
                after: None,
            } = value.origin
                && owner == place
            {
                return Some(case);
            }
            None
        })
        .collect();
    assert_eq!(cases.len(), 3);
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let block = machine.blocks.last().unwrap().id;
    let scalar_type = ScalarType::BooleanBits(BooleanWidth::BYTE);
    let parameter = tables.values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::BlockParameter { block, position: 0 },
        rigid: None,
    });
    let arm = |case| {
        Proposition::Conjunction(vec![
            Proposition::StructuralCaseMembership {
                subject: StructuralCaseSubject::new(root, Vec::new()),
                case,
            },
            Proposition::Equal(
                ScalarTerm::value(parameter, scalar_type),
                ScalarTerm::Boolean(case == cases[0]),
            ),
        ])
    };
    for (arms, expected) in [
        (
            vec![arm(cases[2]), arm(cases[0]), arm(cases[1])],
            Some(parameter),
        ),
        (vec![arm(cases[0]), arm(cases[1])], None),
        (vec![arm(cases[0]), arm(cases[1]), arm(cases[1])], None),
    ] {
        let row = KnowledgeRow {
            proposition: tables.propositions.intern(Proposition::Disjunction(arms)),
            available_from: ProgramPoint::BlockEntry(block),
            justification: Justification::BlockInvariant { block },
            premises: Vec::new(),
        };
        assert_eq!(join_definition(&graph, tables, &row), expected);
    }
}
