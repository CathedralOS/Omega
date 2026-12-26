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

fn proposition_has_symbolic_application(proposition: &Proposition) -> bool {
    let mut found = false;
    proposition.visit_scalar_terms(|term| {
        if matches!(
            term,
            ScalarTerm::Application { .. } | ScalarTerm::DeclarationApplication { .. }
        ) {
            found = true;
        }
    });
    found
}

fn proposition_mentions_cpu_supports(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::CpuSupports(_) => true,
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().any(proposition_mentions_cpu_supports)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            proposition_mentions_cpu_supports(premise)
                || proposition_mentions_cpu_supports(conclusion)
        }
        Proposition::Squash(inner) | Proposition::Boxed(inner) => {
            proposition_mentions_cpu_supports(inner)
        }
        Proposition::Universal { body, .. } => proposition_mentions_cpu_supports(body),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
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
        let mentions_cpu = row
            .proposition
            .as_ref()
            .is_some_and(proposition_mentions_cpu_supports);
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
    proposition: Option<&Proposition>,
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
        Justification::CalleeGuarantee { invocation, .. } => match proposition {
            Some(Proposition::Equal(ScalarTerm::Value { id, .. }, definition))
                if matches!(
                    (
                        tables.invocations.get(invocation).map(|entry| entry.site),
                        tables.values.get(*id).map(|value| value.origin),
                    ),
                    (
                        Some(semantic_vocabulary::InvocationSite::Operation(call_operation)),
                        Some(terminal_check_tables::values::ValueOrigin::Operation(origin)),
                    ) if origin == call_operation
                ) && !matches!(definition, ScalarTerm::Value { .. })
                    && !definition.any_value_id(|value| value == *id) =>
            {
                (true, Some(*id))
            }
            _ => (false, None),
        },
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

pub(crate) enum NarrowedKnowledge<Assumption = Proposition> {
    Narrowed(Hypotheses<Assumption>),
    All(Hypotheses<Assumption>),
}

#[derive(Clone, Copy)]
struct BlockKnowledgeRow {
    position: usize,
    row_idx: u32,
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

const ROW_FLAG_HAS_SYMBOLIC_APP: u8 = 1 << 0;
const ROW_FLAG_IS_AXIOM: u8 = 1 << 1;
const ROW_FLAG_IS_INCOMPLETE: u8 = 1 << 2;

struct IndexedRow {
    id: KnowledgeId,
    fact: terminal_check_tables::FactId,
    available_from: ProgramPoint,
    location: RowLocation,
    val_range: (u32, u32),
    flags: u8,
    // Decoding is required for symbolic-application detection. Keep that
    // same tree for every obligation in this immutable wave.
    proposition: Option<Proposition>,
    // Lazily cached nonzero hash of `proposition` (0 = uncomputed).
    prop_hash: std::sync::atomic::AtomicU64,
}

impl IndexedRow {
    #[inline]
    fn has_symbolic_app(&self) -> bool {
        self.flags & ROW_FLAG_HAS_SYMBOLIC_APP != 0
    }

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
    block_rows: (u32, u32),
    edge_target_rows: (u32, u32),
    strict_dom_block_count: usize,
    strict_dom_edge_count: usize,
}

#[derive(Clone, Copy)]
struct IndexedValue {
    id: ValueId,
    direct_rows: (u32, u32),
    cone_rows: (u32, u32),
}

/// Assumptions point into the current wave's immutable knowledge index.
pub(crate) type BorrowedHypotheses<'a> = Hypotheses<&'a Proposition>;

/// Immutable per-machine knowledge index built once per wave or discharge pass
/// and shared across parallel worker threads via [`KnowledgeIndexPool`].
pub(crate) struct SharedKnowledgeIndex {
    rows: Vec<IndexedRow>,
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
    always_kept: Vec<u32>,
    extra_rows: Vec<u32>,
    has_incomplete_rows: bool,
}

// Thread-local single-slot recycled `KnowledgeIndex` pool eliminating
// per-machine `SharedKnowledgeIndex` and stamp-vector allocations.
std::thread_local! {
    static KNOWLEDGE_INDEX_POOL: std::cell::RefCell<Option<KnowledgeIndex>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) struct KnowledgeIndex {
    shared: std::sync::Arc<SharedKnowledgeIndex>,
    scratch: NarrowingScratch,
    goal_vals: Vec<ValueId>, // Reusable scratch buffer for ValueIds extracted from the goal.
}

/// Walk state of one narrowing query, reused by the next one.
struct NarrowingScratch {
    reached_values: arena::EpochMarks, // Dense value ids connected to the query so far.
    considered_rows: arena::EpochMarks, // Rows tested for dominance, whether or not they were kept.
    kept_marks: arena::EpochMarks,     // Membership form of `kept_rows`.
    pending_values: Vec<u32>,          // Reached values whose rows are still unread.
    kept_rows: Vec<u32>,               // Dominating row indices, sorted once the walk ends.
}

impl NarrowingScratch {
    fn new() -> Self {
        Self {
            reached_values: arena::EpochMarks::new(0),
            considered_rows: arena::EpochMarks::new(0),
            kept_marks: arena::EpochMarks::new(0),
            pending_values: Vec::new(),
            kept_rows: Vec::new(),
        }
    }

    /// Starts a query. Rows appended since the last one get slots here.
    fn begin(&mut self, value_count: usize, row_count: usize) {
        self.reached_values.clear_and_resize(value_count);
        self.considered_rows.clear_and_resize(row_count);
        self.kept_marks.clear_and_resize(row_count);
        self.pending_values.clear();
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
    fn reaches_any(&self, values: &[u32]) -> bool {
        values
            .iter()
            .any(|&value| self.reached_values.is_marked(value))
    }

    #[inline]
    fn keep(&mut self, row_idx: u32) {
        self.considered_rows.mark(row_idx);
        self.kept_marks.mark(row_idx);
        self.kept_rows.push(row_idx);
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
    fn dominates(&self, row_idx: u32) -> Checked<bool> {
        let UsePoint {
            graph,
            point,
            block,
            position,
            dominance,
        } = self.use_point;
        self.shared
            .dominates_row(graph, row_idx as usize, point, block, position, dominance)
    }

    /// Follows pending values until no reachable row is left. Appended rows
    /// are missing from the adjacency, so they are scanned between rounds.
    fn follow(&self, scratch: &mut NarrowingScratch) -> Checked<()> {
        let use_order = (
            self.use_point.dominance.traversal_start(),
            self.use_point.position,
        );
        while !scratch.pending_values.is_empty() {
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
                for entry in &entries[..limit] {
                    if scratch.considered_rows.mark(entry.row_idx)
                        && self.dominates(entry.row_idx)?
                    {
                        scratch.keep(entry.row_idx);
                        scratch.reach_values(self.shared.row_values(entry.row_idx));
                    }
                }
            }
            for &row_idx in &self.shared.extra_rows {
                if self.shared.rows[row_idx as usize].is_incomplete()
                    || scratch.considered_rows.is_marked(row_idx)
                {
                    continue;
                }
                let values = self.shared.row_values(row_idx);
                if !scratch.reaches_any(values) {
                    continue;
                }
                scratch.considered_rows.mark(row_idx);
                if self.dominates(row_idx)? {
                    scratch.keep(row_idx);
                    scratch.reach_values(values);
                }
            }
        }
        Ok(())
    }

    /// Completes a seeded query: follows its values, adds the rows every
    /// query keeps, and follows whatever values those bring in. An incomplete
    /// row hides some of its values, so once the component touches one, all of
    /// them are kept.
    fn close(&self, scratch: &mut NarrowingScratch, seeded_incomplete: bool) -> Checked<()> {
        self.follow(scratch)?;
        let shared = self.shared;
        let mut touched_incomplete = seeded_incomplete;
        if shared.has_incomplete_rows && !touched_incomplete {
            for &row_idx in &shared.always_kept {
                if shared.rows[row_idx as usize].is_incomplete()
                    && scratch.reaches_any(shared.row_values(row_idx))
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
            }
        }
        self.follow(scratch)?;
        scratch.sort_kept();
        Ok(())
    }
}

/// Pool of reusable [`KnowledgeIndex`] scratch buffers sharing one immutable
/// [`SharedKnowledgeIndex`]. Checking out a guard avoids rebuilding the index
/// on every Rayon work item while keeping per-worker scratch memory bounded to
/// the active thread count.
pub(crate) struct KnowledgeIndexPool {
    shared: std::sync::Arc<SharedKnowledgeIndex>,
    idle: std::sync::Mutex<Vec<KnowledgeIndex>>,
}

impl KnowledgeIndexPool {
    pub(crate) fn into_index(self) -> KnowledgeIndex {
        self.idle
            .into_inner()
            .expect("knowledge index pool")
            .pop()
            .unwrap_or_else(|| KnowledgeIndex::from_shared(self.shared))
    }

    pub(crate) fn checkout_owned(&self) -> KnowledgeIndex {
        self.idle
            .lock()
            .expect("knowledge index pool")
            .pop()
            .unwrap_or_else(|| KnowledgeIndex::from_shared(std::sync::Arc::clone(&self.shared)))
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
    formed_observation_axioms, search_proof_evidence, search_proof_evidence_compact_fast_path,
    search_proof_evidence_full_budget, search_proof_evidence_with_witnesses, unproved,
};

/// RAII wrapper that returns a `KnowledgeIndex` to the calling thread's pool
/// on drop so every machine exit path (including errors) recycles its buffers.
pub(crate) struct PooledKnowledgeGuard {
    index: Option<KnowledgeIndex>,
}

impl PooledKnowledgeGuard {
    #[inline]
    pub(crate) fn new(index: KnowledgeIndex) -> Self {
        Self { index: Some(index) }
    }
}

impl std::ops::Deref for PooledKnowledgeGuard {
    type Target = KnowledgeIndex;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.index
            .as_ref()
            .expect("pooled knowledge index stays live until drop")
    }
}

impl std::ops::DerefMut for PooledKnowledgeGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.index
            .as_mut()
            .expect("pooled knowledge index stays live until drop")
    }
}

impl Drop for PooledKnowledgeGuard {
    #[inline]
    fn drop(&mut self) {
        if let Some(index) = self.index.take() {
            index.return_pooled();
        }
    }
}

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

// Short-circuit guards from the constant-folding dispatch create both
// single-entry blocks and edges whose facts must stop at a merge.
#[test]
fn arrival_knowledge_matches_pointwise_dominance() {
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(opcode: u8, left: u64, right: u64, known: @[bool8]) -> u64 {
    let left_known: bool8 = left < known.length && known[left];
    let right_known: bool8 = right < known.length && known[right];
    match {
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
        &axioms,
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
            &axioms,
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
