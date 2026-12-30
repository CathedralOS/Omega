//! Tier 4 Kind-Bucketed SoA + SIMD Prover for Stage 06 obligation discharge.
//!
//! Leaf obligations first run a zero-allocation, zero-hash discriminant scan
//! over assumptions and axioms (including flattened conjunctions). Obligations
//! needing multi-step reasoning bin integer facts into dense homogeneous SoA
//! interval columns (`u64_lo/hi`, `i64_lo/hi`), relational edge columns
//! (`rel_u64`, `rel_i64`), exact arithmetic definition tables, and a recycled
//! equality adjacency graph (`eq_csr`) with an immutable append-only `BoundStep`
//! DAG (`parent < child`, strictly acyclic even under contradictory cycles).
//!
//! Multi-wave 8-wide SIMD relational tightening (`simd_kernels::scan_rel_edges_*_simd`)
//! and exact add/subtract propagation compute tight bounds before any `ProofNode`
//! is allocated. Wide conjunction goals evaluate homogeneous interval-comparison
//! and unsigned overflow/underflow buckets in 8-wide SIMD batches
//! (`check_cmp_*_batch_simd`, `check_math_*_batch_simd`), fast-failing before
//! allocating any subproofs when a bucket refutes a conjunct, and materializing
//! kernel-checked `ProofNode` evidence lazily only on success.

use super::simd_kernels::{
    check_cmp_i64_batch_simd, check_cmp_u64_batch_simd, check_math_add_u64_batch_simd,
    check_math_sub_u64_batch_simd, scan_rel_edges_i64_simd, scan_rel_edges_u64_simd,
};
use super::*;
use semantic_vocabulary::{IntegerSign, PlaceId, StructuralCaseId};

const EMPTY_SLOT: u32 = u32::MAX;
const MAX_FLATTEN_DEPTH: u8 = 16;
const MAX_GOAL_DEPTH: u8 = 8;
const MAX_SIMD_WAVES: usize = 8;
const MAX_BFS_DEPTH: usize = 8;
const HASH_INDEX_CONJUNCT_THRESHOLD: usize = 4;

// Edge kind codes stored in homogeneous SoA relational edge columns.
const EDGE_LE: u8 = 0;
const EDGE_LT: u8 = 1;
const EDGE_EQ_FWD: u8 = 2;
const EDGE_EQ_REV: u8 = 3;
// A guard's source index names two linked equalities for one Boolean slot.
const EDGE_GUARD: u8 = 4;

// Per-conjunct SIMD batch hint codes.
const HINT_NONE: u8 = 0;
const HINT_INTERVAL_PROVED: u8 = 1;
const HINT_INTERVAL_FAILED: u8 = 2;
const HINT_MATH_PROVED: u8 = 3;

#[derive(Clone, Copy)]
enum PremiseOrigin {
    AssumptionRoot(usize),
    AxiomRoot(usize),
    Conjunct { parent: u32, conjunct: u32 },
    ModusPonens { implication: u32, argument: u32 },
}

#[derive(Clone, Copy)]
enum ArithOperand {
    Slot(u32),
    LiteralU64(u64),
    LiteralI64(i64),
}

#[derive(Clone, Copy)]
enum BoundStep {
    Direct {
        premise_id: u32,
        bound_bits: u64,
    },
    RelUpper {
        premise_id: u32,
        edge_kind: u8,
        right_slot: u32,
        parent_step: u32,
        bound_bits: u64,
    },
    RelLower {
        premise_id: u32,
        edge_kind: u8,
        left_slot: u32,
        parent_step: u32,
        bound_bits: u64,
    },
    ArithDef {
        axiom_index: u32,
        is_add: bool,
        left_op: ArithOperand,
        right_op: ArithOperand,
        left_step: u32,
        right_step: u32,
        bound_bits: u64,
    },
}

#[derive(Default)]
struct RelEdgesSoA {
    left_slots: Vec<u32>,
    right_slots: Vec<u32>,
    strict_flags: Vec<u8>,
    edge_kinds: Vec<u8>,
    premise_ids: Vec<u32>,
}

impl RelEdgesSoA {
    fn clear(&mut self) {
        self.left_slots.clear();
        self.right_slots.clear();
        self.strict_flags.clear();
        self.edge_kinds.clear();
        self.premise_ids.clear();
    }

    #[inline(always)]
    fn push(
        &mut self,
        left_slot: u32,
        right_slot: u32,
        strict: u8,
        edge_kind: u8,
        premise_id: u32,
    ) {
        self.left_slots.push(left_slot);
        self.right_slots.push(right_slot);
        self.strict_flags.push(strict);
        self.edge_kinds.push(edge_kind);
        self.premise_ids.push(premise_id);
    }
}

#[derive(Clone, Copy)]
struct ArithDefRow {
    result_slot: u32,
    axiom_index: u32,
    is_add: bool,
    left_op: ArithOperand,
    right_op: ArithOperand,
}

#[derive(Clone, Copy)]
struct CompactAdjEdge {
    to_slot: u32,
    strict: u8,
    edge_kind: u8,
    premise_id: u32,
}

#[derive(Clone, Copy)]
struct EqRawEdge {
    from_slot: u32,
    to_slot: u32,
    premise_id: u32,
    reverse: bool,
}

#[derive(Clone, Copy)]
struct EqAdjEdge {
    to_slot: u32,
    premise_id: u32,
    reverse: bool,
}

#[derive(Clone, Copy)]
struct NonValEqNode {
    premise_id: u32,
    value_on_left: bool,
    next: u32,
}

struct GuardOrder {
    observation: u32,
    equation: u32,
    integer: IntegerType,
    left: ValueId,
    right: ValueId,
    strict: bool,
}

#[derive(Clone, Copy)]
struct ExprDefLink {
    premise_id: u32,
    value_on_left: bool,
}

#[derive(Clone, Copy)]
struct IncDefLink {
    premise_id: u32,
    pred_slot: u32,
    value_on_left: bool,
}

#[derive(Clone, Copy)]
struct SubDefRow {
    result_slot: u32,
    minuend_slot: u32,
    premise_id: u32,
    value_on_left: bool,
}

/// Recycled open-addressed index mapping `u64` hash -> `premise_id` with O(active)
/// dirty-slot clearing across calls. Built lazily only for wide goals or Modus Ponens.
#[derive(Default)]
struct DirtyHashTable {
    slots: Vec<(u64, u32)>,
    dirty: Vec<usize>,
    occupied: usize,
}

impl DirtyHashTable {
    fn clear(&mut self) {
        if self.occupied > 0 {
            for slot_index in self.dirty.drain(..) {
                self.slots[slot_index] = (0, EMPTY_SLOT);
            }
            self.occupied = 0;
        }
    }

    fn ensure_capacity(&mut self, needed: usize) {
        let min_len = needed.saturating_mul(2).max(32).next_power_of_two();
        if self.slots.len() < min_len {
            self.clear();
            self.slots.resize(min_len, (0, EMPTY_SLOT));
        }
    }

    fn insert_if_absent(
        &mut self,
        hash: u64,
        premise_id: u32,
        props: &[&Proposition],
        matches_existing: impl Fn(&Proposition) -> bool,
    ) {
        if self.slots.is_empty() || (self.occupied + 1) * 10 >= self.slots.len() * 7 {
            let new_len = (self.slots.len() * 2).max(64);
            let mut old_entries = Vec::with_capacity(self.occupied);
            for slot_index in self.dirty.drain(..) {
                let entry = self.slots[slot_index];
                self.slots[slot_index] = (0, EMPTY_SLOT);
                if entry.1 != EMPTY_SLOT {
                    old_entries.push(entry);
                }
            }
            self.slots.resize(new_len, (0, EMPTY_SLOT));
            self.occupied = 0;
            let mask = new_len - 1;
            for (old_hash, old_id) in old_entries {
                let mut pos = (old_hash as usize) & mask;
                while self.slots[pos].1 != EMPTY_SLOT {
                    pos = (pos + 1) & mask;
                }
                self.slots[pos] = (old_hash, old_id);
                self.dirty.push(pos);
                self.occupied += 1;
            }
        }
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let (existing_hash, existing_id) = self.slots[pos];
            if existing_id == EMPTY_SLOT {
                self.slots[pos] = (hash, premise_id);
                self.dirty.push(pos);
                self.occupied += 1;
                return;
            }
            if existing_hash == hash && matches_existing(props[existing_id as usize]) {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn find(
        &self,
        hash: u64,
        props: &[&Proposition],
        matches_entry: impl Fn(&Proposition) -> bool,
    ) -> Option<u32> {
        if self.occupied == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let (existing_hash, existing_id) = self.slots[pos];
            if existing_id == EMPTY_SLOT {
                return None;
            }
            if existing_hash == hash && matches_entry(props[existing_id as usize]) {
                return Some(existing_id);
            }
            pos = (pos + 1) & mask;
        }
    }
}

#[derive(Default)]
pub(crate) struct FlatFacts {
    // Flattened premise arena (origins & lazily materialized proof nodes).
    premise_origins: Vec<PremiseOrigin>,
    premise_nodes: Vec<Option<Arc<ProofNode>>>,
    exact_index_built: bool,
    exact_table: DirtyHashTable,
    sym_eq_table: DirtyHashTable,
    pending_implications: Vec<u32>,
    implications_fired: bool,
    cases: CandidateMap<(PlaceId, StructuralCaseId), u32>,

    // Dense value namespace -> active slot index (`EMPTY_SLOT` when untouched).
    base: u64,
    offsets: Vec<u32>,
    slot_offsets: Vec<usize>,
    slot_value_ids: Vec<ValueId>,
    slot_types: Vec<IntegerType>,
    slot_kind: Vec<u8>, // 0 = unsigned <=64b, 1 = signed <=64b, 2 = other
    slot_expr_def: Vec<Option<ExprDefLink>>,
    slot_inc_def: Vec<Option<IncDefLink>>,
    slot_nonval_head: Vec<u32>,
    nonval_eqs: Vec<NonValEqNode>,

    // Homogeneous SoA interval columns indexed by `slot`.
    u64_lo: Vec<u64>,
    u64_hi: Vec<u64>,
    u64_lo_step: Vec<u32>,
    u64_hi_step: Vec<u32>,
    i64_lo: Vec<i64>,
    i64_hi: Vec<i64>,
    i64_lo_step: Vec<u32>,
    i64_hi_step: Vec<u32>,

    // Append-only immutable bound provenance DAG (`parent < child` invariant).
    steps: Vec<BoundStep>,

    // Homogeneous kind-bucketed relational, equality & arithmetic-definition columns.
    rel_u64: RelEdgesSoA,
    rel_i64: RelEdgesSoA,
    arith_defs_u64: Vec<ArithDefRow>,
    arith_defs_i64: Vec<ArithDefRow>,
    sub_defs: Vec<SubDefRow>,
    eq_raw_edges: Vec<EqRawEdge>,

    // Recycled SIMD relaxation & batch-check scratch buffers.
    hi_improved_scratch: Vec<u32>,
    lo_improved_scratch: Vec<u32>,
    cmp_u64_lhs: Vec<u64>,
    cmp_u64_rhs: Vec<u64>,
    cmp_u64_strict: Vec<u8>,
    cmp_u64_out: Vec<u8>,
    cmp_u64_indices: Vec<usize>,
    cmp_i64_lhs: Vec<i64>,
    cmp_i64_rhs: Vec<i64>,
    cmp_i64_strict: Vec<u8>,
    cmp_i64_out: Vec<u8>,
    cmp_i64_indices: Vec<usize>,
    math_add_a: Vec<u64>,
    math_add_b: Vec<u64>,
    math_add_lim: Vec<u64>,
    math_add_out: Vec<u8>,
    math_add_indices: Vec<usize>,
    math_sub_a: Vec<u64>,
    math_sub_b: Vec<u64>,
    math_sub_lim: Vec<u64>,
    math_sub_out: Vec<u8>,
    math_sub_indices: Vec<usize>,
    part_simd_hints: Vec<u8>,

    // Lazy CSR adjacency for relational BFS transitivity (built only when needed).
    csr_built: bool,
    csr_offsets: Vec<u32>,
    csr_edges: Vec<CompactAdjEdge>,
    bfs_visited: Vec<u8>,
    bfs_queue: Vec<(u32, u8, u8)>, // (slot, strict_seen, depth)
    bfs_parent: Vec<(u32, u8, CompactAdjEdge)>, // indexed by slot*2 + strict_seen

    // Lazy CSR adjacency for arbitrary-length equality BFS (built only when needed).
    eq_csr_built: bool,
    eq_csr_offsets: Vec<u32>,
    eq_csr_edges: Vec<EqAdjEdge>,
    eq_bfs_visited: Vec<u8>,
    eq_bfs_queue: Vec<(u32, u8)>, // (slot, depth)
    eq_bfs_parent: Vec<(u32, EqAdjEdge)>,

    // Flags tracking whether binning and SIMD interval propagation ran for the current call.
    binned_ready: bool,
    intervals_ready: bool,
}

#[derive(Clone, Copy)]
struct Inputs<'a> {
    context: &'a PropositionContext,
    values: ProofValues<'a>,
    assumptions: PropositionSlice<'a>,
    axioms: PropositionSlice<'a>,
}

impl<'a> Inputs<'a> {
    fn checked(self, goal: Proposition, judgment: PrimitiveJudgment) -> Option<ProofNode> {
        decide_primitive(self.context, &goal, judgment).ok()?;
        Some(primitive(goal, judgment))
    }
}

#[inline(always)]
fn hash_proposition(prop: &Proposition) -> u64 {
    arena::BuildIndexHasher.hash_one(prop)
}

#[inline(always)]
fn hash_term_pair(left: &ScalarTerm, right: &ScalarTerm) -> u64 {
    arena::BuildIndexHasher.hash_one((left, right))
}

#[inline(always)]
pub(super) fn integer_storage_kind(integer: IntegerType) -> Option<(u8, u64, u64)> {
    if integer.is_address() || integer.carrier() != IntegerCarrier::Fixed {
        return None;
    }
    let bits = integer.bits()?;
    if bits > 64 {
        return None;
    }
    match integer.sign() {
        IntegerSign::Unsigned => {
            let max_val = match integer.maximum_value()? {
                IntegerValue::Unsigned(raw) => u64::try_from(raw).ok()?,
                IntegerValue::Signed(_) => return None,
            };
            Some((0, 0u64, max_val))
        }
        IntegerSign::Signed => {
            let min_val = match integer.minimum_value()? {
                IntegerValue::Signed(raw) => i64::try_from(raw).ok()?,
                IntegerValue::Unsigned(_) => return None,
            };
            let max_val = match integer.maximum_value()? {
                IntegerValue::Signed(raw) => i64::try_from(raw).ok()?,
                IntegerValue::Unsigned(_) => return None,
            };
            Some((1, min_val as u64, max_val as u64))
        }
    }
}

#[inline(always)]
fn integer_value_as_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok(),
        IntegerValue::Signed(_) => None,
    }
}

#[inline(always)]
fn integer_value_as_i64(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Signed(raw) => i64::try_from(raw).ok(),
        IntegerValue::Unsigned(_) => None,
    }
}

/// Zero-allocation recursive discriminant scan matching `goal` (or weakened `<`/`==`
/// for `<=`, or flipped `==` for `==`) inside a single premise or its conjunctions.
fn match_direct_in_premise(
    premise: &Proposition,
    root_origin: PremiseOrigin,
    goal: &Proposition,
    goal_disc: std::mem::Discriminant<Proposition>,
    depth: u8,
) -> Option<ProofNode> {
    if std::mem::discriminant(premise) == goal_disc && premise == goal {
        return Some(build_origin_root(premise, root_origin));
    }
    if let Proposition::Conjunction(parts) = premise
        && depth < MAX_FLATTEN_DEPTH
    {
        for (conjunct_index, part) in parts.iter().enumerate() {
            if let Some(sub) = match_direct_in_conjunct(
                part,
                premise,
                root_origin,
                conjunct_index,
                goal,
                goal_disc,
                depth + 1,
            ) {
                return Some(sub);
            }
        }
        return None;
    }
    match_weakened_or_symmetric(premise, root_origin, goal)
}

fn match_direct_in_conjunct(
    part: &Proposition,
    parent: &Proposition,
    parent_origin: PremiseOrigin,
    conjunct_index: usize,
    goal: &Proposition,
    goal_disc: std::mem::Discriminant<Proposition>,
    depth: u8,
) -> Option<ProofNode> {
    if std::mem::discriminant(part) == goal_disc && part == goal {
        let parent_node = Arc::new(build_origin_root(parent, parent_origin));
        return Some(node(
            part.clone(),
            ProofRule::ConjunctionElimination {
                conjunction: parent_node,
                conjunct: conjunct_index,
            },
        ));
    }
    if let Proposition::Conjunction(subparts) = part
        && depth < MAX_FLATTEN_DEPTH
    {
        for (sub_index, subpart) in subparts.iter().enumerate() {
            if let Some(leaf) = match_direct_in_nested(subpart, goal, goal_disc, depth + 1) {
                let parent_node = Arc::new(build_origin_root(parent, parent_origin));
                let mid = Arc::new(node(
                    part.clone(),
                    ProofRule::ConjunctionElimination {
                        conjunction: parent_node,
                        conjunct: conjunct_index,
                    },
                ));
                return Some(attach_conjunct_path(mid, sub_index, leaf));
            }
        }
        return None;
    }
    let adjusted = match_weakened_or_symmetric_kind(part, goal)?;
    let parent_node = Arc::new(build_origin_root(parent, parent_origin));
    let raw = node(
        part.clone(),
        ProofRule::ConjunctionElimination {
            conjunction: parent_node,
            conjunct: conjunct_index,
        },
    );
    apply_direct_adjustment(raw, adjusted)
}

enum DirectNestedPath {
    Leaf(DirectAdjustment),
    Step(usize, Proposition, Box<DirectNestedPath>),
}

#[derive(Clone, Copy)]
enum DirectAdjustment {
    Exact,
    Flip,
    Weaken,
    FlipAndWeaken,
}

fn match_direct_in_nested(
    part: &Proposition,
    goal: &Proposition,
    goal_disc: std::mem::Discriminant<Proposition>,
    depth: u8,
) -> Option<DirectNestedPath> {
    if std::mem::discriminant(part) == goal_disc && part == goal {
        return Some(DirectNestedPath::Leaf(DirectAdjustment::Exact));
    }
    if let Proposition::Conjunction(subparts) = part
        && depth < MAX_FLATTEN_DEPTH
    {
        for (sub_index, subpart) in subparts.iter().enumerate() {
            if let Some(inner) = match_direct_in_nested(subpart, goal, goal_disc, depth + 1) {
                return Some(DirectNestedPath::Step(
                    sub_index,
                    part.clone(),
                    Box::new(inner),
                ));
            }
        }
        return None;
    }
    match_weakened_or_symmetric_kind(part, goal).map(DirectNestedPath::Leaf)
}

fn attach_conjunct_path(
    parent: Arc<ProofNode>,
    conjunct: usize,
    path: DirectNestedPath,
) -> ProofNode {
    match path {
        DirectNestedPath::Leaf(adj) => {
            let Proposition::Conjunction(parts) = &parent.conclusion else {
                return (*parent).clone();
            };
            let raw = node(
                parts[conjunct].clone(),
                ProofRule::ConjunctionElimination {
                    conjunction: parent,
                    conjunct,
                },
            );
            apply_direct_adjustment(raw, adj).unwrap_or_else(|| {
                node(
                    Proposition::Truth,
                    ProofRule::Primitive(PrimitiveJudgment::Truth),
                )
            })
        }
        DirectNestedPath::Step(next_index, mid_prop, rest) => {
            let mid = Arc::new(node(
                mid_prop,
                ProofRule::ConjunctionElimination {
                    conjunction: parent,
                    conjunct,
                },
            ));
            attach_conjunct_path(mid, next_index, *rest)
        }
    }
}

#[inline(always)]
fn build_origin_root(premise: &Proposition, origin: PremiseOrigin) -> ProofNode {
    let rule = match origin {
        PremiseOrigin::AssumptionRoot(index) => ProofRule::Assumption { index },
        PremiseOrigin::AxiomRoot(index) => ProofRule::SemanticAxiom { index },
        PremiseOrigin::Conjunct { .. } | PremiseOrigin::ModusPonens { .. } => {
            ProofRule::Primitive(PrimitiveJudgment::Truth)
        }
    };
    node(premise.clone(), rule)
}

#[inline(always)]
fn match_weakened_or_symmetric_kind(
    premise: &Proposition,
    goal: &Proposition,
) -> Option<DirectAdjustment> {
    match goal {
        Proposition::Equal(goal_left, goal_right) => {
            if let Proposition::Equal(prem_left, prem_right) = premise
                && prem_left == goal_right
                && prem_right == goal_left
            {
                return Some(DirectAdjustment::Flip);
            }
            None
        }
        Proposition::LessOrEqual(goal_left, goal_right) => {
            if let Proposition::LessThan(prem_left, prem_right) = premise
                && prem_left == goal_left
                && prem_right == goal_right
            {
                return Some(DirectAdjustment::Weaken);
            }
            if let Proposition::Equal(prem_left, prem_right) = premise {
                if prem_left == goal_left && prem_right == goal_right {
                    return Some(DirectAdjustment::Weaken);
                }
                if prem_left == goal_right && prem_right == goal_left {
                    return Some(DirectAdjustment::FlipAndWeaken);
                }
            }
            None
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

#[inline(always)]
fn apply_direct_adjustment(raw: ProofNode, adj: DirectAdjustment) -> Option<ProofNode> {
    match adj {
        DirectAdjustment::Exact => Some(raw),
        DirectAdjustment::Flip => flip(raw).ok(),
        DirectAdjustment::Weaken => weaken(raw).ok(),
        DirectAdjustment::FlipAndWeaken => flip(raw).and_then(weaken).ok(),
    }
}

#[inline(always)]
fn match_weakened_or_symmetric(
    premise: &Proposition,
    root_origin: PremiseOrigin,
    goal: &Proposition,
) -> Option<ProofNode> {
    let adj = match_weakened_or_symmetric_kind(premise, goal)?;
    let raw = build_origin_root(premise, root_origin);
    apply_direct_adjustment(raw, adj)
}

impl FlatFacts {
    fn reset_premises(&mut self, values: ProofValues<'_>) {
        self.premise_origins.clear();
        self.premise_nodes.clear();
        if self.exact_index_built {
            self.exact_table.clear();
            self.sym_eq_table.clear();
            self.exact_index_built = false;
        }
        self.pending_implications.clear();
        self.implications_fired = false;
        self.cases.clear();

        for offset in self.slot_offsets.drain(..) {
            self.offsets[offset] = EMPTY_SLOT;
        }
        self.slot_value_ids.clear();
        self.slot_types.clear();
        self.slot_kind.clear();
        self.slot_expr_def.clear();
        self.slot_inc_def.clear();
        self.slot_nonval_head.clear();
        self.nonval_eqs.clear();
        self.u64_lo.clear();
        self.u64_hi.clear();
        self.u64_lo_step.clear();
        self.u64_hi_step.clear();
        self.i64_lo.clear();
        self.i64_hi.clear();
        self.i64_lo_step.clear();
        self.i64_hi_step.clear();
        self.steps.clear();
        self.rel_u64.clear();
        self.rel_i64.clear();
        self.arith_defs_u64.clear();
        self.arith_defs_i64.clear();
        self.sub_defs.clear();
        self.eq_raw_edges.clear();
        self.csr_built = false;
        self.eq_csr_built = false;
        self.binned_ready = false;
        self.intervals_ready = false;

        self.base = values.identity(0).map_or(0, |id| id.get());
        if self.offsets.len() < values.count() {
            self.offsets.resize(values.count(), EMPTY_SLOT);
        }
    }

    #[inline(always)]
    fn value_slot(&self, id: ValueId) -> Option<u32> {
        let offset = usize::try_from(id.get().checked_sub(self.base)?).ok()?;
        let slot = *self.offsets.get(offset)?;
        if slot == EMPTY_SLOT { None } else { Some(slot) }
    }

    fn ensure_slot(
        &mut self,
        inputs: Inputs<'_>,
        id: ValueId,
        integer: IntegerType,
    ) -> Option<u32> {
        if inputs.values.scalar_type(id) != Some(ScalarType::Integer(integer)) {
            return None;
        }
        let offset = usize::try_from(id.get().checked_sub(self.base)?).ok()?;
        let existing = *self.offsets.get(offset)?;
        if existing != EMPTY_SLOT {
            return Some(existing);
        }
        let (kind, lo_bits, hi_bits) = integer_storage_kind(integer).unwrap_or((2u8, 0u64, 0u64));
        let slot = u32::try_from(self.slot_value_ids.len()).ok()?;
        self.offsets[offset] = slot;
        self.slot_offsets.push(offset);
        self.slot_value_ids.push(id);
        self.slot_types.push(integer);
        self.slot_kind.push(kind);
        self.slot_expr_def.push(None);
        self.slot_inc_def.push(None);
        self.slot_nonval_head.push(EMPTY_SLOT);
        self.u64_lo.push(if kind == 0 { lo_bits } else { 0 });
        self.u64_hi.push(if kind == 0 { hi_bits } else { 0 });
        self.u64_lo_step.push(EMPTY_SLOT);
        self.u64_hi_step.push(EMPTY_SLOT);
        self.i64_lo.push(if kind == 1 { lo_bits as i64 } else { 0 });
        self.i64_hi.push(if kind == 1 { hi_bits as i64 } else { 0 });
        self.i64_lo_step.push(EMPTY_SLOT);
        self.i64_hi_step.push(EMPTY_SLOT);
        Some(slot)
    }

    fn ensure_any_value_slot(&mut self, inputs: Inputs<'_>, id: ValueId) -> Option<u32> {
        let scalar_type = inputs.values.scalar_type(id)?;
        if let ScalarType::Integer(integer) = scalar_type {
            return self.ensure_slot(inputs, id, integer);
        }
        let offset = usize::try_from(id.get().checked_sub(self.base)?).ok()?;
        let existing = *self.offsets.get(offset)?;
        if existing != EMPTY_SLOT {
            return Some(existing);
        }
        let slot = u32::try_from(self.slot_value_ids.len()).ok()?;
        let dummy_int = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
        self.offsets[offset] = slot;
        self.slot_offsets.push(offset);
        self.slot_value_ids.push(id);
        self.slot_types.push(dummy_int);
        self.slot_kind.push(2);
        self.slot_expr_def.push(None);
        self.slot_inc_def.push(None);
        self.slot_nonval_head.push(EMPTY_SLOT);
        self.u64_lo.push(0);
        self.u64_hi.push(0);
        self.u64_lo_step.push(EMPTY_SLOT);
        self.u64_hi_step.push(EMPTY_SLOT);
        self.i64_lo.push(0);
        self.i64_hi.push(0);
        self.i64_lo_step.push(EMPTY_SLOT);
        self.i64_hi_step.push(EMPTY_SLOT);
        Some(slot)
    }

    fn flatten_premise<'a>(
        &mut self,
        proposition: &'a Proposition,
        origin: PremiseOrigin,
        depth: u8,
        props: &mut Vec<&'a Proposition>,
    ) {
        if let Proposition::Conjunction(parts) = proposition
            && depth < MAX_FLATTEN_DEPTH
            && !parts.is_empty()
        {
            let parent_id = self.premise_origins.len() as u32;
            self.premise_origins.push(origin);
            self.premise_nodes.push(None);
            props.push(proposition);
            for (conjunct, part) in parts.iter().enumerate() {
                self.flatten_premise(
                    part,
                    PremiseOrigin::Conjunct {
                        parent: parent_id,
                        conjunct: conjunct as u32,
                    },
                    depth + 1,
                    props,
                );
            }
            return;
        }
        let premise_id = self.premise_origins.len() as u32;
        self.premise_origins.push(origin);
        self.premise_nodes.push(None);
        props.push(proposition);

        if let Proposition::StructuralCaseMembership { subject, case } = proposition {
            self.cases.insert((subject.root(), *case), premise_id);
        } else if matches!(proposition, Proposition::Implication { .. }) {
            self.pending_implications.push(premise_id);
        }
    }

    fn flatten_premises_no_hash<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &mut Vec<&'a Proposition>,
    ) {
        self.reset_premises(inputs.values);
        for (index, assumption) in inputs.assumptions.iter().enumerate() {
            self.flatten_premise(assumption, PremiseOrigin::AssumptionRoot(index), 0, props);
        }
        for (index, axiom) in inputs.axioms.iter().enumerate() {
            self.flatten_premise(axiom, PremiseOrigin::AxiomRoot(index), 0, props);
        }
    }

    /// Lazily populates `exact_table` and `sym_eq_table` (and fires single-pass
    /// Modus Ponens) ONLY when actually needed by wide conjunctions/disjunctions
    /// or implications.
    fn ensure_exact_index(&mut self, props: &mut Vec<&Proposition>) {
        if self.exact_index_built {
            return;
        }
        self.exact_index_built = true;
        self.exact_table.ensure_capacity(props.len());
        let initial_len = props.len();
        for premise_index in 0..initial_len {
            let prop = props[premise_index];
            if matches!(prop, Proposition::Conjunction(_)) {
                continue;
            }
            let premise_id = premise_index as u32;
            let hash = hash_proposition(prop);
            self.exact_table
                .insert_if_absent(hash, premise_id, props, |existing| existing == prop);
            if let Proposition::Equal(left, right) = prop {
                let sym_hash = hash_term_pair(right, left);
                self.sym_eq_table
                    .insert_if_absent(sym_hash, premise_id, props, |existing| {
                        matches!(
                            existing,
                            Proposition::Equal(existing_left, existing_right)
                                if existing_left == left && existing_right == right
                        )
                    });
            }
        }
        // Single-pass Modus Ponens for implications whose premise is directly known.
        if !self.implications_fired && !self.pending_implications.is_empty() {
            self.implications_fired = true;
            let pending_count = self.pending_implications.len();
            for pending_index in 0..pending_count {
                let imp_id = self.pending_implications[pending_index];
                let Proposition::Implication {
                    premise,
                    conclusion,
                } = props[imp_id as usize]
                else {
                    continue;
                };
                let arg_hash = hash_proposition(premise);
                if let Some(arg_id) = self
                    .exact_table
                    .find(arg_hash, props, |existing| existing == premise.as_ref())
                {
                    let start = props.len();
                    self.flatten_premise(
                        conclusion,
                        PremiseOrigin::ModusPonens {
                            implication: imp_id,
                            argument: arg_id,
                        },
                        0,
                        props,
                    );
                    for added_index in start..props.len() {
                        let added = props[added_index];
                        if matches!(added, Proposition::Conjunction(_)) {
                            continue;
                        }
                        let added_id = added_index as u32;
                        let hash = hash_proposition(added);
                        self.exact_table
                            .insert_if_absent(hash, added_id, props, |existing| existing == added);
                        if let Proposition::Equal(left, right) = added {
                            let sym_hash = hash_term_pair(right, left);
                            self.sym_eq_table.insert_if_absent(
                                sym_hash,
                                added_id,
                                props,
                                |existing| {
                                    matches!(
                                        existing,
                                        Proposition::Equal(existing_left, existing_right)
                                            if existing_left == left && existing_right == right
                                    )
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    fn materialize_premise(&mut self, premise_id: u32, props: &[&Proposition]) -> Arc<ProofNode> {
        let index = premise_id as usize;
        if let Some(existing) = &self.premise_nodes[index] {
            return Arc::clone(existing);
        }
        let conclusion = props[index].clone();
        let rule = match self.premise_origins[index] {
            PremiseOrigin::AssumptionRoot(assumption_index) => ProofRule::Assumption {
                index: assumption_index,
            },
            PremiseOrigin::AxiomRoot(axiom_index) => {
                ProofRule::SemanticAxiom { index: axiom_index }
            }
            PremiseOrigin::Conjunct { parent, conjunct } => {
                let parent_node = self.materialize_premise(parent, props);
                ProofRule::ConjunctionElimination {
                    conjunction: parent_node,
                    conjunct: conjunct as usize,
                }
            }
            PremiseOrigin::ModusPonens {
                implication,
                argument,
            } => {
                let imp_node = self.materialize_premise(implication, props);
                let arg_node = self.materialize_premise(argument, props);
                ProofRule::ImplicationElimination {
                    implication: imp_node,
                    premise: arg_node,
                }
            }
        };
        let built = Arc::new(ProofNode { conclusion, rule });
        self.premise_nodes[index] = Some(Arc::clone(&built));
        built
    }

    fn find_exact_premise(&self, goal: &Proposition, props: &[&Proposition]) -> Option<u32> {
        // Flattening retains the conjunction itself. Reuse its citation at
        // the root before decomposing and reassembling all its projections.
        if self.exact_index_built {
            if matches!(goal, Proposition::Conjunction(_)) {
                return None;
            }
            let hash = hash_proposition(goal);
            return self
                .exact_table
                .find(hash, props, |existing| existing == goal);
        }
        let goal_disc = std::mem::discriminant(goal);
        for (premise_index, &prop) in props.iter().enumerate() {
            if std::mem::discriminant(prop) == goal_disc && prop == goal {
                return Some(premise_index as u32);
            }
        }
        None
    }

    fn find_symmetric_equality_premise(
        &self,
        left: &ScalarTerm,
        right: &ScalarTerm,
        props: &[&Proposition],
    ) -> Option<u32> {
        if self.exact_index_built {
            let hash = hash_term_pair(left, right);
            return self.sym_eq_table.find(hash, props, |existing| {
                matches!(
                    existing,
                    Proposition::Equal(existing_left, existing_right)
                        if existing_left == right && existing_right == left
                )
            });
        }
        for (premise_index, &prop) in props.iter().enumerate() {
            if let Proposition::Equal(existing_left, existing_right) = prop
                && existing_left == right
                && existing_right == left
            {
                return Some(premise_index as u32);
            }
        }
        None
    }

    fn record_direct_literal_bound(
        &mut self,
        slot: u32,
        integer: IntegerType,
        literal: IntegerValue,
        direction: Direction,
        strict: bool,
        premise_id: u32,
    ) {
        if !integer.admits(literal) {
            return;
        }
        let adjusted = if strict {
            let Some(next) = step(literal, direction == Direction::Lower) else {
                return;
            };
            if !integer.admits(next) {
                return;
            }
            next
        } else {
            literal
        };
        let slot_index = slot as usize;
        let kind = self.slot_kind[slot_index];
        if kind == 0 {
            let Some(val) = integer_value_as_u64(adjusted) else {
                return;
            };
            match direction {
                Direction::Upper => {
                    if val < self.u64_hi[slot_index] {
                        let step_id = self.steps.len() as u32;
                        self.steps.push(BoundStep::Direct {
                            premise_id,
                            bound_bits: val,
                        });
                        self.u64_hi[slot_index] = val;
                        self.u64_hi_step[slot_index] = step_id;
                    }
                }
                Direction::Lower => {
                    if val > self.u64_lo[slot_index] {
                        let step_id = self.steps.len() as u32;
                        self.steps.push(BoundStep::Direct {
                            premise_id,
                            bound_bits: val,
                        });
                        self.u64_lo[slot_index] = val;
                        self.u64_lo_step[slot_index] = step_id;
                    }
                }
            }
        } else if kind == 1 {
            let Some(val) = integer_value_as_i64(adjusted) else {
                return;
            };
            match direction {
                Direction::Upper => {
                    if val < self.i64_hi[slot_index] {
                        let step_id = self.steps.len() as u32;
                        self.steps.push(BoundStep::Direct {
                            premise_id,
                            bound_bits: val as u64,
                        });
                        self.i64_hi[slot_index] = val;
                        self.i64_hi_step[slot_index] = step_id;
                    }
                }
                Direction::Lower => {
                    if val > self.i64_lo[slot_index] {
                        let step_id = self.steps.len() as u32;
                        self.steps.push(BoundStep::Direct {
                            premise_id,
                            bound_bits: val as u64,
                        });
                        self.i64_lo[slot_index] = val;
                        self.i64_lo_step[slot_index] = step_id;
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn push_nonval_eq(
        &mut self,
        inputs: Inputs<'_>,
        props: &[&Proposition],
        slot: u32,
        premise_id: u32,
        value_on_left: bool,
    ) {
        let head = self.slot_nonval_head[slot as usize];
        let node_id = self.nonval_eqs.len() as u32;
        self.nonval_eqs.push(NonValEqNode {
            premise_id,
            value_on_left,
            next: head,
        });
        self.slot_nonval_head[slot as usize] = node_id;
        // A comparison definition and the branch observation can arrive in
        // either order. Check just the preceding equality for this same value.
        if head != EMPTY_SLOT
            && let Some(guard) = self.guard_order(props, node_id)
            && let Some(left) = self.ensure_slot(inputs, guard.left, guard.integer)
            && let Some(right) = self.ensure_slot(inputs, guard.right, guard.integer)
        {
            let edges = match self.slot_kind[left as usize] {
                0 => &mut self.rel_u64,
                1 => &mut self.rel_i64,
                _ => return,
            };
            edges.push(left, right, u8::from(guard.strict), EDGE_GUARD, node_id);
        }
    }

    fn guard_order(&self, props: &[&Proposition], node_id: u32) -> Option<GuardOrder> {
        let current = self.nonval_eqs[node_id as usize];
        let previous = self.nonval_eqs[current.next as usize];
        let (observation, equation) = if matches!(
            props[current.premise_id as usize],
            Proposition::Equal(_, ScalarTerm::Boolean(_))
        ) {
            (current.premise_id, previous.premise_id)
        } else {
            (previous.premise_id, current.premise_id)
        };
        let Proposition::Equal(flag, ScalarTerm::Boolean(positive)) = props[observation as usize]
        else {
            return None;
        };
        let Proposition::Equal(result, comparison) = props[equation as usize] else {
            return None;
        };
        if flag != result
            || flag.scalar_type()
                != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        {
            return None;
        }
        let (ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        }) = comparison
        else {
            return None;
        };
        let (
            ScalarTerm::Value {
                id: first,
                scalar_type: first_type,
            },
            ScalarTerm::Value {
                id: second,
                scalar_type: second_type,
            },
        ) = (left.as_ref(), right.as_ref())
        else {
            return None;
        };
        if first == second
            || first_type != second_type
            || *first_type != ScalarType::Integer(*scalar_type)
        {
            return None;
        }
        // A false edge reverses the operands and complements strictness.
        let (left, right) = if *positive {
            (*first, *second)
        } else {
            (*second, *first)
        };
        Some(GuardOrder {
            observation,
            equation,
            integer: *scalar_type,
            left,
            right,
            strict: matches!(comparison, ScalarTerm::IntegerLessThan { .. }) == *positive,
        })
    }

    /// Both interval propagation and relational search reconstruct their
    /// selected edges here. Check guard denotation only on a winning path.
    fn materialize_relation(
        &mut self,
        inputs: Inputs<'_>,
        props: &[&Proposition],
        edge_kind: u8,
        source: u32,
    ) -> Option<ProofNode> {
        if edge_kind == EDGE_GUARD {
            let guard = self.guard_order(props, source)?;
            let kind = ScalarType::Integer(guard.integer);
            let left = ScalarTerm::value(guard.left, kind);
            let right = ScalarTerm::value(guard.right, kind);
            let goal = if guard.strict {
                Proposition::LessThan(left, right)
            } else {
                Proposition::LessOrEqual(left, right)
            };
            let observed = (*self.materialize_premise(guard.observation, props)).clone();
            let equation = self.materialize_premise(guard.equation, props);
            return Self::checked_transport(inputs, observed, equation, &goal);
        }
        let relation = (*self.materialize_premise(source, props)).clone();
        match edge_kind {
            EDGE_LE | EDGE_LT => Some(relation),
            EDGE_EQ_FWD => weaken(relation).ok(),
            EDGE_EQ_REV => weaken(flip(relation).ok()?).ok(),
            _ => None,
        }
    }

    fn record_expr_def_for_value(
        &mut self,
        inputs: Inputs<'_>,
        slot: u32,
        integer: IntegerType,
        premise_id: u32,
        value_on_left: bool,
        expression: &ScalarTerm,
    ) {
        if !matches!(
            expression,
            ScalarTerm::ExactIntegerAdd { .. } | ScalarTerm::ExactIntegerSubtract { .. }
        ) {
            return;
        }
        if self.slot_expr_def[slot as usize].is_none() {
            self.slot_expr_def[slot as usize] = Some(ExprDefLink {
                premise_id,
                value_on_left,
            });
        }
        if let ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } = expression
            && *scalar_type == integer
            && self.slot_inc_def[slot as usize].is_none()
        {
            let one_val = match integer.sign() {
                IntegerSign::Unsigned => IntegerValue::Unsigned(1),
                IntegerSign::Signed => IntegerValue::Signed(1),
            };
            let pred_opt = if let (
                ScalarTerm::Value {
                    id: pred_id,
                    scalar_type: ScalarType::Integer(pred_ty),
                },
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value,
                },
            ) = (left.as_ref(), right.as_ref())
                && *pred_ty == integer
                && *lit_ty == integer
                && *value == one_val
            {
                Some(*pred_id)
            } else if let (
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value,
                },
                ScalarTerm::Value {
                    id: pred_id,
                    scalar_type: ScalarType::Integer(pred_ty),
                },
            ) = (left.as_ref(), right.as_ref())
                && *pred_ty == integer
                && *lit_ty == integer
                && *value == one_val
            {
                Some(*pred_id)
            } else {
                None
            };
            if let Some(pred_id) = pred_opt
                && let Some(pred_slot) = self.ensure_slot(inputs, pred_id, integer)
            {
                self.slot_inc_def[slot as usize] = Some(IncDefLink {
                    premise_id,
                    pred_slot,
                    value_on_left,
                });
            }
        } else if let ScalarTerm::ExactIntegerSubtract {
            scalar_type, left, ..
        } = expression
            && *scalar_type == integer
            && let ScalarTerm::Value {
                id: minuend_id,
                scalar_type: ScalarType::Integer(minuend_ty),
            } = left.as_ref()
            && *minuend_ty == integer
            && let Some(minuend_slot) = self.ensure_slot(inputs, *minuend_id, integer)
        {
            self.sub_defs.push(SubDefRow {
                result_slot: slot,
                minuend_slot,
                premise_id,
                value_on_left,
            });
        }
    }

    fn ensure_binned<'a>(&mut self, inputs: Inputs<'a>, props: &[&'a Proposition]) {
        if self.binned_ready {
            return;
        }
        self.binned_ready = true;

        // Pass 1: Bin flattened premises into homogeneous SoA columns (zero hashing!).
        for premise_index in 0..props.len() {
            let premise_id = premise_index as u32;
            let prop = props[premise_index];
            match prop {
                Proposition::Equal(left, right)
                | Proposition::LessThan(left, right)
                | Proposition::LessOrEqual(left, right) => {
                    let is_eq = matches!(prop, Proposition::Equal(..));
                    let is_strict = matches!(prop, Proposition::LessThan(..));

                    if is_eq {
                        // Record exact add/sub definitions from ALL premises (assumptions,
                        // flattened conjuncts, AND axioms) for ValueEqualityTransport & successor.
                        if let ScalarTerm::Value {
                            id: result_id,
                            scalar_type: ScalarType::Integer(integer),
                        } = *left
                            && let Some(result_slot) = self.ensure_slot(inputs, result_id, integer)
                        {
                            self.record_expr_def_for_value(
                                inputs,
                                result_slot,
                                integer,
                                premise_id,
                                true,
                                right,
                            );
                            if let PremiseOrigin::AxiomRoot(axiom_index) =
                                self.premise_origins[premise_index]
                            {
                                self.try_record_arith_def(
                                    inputs,
                                    result_slot,
                                    integer,
                                    axiom_index as u32,
                                    right,
                                );
                            }
                        } else if let ScalarTerm::Value {
                            id: result_id,
                            scalar_type: ScalarType::Integer(integer),
                        } = *right
                            && let Some(result_slot) = self.ensure_slot(inputs, result_id, integer)
                        {
                            self.record_expr_def_for_value(
                                inputs,
                                result_slot,
                                integer,
                                premise_id,
                                false,
                                left,
                            );
                        }

                        // Record equality graph edges for arbitrary-hop Equality BFS.
                        if let (
                            ScalarTerm::Value { id: left_id, .. },
                            ScalarTerm::Value { id: right_id, .. },
                        ) = (left, right)
                        {
                            if left_id != right_id
                                && let (Some(left_slot), Some(right_slot)) = (
                                    self.ensure_any_value_slot(inputs, *left_id),
                                    self.ensure_any_value_slot(inputs, *right_id),
                                )
                            {
                                self.eq_raw_edges.push(EqRawEdge {
                                    from_slot: left_slot,
                                    to_slot: right_slot,
                                    premise_id,
                                    reverse: false,
                                });
                                self.eq_raw_edges.push(EqRawEdge {
                                    from_slot: right_slot,
                                    to_slot: left_slot,
                                    premise_id,
                                    reverse: true,
                                });
                            }
                        } else if let ScalarTerm::Value { id: left_id, .. } = left {
                            if let Some(left_slot) = self.ensure_any_value_slot(inputs, *left_id) {
                                self.push_nonval_eq(inputs, props, left_slot, premise_id, true);
                            }
                        } else if let ScalarTerm::Value { id: right_id, .. } = right
                            && let Some(right_slot) = self.ensure_any_value_slot(inputs, *right_id)
                        {
                            self.push_nonval_eq(inputs, props, right_slot, premise_id, false);
                        }
                    }

                    if let (
                        ScalarTerm::Value {
                            id,
                            scalar_type: ScalarType::Integer(integer),
                        },
                        ScalarTerm::Integer {
                            scalar_type: lit_ty,
                            value,
                        },
                    ) = (left, right)
                        && integer == lit_ty
                    {
                        if let Some(slot) = self.ensure_slot(inputs, *id, *integer) {
                            self.record_direct_literal_bound(
                                slot,
                                *integer,
                                *value,
                                Direction::Upper,
                                is_strict,
                                premise_id,
                            );
                            if is_eq {
                                self.record_direct_literal_bound(
                                    slot,
                                    *integer,
                                    *value,
                                    Direction::Lower,
                                    false,
                                    premise_id,
                                );
                            }
                        }
                    } else if let (
                        ScalarTerm::Integer {
                            scalar_type: lit_ty,
                            value,
                        },
                        ScalarTerm::Value {
                            id,
                            scalar_type: ScalarType::Integer(integer),
                        },
                    ) = (left, right)
                        && integer == lit_ty
                    {
                        if let Some(slot) = self.ensure_slot(inputs, *id, *integer) {
                            self.record_direct_literal_bound(
                                slot,
                                *integer,
                                *value,
                                Direction::Lower,
                                is_strict,
                                premise_id,
                            );
                            if is_eq {
                                self.record_direct_literal_bound(
                                    slot,
                                    *integer,
                                    *value,
                                    Direction::Upper,
                                    false,
                                    premise_id,
                                );
                            }
                        }
                    } else if let (
                        ScalarTerm::Value {
                            id: left_id,
                            scalar_type: ScalarType::Integer(left_ty),
                        },
                        ScalarTerm::Value {
                            id: right_id,
                            scalar_type: ScalarType::Integer(right_ty),
                        },
                    ) = (left, right)
                        && left_ty == right_ty
                        && left_id != right_id
                        && let (Some(left_slot), Some(right_slot)) = (
                            self.ensure_slot(inputs, *left_id, *left_ty),
                            self.ensure_slot(inputs, *right_id, *right_ty),
                        )
                    {
                        let kind = self.slot_kind[left_slot as usize];
                        if kind == 0 {
                            if is_eq {
                                self.rel_u64.push(
                                    left_slot,
                                    right_slot,
                                    0,
                                    EDGE_EQ_FWD,
                                    premise_id,
                                );
                                self.rel_u64.push(
                                    right_slot,
                                    left_slot,
                                    0,
                                    EDGE_EQ_REV,
                                    premise_id,
                                );
                            } else {
                                let edge_kind = if is_strict { EDGE_LT } else { EDGE_LE };
                                self.rel_u64.push(
                                    left_slot,
                                    right_slot,
                                    u8::from(is_strict),
                                    edge_kind,
                                    premise_id,
                                );
                            }
                        } else if kind == 1 {
                            if is_eq {
                                self.rel_i64.push(
                                    left_slot,
                                    right_slot,
                                    0,
                                    EDGE_EQ_FWD,
                                    premise_id,
                                );
                                self.rel_i64.push(
                                    right_slot,
                                    left_slot,
                                    0,
                                    EDGE_EQ_REV,
                                    premise_id,
                                );
                            } else {
                                let edge_kind = if is_strict { EDGE_LT } else { EDGE_LE };
                                self.rel_i64.push(
                                    left_slot,
                                    right_slot,
                                    u8::from(is_strict),
                                    edge_kind,
                                    premise_id,
                                );
                            }
                        }
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
    }

    fn ensure_intervals_propagated(&mut self) {
        if self.intervals_ready {
            return;
        }
        self.intervals_ready = true;

        // Pass 2: Multi-wave 8-wide SIMD interval propagation + exact add/sub tightening.
        let has_work = !self.rel_u64.left_slots.is_empty()
            || !self.rel_i64.left_slots.is_empty()
            || !self.arith_defs_u64.is_empty()
            || !self.arith_defs_i64.is_empty();
        if !has_work {
            return;
        }
        for _wave in 0..MAX_SIMD_WAVES {
            let mut changed = false;

            if !self.rel_u64.left_slots.is_empty() {
                scan_rel_edges_u64_simd(
                    &self.rel_u64.left_slots,
                    &self.rel_u64.right_slots,
                    &self.rel_u64.strict_flags,
                    &self.u64_lo,
                    &self.u64_hi,
                    &mut self.hi_improved_scratch,
                    &mut self.lo_improved_scratch,
                );
                for index in 0..self.hi_improved_scratch.len() {
                    let edge_idx = self.hi_improved_scratch[index] as usize;
                    let left_slot = self.rel_u64.left_slots[edge_idx] as usize;
                    let right_slot = self.rel_u64.right_slots[edge_idx] as usize;
                    let strict = u64::from(self.rel_u64.strict_flags[edge_idx]);
                    let right_hi = self.u64_hi[right_slot];
                    if let Some(cand) = right_hi.checked_sub(strict)
                        && cand < self.u64_hi[left_slot]
                    {
                        let step_id = self.steps.len() as u32;
                        self.steps.push(BoundStep::RelUpper {
                            premise_id: self.rel_u64.premise_ids[edge_idx],
                            edge_kind: self.rel_u64.edge_kinds[edge_idx],
                            right_slot: right_slot as u32,
                            parent_step: self.u64_hi_step[right_slot],
                            bound_bits: cand,
                        });
                        self.u64_hi[left_slot] = cand;
                        self.u64_hi_step[left_slot] = step_id;
                        changed = true;
                    }
                }
                for index in 0..self.lo_improved_scratch.len() {
                    let edge_idx = self.lo_improved_scratch[index] as usize;
                    let left_slot = self.rel_u64.left_slots[edge_idx] as usize;
                    let right_slot = self.rel_u64.right_slots[edge_idx] as usize;
                    let strict = u64::from(self.rel_u64.strict_flags[edge_idx]);
                    let left_lo = self.u64_lo[left_slot];
                    if let Some(cand) = left_lo.checked_add(strict)
                        && cand > self.u64_lo[right_slot]
                    {
                        let max_allowed = self.slot_max_u64(right_slot);
                        if cand <= max_allowed {
                            let step_id = self.steps.len() as u32;
                            self.steps.push(BoundStep::RelLower {
                                premise_id: self.rel_u64.premise_ids[edge_idx],
                                edge_kind: self.rel_u64.edge_kinds[edge_idx],
                                left_slot: left_slot as u32,
                                parent_step: self.u64_lo_step[left_slot],
                                bound_bits: cand,
                            });
                            self.u64_lo[right_slot] = cand;
                            self.u64_lo_step[right_slot] = step_id;
                            changed = true;
                        }
                    }
                }
            }

            if !self.rel_i64.left_slots.is_empty() {
                scan_rel_edges_i64_simd(
                    &self.rel_i64.left_slots,
                    &self.rel_i64.right_slots,
                    &self.rel_i64.strict_flags,
                    &self.i64_lo,
                    &self.i64_hi,
                    &mut self.hi_improved_scratch,
                    &mut self.lo_improved_scratch,
                );
                for index in 0..self.hi_improved_scratch.len() {
                    let edge_idx = self.hi_improved_scratch[index] as usize;
                    let left_slot = self.rel_i64.left_slots[edge_idx] as usize;
                    let right_slot = self.rel_i64.right_slots[edge_idx] as usize;
                    let strict = i64::from(self.rel_i64.strict_flags[edge_idx]);
                    let right_hi = self.i64_hi[right_slot];
                    if let Some(cand) = right_hi.checked_sub(strict)
                        && cand < self.i64_hi[left_slot]
                    {
                        let min_allowed = self.slot_min_i64(left_slot);
                        if cand >= min_allowed {
                            let step_id = self.steps.len() as u32;
                            self.steps.push(BoundStep::RelUpper {
                                premise_id: self.rel_i64.premise_ids[edge_idx],
                                edge_kind: self.rel_i64.edge_kinds[edge_idx],
                                right_slot: right_slot as u32,
                                parent_step: self.i64_hi_step[right_slot],
                                bound_bits: cand as u64,
                            });
                            self.i64_hi[left_slot] = cand;
                            self.i64_hi_step[left_slot] = step_id;
                            changed = true;
                        }
                    }
                }
                for index in 0..self.lo_improved_scratch.len() {
                    let edge_idx = self.lo_improved_scratch[index] as usize;
                    let left_slot = self.rel_i64.left_slots[edge_idx] as usize;
                    let right_slot = self.rel_i64.right_slots[edge_idx] as usize;
                    let strict = i64::from(self.rel_i64.strict_flags[edge_idx]);
                    let left_lo = self.i64_lo[left_slot];
                    if let Some(cand) = left_lo.checked_add(strict)
                        && cand > self.i64_lo[right_slot]
                    {
                        let max_allowed = self.slot_max_i64(right_slot);
                        if cand <= max_allowed {
                            let step_id = self.steps.len() as u32;
                            self.steps.push(BoundStep::RelLower {
                                premise_id: self.rel_i64.premise_ids[edge_idx],
                                edge_kind: self.rel_i64.edge_kinds[edge_idx],
                                left_slot: left_slot as u32,
                                parent_step: self.i64_lo_step[left_slot],
                                bound_bits: cand as u64,
                            });
                            self.i64_lo[right_slot] = cand;
                            self.i64_lo_step[right_slot] = step_id;
                            changed = true;
                        }
                    }
                }
            }

            if self.propagate_arith_defs_u64() {
                changed = true;
            }
            if self.propagate_arith_defs_i64() {
                changed = true;
            }

            if !changed {
                break;
            }
        }
    }

    fn build_soa_and_propagate<'a>(&mut self, inputs: Inputs<'a>, props: &[&'a Proposition]) {
        self.ensure_binned(inputs, props);
        self.ensure_intervals_propagated();
    }

    #[inline(always)]
    fn slot_max_u64(&self, slot_index: usize) -> u64 {
        match self.slot_types[slot_index].maximum_value() {
            Some(IntegerValue::Unsigned(raw)) => u64::try_from(raw).unwrap_or(u64::MAX),
            Some(IntegerValue::Signed(_)) | None => u64::MAX,
        }
    }

    #[inline(always)]
    fn slot_min_i64(&self, slot_index: usize) -> i64 {
        match self.slot_types[slot_index].minimum_value() {
            Some(IntegerValue::Signed(raw)) => i64::try_from(raw).unwrap_or(i64::MIN),
            Some(IntegerValue::Unsigned(_)) | None => i64::MIN,
        }
    }

    #[inline(always)]
    fn slot_max_i64(&self, slot_index: usize) -> i64 {
        match self.slot_types[slot_index].maximum_value() {
            Some(IntegerValue::Signed(raw)) => i64::try_from(raw).unwrap_or(i64::MAX),
            Some(IntegerValue::Unsigned(_)) | None => i64::MAX,
        }
    }

    fn try_record_arith_def(
        &mut self,
        inputs: Inputs<'_>,
        result_slot: u32,
        integer: IntegerType,
        axiom_index: u32,
        expression: &ScalarTerm,
    ) {
        let kind = self.slot_kind[result_slot as usize];
        if kind > 1 {
            return;
        }
        let (is_add, left_term, right_term) = if let ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } = expression
            && *scalar_type == integer
        {
            (true, left.as_ref(), right.as_ref())
        } else if let ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } = expression
            && *scalar_type == integer
        {
            (false, left.as_ref(), right.as_ref())
        } else {
            return;
        };
        let ScalarTerm::Value {
            id: left_id,
            scalar_type: ScalarType::Integer(left_ty),
        } = *left_term
        else {
            return;
        };
        if left_ty != integer {
            return;
        }
        let Some(left_slot) = self.ensure_slot(inputs, left_id, integer) else {
            return;
        };
        let left_op = ArithOperand::Slot(left_slot);
        let right_op = if let ScalarTerm::Value {
            id: right_id,
            scalar_type: ScalarType::Integer(right_ty),
        } = *right_term
            && right_ty == integer
        {
            let Some(right_slot) = self.ensure_slot(inputs, right_id, integer) else {
                return;
            };
            ArithOperand::Slot(right_slot)
        } else if let ScalarTerm::Integer {
            scalar_type: lit_ty,
            value,
        } = *right_term
            && lit_ty == integer
            && integer.admits(value)
        {
            if kind == 0 {
                let Some(raw) = integer_value_as_u64(value) else {
                    return;
                };
                ArithOperand::LiteralU64(raw)
            } else {
                let Some(raw) = integer_value_as_i64(value) else {
                    return;
                };
                ArithOperand::LiteralI64(raw)
            }
        } else {
            return;
        };
        let row = ArithDefRow {
            result_slot,
            axiom_index,
            is_add,
            left_op,
            right_op,
        };
        if kind == 0 {
            self.arith_defs_u64.push(row);
        } else {
            self.arith_defs_i64.push(row);
        }
    }

    fn propagate_arith_defs_u64(&mut self) -> bool {
        let mut changed = false;
        for def_index in 0..self.arith_defs_u64.len() {
            let row = self.arith_defs_u64[def_index];
            let res = row.result_slot as usize;
            let max_allowed = self.slot_max_u64(res);
            let (l_lo, l_hi, l_lo_step, l_hi_step) = match row.left_op {
                ArithOperand::Slot(slot) => {
                    let idx = slot as usize;
                    (
                        self.u64_lo[idx],
                        self.u64_hi[idx],
                        self.u64_lo_step[idx],
                        self.u64_hi_step[idx],
                    )
                }
                ArithOperand::LiteralU64(val) => (val, val, EMPTY_SLOT, EMPTY_SLOT),
                ArithOperand::LiteralI64(_) => continue,
            };
            let (r_lo, r_hi, r_lo_step, r_hi_step) = match row.right_op {
                ArithOperand::Slot(slot) => {
                    let idx = slot as usize;
                    (
                        self.u64_lo[idx],
                        self.u64_hi[idx],
                        self.u64_lo_step[idx],
                        self.u64_hi_step[idx],
                    )
                }
                ArithOperand::LiteralU64(val) => (val, val, EMPTY_SLOT, EMPTY_SLOT),
                ArithOperand::LiteralI64(_) => continue,
            };
            if row.is_add {
                if let Some(cand_hi) = l_hi.checked_add(r_hi)
                    && cand_hi <= max_allowed
                    && cand_hi < self.u64_hi[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: true,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_hi_step,
                        right_step: r_hi_step,
                        bound_bits: cand_hi,
                    });
                    self.u64_hi[res] = cand_hi;
                    self.u64_hi_step[res] = step_id;
                    changed = true;
                }
                if let Some(cand_lo) = l_lo.checked_add(r_lo)
                    && cand_lo <= max_allowed
                    && cand_lo > self.u64_lo[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: true,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_lo_step,
                        right_step: r_lo_step,
                        bound_bits: cand_lo,
                    });
                    self.u64_lo[res] = cand_lo;
                    self.u64_lo_step[res] = step_id;
                    changed = true;
                }
            } else {
                if let Some(cand_hi) = l_hi.checked_sub(r_lo)
                    && cand_hi <= max_allowed
                    && cand_hi < self.u64_hi[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: false,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_hi_step,
                        right_step: r_lo_step,
                        bound_bits: cand_hi,
                    });
                    self.u64_hi[res] = cand_hi;
                    self.u64_hi_step[res] = step_id;
                    changed = true;
                }
                if let Some(cand_lo) = l_lo.checked_sub(r_hi)
                    && cand_lo <= max_allowed
                    && cand_lo > self.u64_lo[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: false,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_lo_step,
                        right_step: r_hi_step,
                        bound_bits: cand_lo,
                    });
                    self.u64_lo[res] = cand_lo;
                    self.u64_lo_step[res] = step_id;
                    changed = true;
                }
            }
        }
        changed
    }

    fn propagate_arith_defs_i64(&mut self) -> bool {
        let mut changed = false;
        for def_index in 0..self.arith_defs_i64.len() {
            let row = self.arith_defs_i64[def_index];
            let res = row.result_slot as usize;
            let min_allowed = self.slot_min_i64(res);
            let max_allowed = self.slot_max_i64(res);
            let (l_lo, l_hi, l_lo_step, l_hi_step) = match row.left_op {
                ArithOperand::Slot(slot) => {
                    let idx = slot as usize;
                    (
                        self.i64_lo[idx],
                        self.i64_hi[idx],
                        self.i64_lo_step[idx],
                        self.i64_hi_step[idx],
                    )
                }
                ArithOperand::LiteralI64(val) => (val, val, EMPTY_SLOT, EMPTY_SLOT),
                ArithOperand::LiteralU64(_) => continue,
            };
            let (r_lo, r_hi, r_lo_step, r_hi_step) = match row.right_op {
                ArithOperand::Slot(slot) => {
                    let idx = slot as usize;
                    (
                        self.i64_lo[idx],
                        self.i64_hi[idx],
                        self.i64_lo_step[idx],
                        self.i64_hi_step[idx],
                    )
                }
                ArithOperand::LiteralI64(val) => (val, val, EMPTY_SLOT, EMPTY_SLOT),
                ArithOperand::LiteralU64(_) => continue,
            };
            if row.is_add {
                if let Some(cand_hi) = l_hi.checked_add(r_hi)
                    && cand_hi >= min_allowed
                    && cand_hi <= max_allowed
                    && cand_hi < self.i64_hi[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: true,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_hi_step,
                        right_step: r_hi_step,
                        bound_bits: cand_hi as u64,
                    });
                    self.i64_hi[res] = cand_hi;
                    self.i64_hi_step[res] = step_id;
                    changed = true;
                }
                if let Some(cand_lo) = l_lo.checked_add(r_lo)
                    && cand_lo >= min_allowed
                    && cand_lo <= max_allowed
                    && cand_lo > self.i64_lo[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: true,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_lo_step,
                        right_step: r_lo_step,
                        bound_bits: cand_lo as u64,
                    });
                    self.i64_lo[res] = cand_lo;
                    self.i64_lo_step[res] = step_id;
                    changed = true;
                }
            } else {
                if let Some(cand_hi) = l_hi.checked_sub(r_lo)
                    && cand_hi >= min_allowed
                    && cand_hi <= max_allowed
                    && cand_hi < self.i64_hi[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: false,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_hi_step,
                        right_step: r_lo_step,
                        bound_bits: cand_hi as u64,
                    });
                    self.i64_hi[res] = cand_hi;
                    self.i64_hi_step[res] = step_id;
                    changed = true;
                }
                if let Some(cand_lo) = l_lo.checked_sub(r_hi)
                    && cand_lo >= min_allowed
                    && cand_lo <= max_allowed
                    && cand_lo > self.i64_lo[res]
                {
                    let step_id = self.steps.len() as u32;
                    self.steps.push(BoundStep::ArithDef {
                        axiom_index: row.axiom_index,
                        is_add: false,
                        left_op: row.left_op,
                        right_op: row.right_op,
                        left_step: l_lo_step,
                        right_step: r_hi_step,
                        bound_bits: cand_lo as u64,
                    });
                    self.i64_lo[res] = cand_lo;
                    self.i64_lo_step[res] = step_id;
                    changed = true;
                }
            }
        }
        changed
    }

    /// Lazily reconstructs a kernel `ProofNode` for a `BoundStep` chain on `slot`.
    /// Guaranteed acyclic because every `parent_step` was appended strictly before
    /// the child step (`parent_step < step_id`).
    fn materialize_slot_bound<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        slot: u32,
        direction: Direction,
        step_id: u32,
        expected_literal: IntegerValue,
    ) -> Option<ProofNode> {
        let slot_index = slot as usize;
        let integer = self.slot_types[slot_index];
        let subject = ScalarTerm::value(
            self.slot_value_ids[slot_index],
            ScalarType::Integer(integer),
        );
        let literal_term = ScalarTerm::integer(integer, expected_literal).ok()?;
        let conclusion = Prover::oriented(&subject, literal_term, direction);

        if step_id == EMPTY_SLOT {
            return inputs.checked(conclusion, PrimitiveJudgment::IntegerCarrierBound);
        }

        let step_record = self.steps[step_id as usize];
        match step_record {
            BoundStep::Direct { premise_id, .. } => {
                let mut proof = (*self.materialize_premise(premise_id, props)).clone();
                if let Proposition::Equal(left, _) = &proof.conclusion {
                    if (left == &subject) != (direction == Direction::Upper) {
                        proof = flip(proof).ok()?;
                    }
                    proof = weaken(proof).ok()?;
                } else if matches!(proof.conclusion, Proposition::LessThan(..)) {
                    proof = node(
                        conclusion.clone(),
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Arc::new(proof),
                        },
                    );
                }
                (proof.conclusion == conclusion).then_some(proof)
            }
            BoundStep::RelUpper {
                premise_id,
                edge_kind,
                right_slot,
                parent_step,
                bound_bits,
            } => {
                if direction != Direction::Upper {
                    return None;
                }
                let relation = self.materialize_relation(inputs, props, edge_kind, premise_id)?;
                let strict = matches!(relation.conclusion, Proposition::LessThan(..));
                let parent_literal = if self.slot_kind[slot_index] == 0 {
                    let parent_val = if strict {
                        bound_bits.checked_add(1)?
                    } else {
                        bound_bits
                    };
                    IntegerValue::Unsigned(u128::from(parent_val))
                } else {
                    let signed_bound = bound_bits as i64;
                    let parent_val = if strict {
                        signed_bound.checked_add(1)?
                    } else {
                        signed_bound
                    };
                    IntegerValue::Signed(i128::from(parent_val))
                };
                let parent_proof = self.materialize_slot_bound(
                    inputs,
                    props,
                    right_slot,
                    Direction::Upper,
                    parent_step,
                    parent_literal,
                )?;
                let mut chained = chain(relation, parent_proof).ok()?;
                if matches!(chained.conclusion, Proposition::LessThan(..)) {
                    chained = node(
                        conclusion.clone(),
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Arc::new(chained),
                        },
                    );
                }
                (chained.conclusion == conclusion).then_some(chained)
            }
            BoundStep::RelLower {
                premise_id,
                edge_kind,
                left_slot,
                parent_step,
                bound_bits,
            } => {
                if direction != Direction::Lower {
                    return None;
                }
                let relation = self.materialize_relation(inputs, props, edge_kind, premise_id)?;
                let strict = matches!(relation.conclusion, Proposition::LessThan(..));
                let parent_literal = if self.slot_kind[slot_index] == 0 {
                    let parent_val = if strict {
                        bound_bits.checked_sub(1)?
                    } else {
                        bound_bits
                    };
                    IntegerValue::Unsigned(u128::from(parent_val))
                } else {
                    let signed_bound = bound_bits as i64;
                    let parent_val = if strict {
                        signed_bound.checked_sub(1)?
                    } else {
                        signed_bound
                    };
                    IntegerValue::Signed(i128::from(parent_val))
                };
                let parent_proof = self.materialize_slot_bound(
                    inputs,
                    props,
                    left_slot,
                    Direction::Lower,
                    parent_step,
                    parent_literal,
                )?;
                let mut chained = chain(parent_proof, relation).ok()?;
                if matches!(chained.conclusion, Proposition::LessThan(..)) {
                    chained = node(
                        conclusion.clone(),
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Arc::new(chained),
                        },
                    );
                }
                (chained.conclusion == conclusion).then_some(chained)
            }
            BoundStep::ArithDef {
                axiom_index,
                is_add,
                left_op,
                right_op,
                left_step,
                right_step,
                ..
            } => {
                let right_dir = if is_add {
                    direction
                } else {
                    direction.opposite()
                };
                let left_proof = self.materialize_arith_operand_bound(
                    inputs, props, left_op, direction, left_step,
                )?;
                let right_proof = self.materialize_arith_operand_bound(
                    inputs, props, right_op, right_dir, right_step,
                )?;
                let rule = if is_add {
                    ProofRule::IntegerExactAddDefinitionBound {
                        left_bound: Arc::new(left_proof),
                        right_bound: Arc::new(right_proof),
                        definition_axiom: axiom_index as usize,
                    }
                } else {
                    ProofRule::IntegerExactSubtractDefinitionBound {
                        left_bound: Arc::new(left_proof),
                        right_bound: Arc::new(right_proof),
                        definition_axiom: axiom_index as usize,
                    }
                };
                Some(node(conclusion, rule))
            }
        }
    }

    fn materialize_arith_operand_bound<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        operand: ArithOperand,
        direction: Direction,
        step_id: u32,
    ) -> Option<ProofNode> {
        match operand {
            ArithOperand::LiteralU64(_) | ArithOperand::LiteralI64(_) => {
                Some(primitive(Proposition::Truth, PrimitiveJudgment::Truth))
            }
            ArithOperand::Slot(slot) => {
                let expected = self.step_bound_literal(slot, direction, step_id)?;
                self.materialize_slot_bound(inputs, props, slot, direction, step_id, expected)
            }
        }
    }

    fn step_bound_literal(
        &self,
        slot: u32,
        direction: Direction,
        step_id: u32,
    ) -> Option<IntegerValue> {
        let slot_index = slot as usize;
        let integer = self.slot_types[slot_index];
        if step_id == EMPTY_SLOT {
            return match direction {
                Direction::Upper => integer.maximum_value(),
                Direction::Lower => integer.minimum_value(),
            };
        }
        let bound_bits = match self.steps[step_id as usize] {
            BoundStep::Direct { bound_bits, .. }
            | BoundStep::RelUpper { bound_bits, .. }
            | BoundStep::RelLower { bound_bits, .. }
            | BoundStep::ArithDef { bound_bits, .. } => bound_bits,
        };
        if self.slot_kind[slot_index] == 0 {
            Some(IntegerValue::Unsigned(u128::from(bound_bits)))
        } else if self.slot_kind[slot_index] == 1 {
            Some(IntegerValue::Signed(i128::from(bound_bits as i64)))
        } else {
            None
        }
    }

    fn term_endpoint(
        &self,
        inputs: Inputs<'_>,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Option<(IntegerValue, Option<(u32, u32)>)> {
        if let ScalarTerm::Integer { scalar_type, value } = *term {
            return scalar_type.admits(value).then_some((value, None));
        }
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } = *term
        else {
            return None;
        };
        if integer.is_address()
            || inputs.values.scalar_type(id) != Some(ScalarType::Integer(integer))
        {
            return None;
        }
        if let Some(slot) = self.value_slot(id) {
            let idx = slot as usize;
            if self.slot_kind[idx] == 0 {
                let (val, step_id) = match direction {
                    Direction::Upper => (self.u64_hi[idx], self.u64_hi_step[idx]),
                    Direction::Lower => (self.u64_lo[idx], self.u64_lo_step[idx]),
                };
                return Some((
                    IntegerValue::Unsigned(u128::from(val)),
                    Some((slot, step_id)),
                ));
            }
            if self.slot_kind[idx] == 1 {
                let (val, step_id) = match direction {
                    Direction::Upper => (self.i64_hi[idx], self.i64_hi_step[idx]),
                    Direction::Lower => (self.i64_lo[idx], self.i64_lo_step[idx]),
                };
                return Some((IntegerValue::Signed(i128::from(val)), Some((slot, step_id))));
            }
        }
        let carrier_lit = match direction {
            Direction::Upper => integer.maximum_value()?,
            Direction::Lower => integer.minimum_value()?,
        };
        Some((carrier_lit, None))
    }

    fn materialize_term_bound<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        term: &ScalarTerm,
        direction: Direction,
        literal: IntegerValue,
        slot_step: Option<(u32, u32)>,
    ) -> Option<ProofNode> {
        if let Some((slot, step_id)) = slot_step {
            return self.materialize_slot_bound(inputs, props, slot, direction, step_id, literal);
        }
        let integer = term.scalar_type().as_integer()?;
        let literal_term = ScalarTerm::integer(integer, literal).ok()?;
        let conclusion = Prover::oriented(term, literal_term, direction);
        let judgment = if matches!(term, ScalarTerm::Value { .. }) {
            PrimitiveJudgment::IntegerCarrierBound
        } else {
            PrimitiveJudgment::ClosedIntegerRelation
        };
        inputs.checked(conclusion, judgment)
    }

    fn ensure_relational_csr(&mut self) {
        if self.csr_built {
            return;
        }
        self.csr_built = true;
        let node_count = self.slot_value_ids.len();
        self.csr_offsets.clear();
        self.csr_offsets.resize(node_count + 1, 0);
        for &left in &self.rel_u64.left_slots {
            self.csr_offsets[left as usize + 1] += 1;
        }
        for &left in &self.rel_i64.left_slots {
            self.csr_offsets[left as usize + 1] += 1;
        }
        for node_index in 0..node_count {
            self.csr_offsets[node_index + 1] += self.csr_offsets[node_index];
        }
        let total_edges = self.csr_offsets[node_count] as usize;
        self.csr_edges.clear();
        self.csr_edges.resize(
            total_edges,
            CompactAdjEdge {
                to_slot: 0,
                strict: 0,
                edge_kind: 0,
                premise_id: 0,
            },
        );
        for edge_index in 0..self.rel_u64.left_slots.len() {
            let from = self.rel_u64.left_slots[edge_index] as usize;
            let write_pos = self.csr_offsets[from] as usize;
            self.csr_edges[write_pos] = CompactAdjEdge {
                to_slot: self.rel_u64.right_slots[edge_index],
                strict: self.rel_u64.strict_flags[edge_index],
                edge_kind: self.rel_u64.edge_kinds[edge_index],
                premise_id: self.rel_u64.premise_ids[edge_index],
            };
            self.csr_offsets[from] = (write_pos + 1) as u32;
        }
        for edge_index in 0..self.rel_i64.left_slots.len() {
            let from = self.rel_i64.left_slots[edge_index] as usize;
            let write_pos = self.csr_offsets[from] as usize;
            self.csr_edges[write_pos] = CompactAdjEdge {
                to_slot: self.rel_i64.right_slots[edge_index],
                strict: self.rel_i64.strict_flags[edge_index],
                edge_kind: self.rel_i64.edge_kinds[edge_index],
                premise_id: self.rel_i64.premise_ids[edge_index],
            };
            self.csr_offsets[from] = (write_pos + 1) as u32;
        }
        self.csr_offsets.copy_within(0..node_count, 1);
        self.csr_offsets[0] = 0;
    }

    fn ensure_eq_csr(&mut self) {
        if self.eq_csr_built {
            return;
        }
        self.eq_csr_built = true;
        let node_count = self.slot_value_ids.len();
        self.eq_csr_offsets.clear();
        self.eq_csr_offsets.resize(node_count + 1, 0);
        for edge in &self.eq_raw_edges {
            self.eq_csr_offsets[edge.from_slot as usize + 1] += 1;
        }
        for node_index in 0..node_count {
            self.eq_csr_offsets[node_index + 1] += self.eq_csr_offsets[node_index];
        }
        let total_edges = self.eq_csr_offsets[node_count] as usize;
        self.eq_csr_edges.clear();
        self.eq_csr_edges.resize(
            total_edges,
            EqAdjEdge {
                to_slot: 0,
                premise_id: 0,
                reverse: false,
            },
        );
        for edge in &self.eq_raw_edges {
            let from = edge.from_slot as usize;
            let write_pos = self.eq_csr_offsets[from] as usize;
            self.eq_csr_edges[write_pos] = EqAdjEdge {
                to_slot: edge.to_slot,
                premise_id: edge.premise_id,
                reverse: edge.reverse,
            };
            self.eq_csr_offsets[from] = (write_pos + 1) as u32;
        }
        self.eq_csr_offsets.copy_within(0..node_count, 1);
        self.eq_csr_offsets[0] = 0;
    }

    fn chain_eq_path(
        &mut self,
        props: &[&Proposition],
        start_slot: u32,
        end_slot: u32,
    ) -> Option<ProofNode> {
        let mut path_edges = Vec::with_capacity(MAX_BFS_DEPTH);
        let mut cur = end_slot;
        while cur != start_slot {
            let (prev_slot, edge) = self.eq_bfs_parent[cur as usize];
            if prev_slot == EMPTY_SLOT {
                return None;
            }
            path_edges.push(edge);
            cur = prev_slot;
        }
        path_edges.reverse();
        let mut acc: Option<ProofNode> = None;
        for edge in path_edges {
            let mut step_node = (*self.materialize_premise(edge.premise_id, props)).clone();
            if edge.reverse {
                step_node = flip(step_node).ok()?;
            }
            acc = Some(match acc {
                None => step_node,
                Some(prev) => {
                    let (Proposition::Equal(left, _), Proposition::Equal(_, right)) =
                        (&prev.conclusion, &step_node.conclusion)
                    else {
                        return None;
                    };
                    node(
                        Proposition::Equal(left.clone(), right.clone()),
                        ProofRule::EqualityTransitivity {
                            left_equals_middle: Arc::new(prev),
                            middle_equals_right: Arc::new(step_node),
                        },
                    )
                }
            });
        }
        acc
    }

    /// Arbitrary-length BFS over `Value == Value` edges (up to `MAX_BFS_DEPTH` hops).
    fn prove_value_equality_bfs(
        &mut self,
        props: &[&Proposition],
        start_slot: u32,
        target_slot: u32,
    ) -> Option<ProofNode> {
        if start_slot == target_slot || self.eq_raw_edges.is_empty() {
            return None;
        }
        self.ensure_eq_csr();
        let node_count = self.slot_value_ids.len();
        self.eq_bfs_visited.clear();
        self.eq_bfs_visited.resize(node_count, 0);
        self.eq_bfs_parent.clear();
        self.eq_bfs_parent.resize(
            node_count,
            (
                EMPTY_SLOT,
                EqAdjEdge {
                    to_slot: 0,
                    premise_id: 0,
                    reverse: false,
                },
            ),
        );
        self.eq_bfs_queue.clear();
        self.eq_bfs_visited[start_slot as usize] = 1;
        self.eq_bfs_queue.push((start_slot, 0));

        let mut head = 0usize;
        let mut found = false;
        while head < self.eq_bfs_queue.len() {
            let (current, depth) = self.eq_bfs_queue[head];
            head += 1;
            if usize::from(depth) >= MAX_BFS_DEPTH {
                continue;
            }
            let start = self.eq_csr_offsets[current as usize] as usize;
            let end = self.eq_csr_offsets[current as usize + 1] as usize;
            for edge_pos in start..end {
                let edge = self.eq_csr_edges[edge_pos];
                let next_slot = edge.to_slot;
                if self.eq_bfs_visited[next_slot as usize] != 0 {
                    continue;
                }
                self.eq_bfs_visited[next_slot as usize] = 1;
                self.eq_bfs_parent[next_slot as usize] = (current, edge);
                if next_slot == target_slot {
                    found = true;
                    break;
                }
                self.eq_bfs_queue.push((next_slot, depth + 1));
            }
            if found {
                break;
            }
        }
        if !found {
            return None;
        }
        self.chain_eq_path(props, start_slot, target_slot)
    }

    /// Arbitrary-length BFS from `start_slot` searching for any connected value
    /// `mid` equated directly with `target_term` (e.g. `Boolean`, `Integer`,
    /// `ExactIntegerAdd`, `StructuralRead`), chaining `EqualityTransitivity`.
    fn prove_value_to_term_equality_bfs(
        &mut self,
        props: &[&Proposition],
        start_slot: u32,
        target_term: &ScalarTerm,
    ) -> Option<ProofNode> {
        // The caller has already checked both orientations of the direct
        // equality. Any remaining path needs a value-to-value edge.
        if self.nonval_eqs.is_empty() || self.eq_raw_edges.is_empty() {
            return None;
        }
        self.ensure_eq_csr();
        let node_count = self.slot_value_ids.len();
        self.eq_bfs_visited.clear();
        self.eq_bfs_visited.resize(node_count, 0);
        self.eq_bfs_parent.clear();
        self.eq_bfs_parent.resize(
            node_count,
            (
                EMPTY_SLOT,
                EqAdjEdge {
                    to_slot: 0,
                    premise_id: 0,
                    reverse: false,
                },
            ),
        );
        self.eq_bfs_queue.clear();
        self.eq_bfs_visited[start_slot as usize] = 1;
        self.eq_bfs_queue.push((start_slot, 0));

        let mut head = 0usize;
        let mut winning: Option<(u32, u32, bool)> = None;
        while head < self.eq_bfs_queue.len() {
            let (current, depth) = self.eq_bfs_queue[head];
            head += 1;

            let mut link = self.slot_nonval_head[current as usize];
            while link != EMPTY_SLOT {
                let entry = self.nonval_eqs[link as usize];
                if let Proposition::Equal(eq_left, eq_right) = props[entry.premise_id as usize] {
                    let other = if entry.value_on_left {
                        eq_right
                    } else {
                        eq_left
                    };
                    if other == target_term {
                        winning = Some((current, entry.premise_id, entry.value_on_left));
                        break;
                    }
                }
                link = entry.next;
            }
            if winning.is_some() {
                break;
            }
            if usize::from(depth) >= MAX_BFS_DEPTH {
                continue;
            }
            let start = self.eq_csr_offsets[current as usize] as usize;
            let end = self.eq_csr_offsets[current as usize + 1] as usize;
            for edge_pos in start..end {
                let edge = self.eq_csr_edges[edge_pos];
                let next_slot = edge.to_slot;
                if self.eq_bfs_visited[next_slot as usize] != 0 {
                    continue;
                }
                self.eq_bfs_visited[next_slot as usize] = 1;
                self.eq_bfs_parent[next_slot as usize] = (current, edge);
                self.eq_bfs_queue.push((next_slot, depth + 1));
            }
        }

        let (mid_slot, leaf_premise_id, value_on_left) = winning?;
        let mut leaf_node = (*self.materialize_premise(leaf_premise_id, props)).clone();
        if !value_on_left {
            leaf_node = flip(leaf_node).ok()?;
        }
        if mid_slot == start_slot {
            return Some(leaf_node);
        }
        let prefix = self.chain_eq_path(props, start_slot, mid_slot)?;
        let (Proposition::Equal(left, _), Proposition::Equal(_, right)) =
            (&prefix.conclusion, &leaf_node.conclusion)
        else {
            return None;
        };
        Some(node(
            Proposition::Equal(left.clone(), right.clone()),
            ProofRule::EqualityTransitivity {
                left_equals_middle: Arc::new(prefix),
                middle_equals_right: Arc::new(leaf_node),
            },
        ))
    }

    /// Finds a short directed path `start_slot ~> target_slot` in the relational
    /// CSR graph (`<=`, `<`, `==`), requiring at least one strict edge when
    /// `need_strict` is true, and materializes the chained transitivity proof.
    fn prove_relational_bfs(
        &mut self,
        inputs: Inputs<'_>,
        props: &[&Proposition],
        start_slot: u32,
        target_slot: u32,
        need_strict: bool,
    ) -> Option<ProofNode> {
        if start_slot == target_slot {
            return None;
        }
        self.ensure_relational_csr();
        let node_count = self.slot_value_ids.len();
        let state_count = node_count * 2;
        self.bfs_visited.clear();
        self.bfs_visited.resize(state_count, 0);
        self.bfs_parent.clear();
        self.bfs_parent.resize(
            state_count,
            (
                EMPTY_SLOT,
                0,
                CompactAdjEdge {
                    to_slot: 0,
                    strict: 0,
                    edge_kind: 0,
                    premise_id: 0,
                },
            ),
        );
        self.bfs_queue.clear();
        self.bfs_visited[start_slot as usize * 2] = 1;
        self.bfs_queue.push((start_slot, 0, 0));

        let mut head = 0usize;
        let mut winning_state: Option<(u32, u8)> = None;
        while head < self.bfs_queue.len() {
            let (current_slot, strict_seen, depth) = self.bfs_queue[head];
            head += 1;
            if usize::from(depth) >= MAX_BFS_DEPTH {
                continue;
            }
            let start = self.csr_offsets[current_slot as usize] as usize;
            let end = self.csr_offsets[current_slot as usize + 1] as usize;
            for edge_pos in start..end {
                let edge = self.csr_edges[edge_pos];
                let next_strict = strict_seen | edge.strict;
                let state_index = edge.to_slot as usize * 2 + usize::from(next_strict);
                if self.bfs_visited[state_index] != 0 {
                    continue;
                }
                self.bfs_visited[state_index] = 1;
                self.bfs_parent[state_index] = (current_slot, strict_seen, edge);
                if edge.to_slot == target_slot && (!need_strict || next_strict != 0) {
                    winning_state = Some((target_slot, next_strict));
                    break;
                }
                self.bfs_queue.push((edge.to_slot, next_strict, depth + 1));
            }
            if winning_state.is_some() {
                break;
            }
        }

        let (mut cur_slot, mut cur_strict) = winning_state?;
        let mut path_edges = Vec::with_capacity(MAX_BFS_DEPTH);
        while cur_slot != start_slot || cur_strict != 0 {
            let state_index = cur_slot as usize * 2 + usize::from(cur_strict);
            let (prev_slot, prev_strict, edge) = self.bfs_parent[state_index];
            if prev_slot == EMPTY_SLOT {
                return None;
            }
            path_edges.push(edge);
            cur_slot = prev_slot;
            cur_strict = prev_strict;
        }
        path_edges.reverse();

        let mut acc: Option<ProofNode> = None;
        for edge in path_edges {
            let step_node =
                self.materialize_relation(inputs, props, edge.edge_kind, edge.premise_id)?;
            acc = Some(match acc {
                None => step_node,
                Some(prev) => chain(prev, step_node).ok()?,
            });
        }
        let mut proof = acc?;
        if !need_strict && matches!(proof.conclusion, Proposition::LessThan(..)) {
            proof = weaken(proof).ok()?;
        }
        Some(proof)
    }

    fn materialize_oriented_eq(
        &mut self,
        premise_id: u32,
        value_on_left: bool,
        props: &[&Proposition],
    ) -> Option<Arc<ProofNode>> {
        let raw = self.materialize_premise(premise_id, props);
        if value_on_left {
            Some(raw)
        } else {
            Some(Arc::new(flip_arc(raw).ok()?))
        }
    }

    /// Two values pinned to one typed literal need only transitivity. Use
    /// the head of each slot's existing equality list, in either orientation.
    fn common_literal(
        &mut self,
        props: &[&Proposition],
        left_slot: u32,
        right_slot: u32,
    ) -> Option<ProofNode> {
        let definition = |slot: u32| {
            let entry = *self
                .nonval_eqs
                .get(self.slot_nonval_head[slot as usize] as usize)?;
            let Proposition::Equal(first, second) = props[entry.premise_id as usize] else {
                return None;
            };
            let (subject, literal) = if entry.value_on_left {
                (first, second)
            } else {
                (second, first)
            };
            (matches!(literal, ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. })
                && subject.scalar_type() == literal.scalar_type())
            .then_some((entry, subject, literal))
        };
        let (first, left, left_literal) = definition(left_slot)?;
        let (second, right, right_literal) = definition(right_slot)?;
        if left_literal != right_literal {
            return None;
        }
        Some(node(
            Proposition::Equal(left.clone(), right.clone()),
            ProofRule::EqualityTransitivity {
                left_equals_middle: self.materialize_oriented_eq(
                    first.premise_id,
                    first.value_on_left,
                    props,
                )?,
                middle_equals_right: self.materialize_oriented_eq(
                    second.premise_id,
                    !second.value_on_left,
                    props,
                )?,
            },
        ))
    }

    fn checked_transport(
        inputs: Inputs<'_>,
        premise: ProofNode,
        equality: Arc<ProofNode>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let checked =
            CheckedValueEquations::check(inputs.context, std::iter::once(&equality.conclusion))
                .ok()?;
        let original = checked.denotation(&premise.conclusion).ok()?;
        let target = checked.denotation(goal).ok()?;
        if original != target {
            return None;
        }
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(premise),
                equalities: vec![equality],
            },
        ))
    }

    /// Proves `ExactIntegerSubtract(a, b) <= right` for unsigned `integer` when
    /// `a <= right` holds (via `0 <= b` translated by `a - b` to `a - b <= a <= right`).
    fn prove_unsigned_sub_le<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        integer: IntegerType,
        minuend: &ScalarTerm,
        subtrahend: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        if integer.sign() != IntegerSign::Unsigned || integer.is_address() {
            return None;
        }
        let a_le_right_goal = Proposition::LessOrEqual(minuend.clone(), right.clone());
        let a_le_right = self.prove_order(
            inputs,
            props,
            &a_le_right_goal,
            minuend,
            right,
            false,
            HINT_NONE,
        )?;
        let zero_term = ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).ok()?;
        let zero_le_b_goal = Proposition::LessOrEqual(zero_term, subtrahend.clone());
        let zero_le_b = if matches!(subtrahend, ScalarTerm::Value { .. }) {
            inputs.checked(
                zero_le_b_goal.clone(),
                PrimitiveJudgment::IntegerCarrierBound,
            )?
        } else if matches!(subtrahend, ScalarTerm::Integer { .. }) {
            inputs.checked(
                zero_le_b_goal.clone(),
                PrimitiveJudgment::ClosedIntegerRelation,
            )?
        } else {
            return None;
        };
        let lifted_zero_le_b = proof_admission::lift_fixed_integer_relation(&zero_le_b_goal)?;
        let lifted_a_le_right = proof_admission::lift_fixed_integer_relation(&a_le_right_goal)?;
        let Proposition::IntegerMathLessOrEqual(zero_math, b_math) = &lifted_zero_le_b else {
            return None;
        };
        let Proposition::IntegerMathLessOrEqual(a_math, right_math) = &lifted_a_le_right else {
            return None;
        };
        let zero_le_b_math = proof_admission::restate_integer_relation(
            lifted_zero_le_b.clone(),
            zero_le_b,
            inputs.assumptions.len(),
        );
        let a_le_right_math = proof_admission::restate_integer_relation(
            lifted_a_le_right.clone(),
            a_le_right,
            inputs.assumptions.len(),
        );
        let diff_math =
            IntegerMathTerm::Subtract(Box::new(a_math.clone()), Box::new(b_math.clone()));
        let trans_left =
            IntegerMathTerm::Add(Box::new(zero_math.clone()), Box::new(diff_math.clone()));
        let trans_right =
            IntegerMathTerm::Add(Box::new(b_math.clone()), Box::new(diff_math.clone()));
        let left_eq = inputs.checked(
            sorted_math_equal(trans_left.clone(), diff_math.clone()),
            PrimitiveJudgment::ClosedIntegerRelation,
        )?;
        let right_eq = inputs.checked(
            sorted_math_equal(trans_right.clone(), a_math.clone()),
            PrimitiveJudgment::ClosedIntegerRelation,
        )?;
        let diff_le_a = MathematicalOrderTranslation {
            addend: diff_math.clone(),
            translated_conclusion: Proposition::IntegerMathLessOrEqual(
                trans_left,
                trans_right.clone(),
            ),
            left_substituted_conclusion: Proposition::IntegerMathLessOrEqual(
                diff_math.clone(),
                trans_right,
            ),
            goal: Proposition::IntegerMathLessOrEqual(diff_math.clone(), a_math.clone()),
            left_equality: left_eq,
            right_equality: right_eq,
        }
        .apply(zero_le_b_math);
        let diff_le_right_math = chain_math(diff_le_a, a_le_right_math)?;
        let sub_term =
            ScalarTerm::exact_integer_subtract(integer, minuend.clone(), subtrahend.clone())
                .ok()?;
        let target_goal = Proposition::LessOrEqual(sub_term, right.clone());
        if lift_exact_integer_order(&target_goal).as_ref() != Some(&diff_le_right_math.conclusion) {
            return None;
        }
        let unchanged = primitive(
            Proposition::IntegerMathEqual(right_math.clone(), right_math.clone()),
            PrimitiveJudgment::ReflexiveEquality,
        );
        Some(node(
            target_goal,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(diff_le_right_math),
                equality: Arc::new(unchanged),
                endpoint: 1,
            },
        ))
    }

    /// Proves `left <= right` via all-premise `ValueEqualityTransport`:
    /// - direct premise `expr <= right` / `expr < right`,
    /// - discrete successor `left == pred + 1 && pred < right`,
    /// - difference translation `left == a + b && a <= d && d == right - b` (or symmetric),
    /// - unsigned subtraction bound `left == a - b && a <= right`.
    fn prove_order_via_expr_def<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        let integer = left.scalar_type().as_integer()?;
        // 1. Transport on `left` when `left` is defined by an arithmetic expression.
        if let ScalarTerm::Value { id: left_id, .. } = left
            && let Some(left_slot) = self.value_slot(*left_id)
            && let Some(def_link) = self.slot_expr_def[left_slot as usize]
            && let Proposition::Equal(def_left, def_right) = props[def_link.premise_id as usize]
        {
            let expr = if def_link.value_on_left {
                def_right
            } else {
                def_left
            };
            // 1a. Direct premise `expr <= right` or `expr < right`.
            let direct_prop = if strict {
                Proposition::LessThan(expr.clone(), right.clone())
            } else {
                Proposition::LessOrEqual(expr.clone(), right.clone())
            };
            if let Some(pid) = self.find_exact_premise(&direct_prop, props) {
                let prem = (*self.materialize_premise(pid, props)).clone();
                let eq = self.materialize_oriented_eq(
                    def_link.premise_id,
                    def_link.value_on_left,
                    props,
                )?;
                if let Some(transported) = Self::checked_transport(inputs, prem, eq, goal) {
                    return Some(transported);
                }
            }
            if !strict {
                let strict_prop = Proposition::LessThan(expr.clone(), right.clone());
                if let Some(pid) = self.find_exact_premise(&strict_prop, props) {
                    let prem = weaken((*self.materialize_premise(pid, props)).clone()).ok()?;
                    let eq = self.materialize_oriented_eq(
                        def_link.premise_id,
                        def_link.value_on_left,
                        props,
                    )?;
                    if let Some(transported) = Self::checked_transport(inputs, prem, eq, goal) {
                        return Some(transported);
                    }
                }
            }

            // 1b. Discrete successor `left == pred + 1 && pred < right => left <= right`
            // (works for assumptions, flattened conjuncts, AND axioms).
            if !strict && let Some(inc) = self.slot_inc_def[left_slot as usize] {
                let pred_term = ScalarTerm::value(
                    self.slot_value_ids[inc.pred_slot as usize],
                    ScalarType::Integer(integer),
                );
                let strict_goal = Proposition::LessThan(pred_term.clone(), right.clone());
                if let Some(strict_proof) = self.prove_order(
                    inputs,
                    props,
                    &strict_goal,
                    &pred_term,
                    right,
                    false,
                    HINT_NONE,
                ) && let Some(lifted_strict) =
                    proof_admission::lift_fixed_integer_relation(&strict_goal)
                    && let Proposition::IntegerMathLessThan(pred_math, right_math) = &lifted_strict
                {
                    let succ_math = IntegerMathTerm::Add(
                        Box::new(pred_math.clone()),
                        Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                    );
                    let discrete = node(
                        Proposition::IntegerMathLessOrEqual(succ_math.clone(), right_math.clone()),
                        ProofRule::IntegerOrderDiscreteness {
                            relation: Arc::new(strict_proof),
                        },
                    );
                    let one_term = ScalarTerm::integer(
                        integer,
                        match integer.sign() {
                            IntegerSign::Unsigned => IntegerValue::Unsigned(1),
                            IntegerSign::Signed => IntegerValue::Signed(1),
                        },
                    )
                    .ok()?;
                    let add_term =
                        ScalarTerm::exact_integer_add(integer, pred_term, one_term).ok()?;
                    let unchanged = primitive(
                        Proposition::IntegerMathEqual(succ_math.clone(), succ_math),
                        PrimitiveJudgment::ReflexiveEquality,
                    );
                    let unfolded = Proposition::LessOrEqual(add_term, right.clone());
                    if lift_exact_integer_order(&unfolded).as_ref() != Some(&discrete.conclusion) {
                        return None;
                    }
                    let substituted = node(
                        unfolded,
                        ProofRule::IntegerOrderSubstitution {
                            relation: Arc::new(discrete),
                            equality: Arc::new(unchanged),
                            endpoint: 0,
                        },
                    );
                    let eq =
                        self.materialize_oriented_eq(inc.premise_id, inc.value_on_left, props)?;
                    if let Some(transported) =
                        Self::checked_transport(inputs, substituted, eq, goal)
                    {
                        return Some(transported);
                    }
                }
            }

            // 1c. Difference-translated sum: `left == a + b` and `d == right - b` with `a <= d`
            // (or `d == right - a` with `b <= d`).
            if !strict
                && let ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left: add_left,
                    right: add_right,
                } = expr
                && *scalar_type == integer
                && let ScalarTerm::Value { id: right_id, .. } = right
                && let Some(right_slot) = self.value_slot(*right_id)
            {
                let sub_count = self.sub_defs.len();
                for sub_index in 0..sub_count {
                    let sub_row = self.sub_defs[sub_index];
                    if sub_row.minuend_slot != right_slot {
                        continue;
                    }
                    let Proposition::Equal(sub_l, sub_r) = props[sub_row.premise_id as usize]
                    else {
                        continue;
                    };
                    let sub_expr = if sub_row.value_on_left { sub_r } else { sub_l };
                    let ScalarTerm::ExactIntegerSubtract {
                        scalar_type: sub_ty,
                        right: sub_rhs,
                        ..
                    } = sub_expr
                    else {
                        continue;
                    };
                    if *sub_ty != integer {
                        continue;
                    }
                    let matched_other = if sub_rhs.as_ref() == add_right.as_ref() {
                        Some((add_left.as_ref(), add_right.as_ref()))
                    } else if sub_rhs.as_ref() == add_left.as_ref() {
                        Some((add_right.as_ref(), add_left.as_ref()))
                    } else {
                        None
                    };
                    let Some((other_operand, cancelled_operand)) = matched_other else {
                        continue;
                    };
                    let diff_term = ScalarTerm::value(
                        self.slot_value_ids[sub_row.result_slot as usize],
                        ScalarType::Integer(integer),
                    );
                    let other_le_diff_goal =
                        Proposition::LessOrEqual(other_operand.clone(), diff_term.clone());
                    if let Some(other_le_diff) = self.prove_order(
                        inputs,
                        props,
                        &other_le_diff_goal,
                        other_operand,
                        &diff_term,
                        false,
                        HINT_NONE,
                    ) {
                        let sub_eq = self.materialize_oriented_eq(
                            sub_row.premise_id,
                            sub_row.value_on_left,
                            props,
                        )?;
                        let unfolded_le =
                            Proposition::LessOrEqual(other_operand.clone(), sub_expr.clone());
                        if let Some(lifted_other_le_diff) =
                            proof_admission::lift_fixed_integer_relation(&other_le_diff_goal)
                            && let Some(lifted_unfolded) = lift_exact_integer_order(&unfolded_le)
                            && let Proposition::IntegerMathLessOrEqual(u_left, u_right) =
                                &lifted_unfolded
                            && let Some(lifted_cancel) =
                                proof_admission::lift_fixed_integer_relation(&Proposition::Equal(
                                    cancelled_operand.clone(),
                                    cancelled_operand.clone(),
                                ))
                            && let Proposition::IntegerMathEqual(addend, _) = &lifted_cancel
                            && let Some(lifted_sum_le) = lift_exact_integer_order(
                                &Proposition::LessOrEqual(expr.clone(), right.clone()),
                            )
                            && let Proposition::IntegerMathLessOrEqual(sum_left, sum_right) =
                                &lifted_sum_le
                        {
                            let lifted_raw = proof_admission::restate_integer_relation(
                                lifted_other_le_diff,
                                other_le_diff,
                                inputs.assumptions.len(),
                            );
                            let Some(lifted_node) = Self::checked_transport(
                                inputs,
                                lifted_raw,
                                sub_eq,
                                &lifted_unfolded,
                            ) else {
                                continue;
                            };
                            let trans_left = IntegerMathTerm::Add(
                                Box::new(u_left.clone()),
                                Box::new(addend.clone()),
                            );
                            let trans_right = IntegerMathTerm::Add(
                                Box::new(u_right.clone()),
                                Box::new(addend.clone()),
                            );
                            if let (Some(left_eq), Some(right_eq)) = (
                                inputs.checked(
                                    sorted_math_equal(trans_left.clone(), sum_left.clone()),
                                    PrimitiveJudgment::ClosedIntegerRelation,
                                ),
                                inputs.checked(
                                    sorted_math_equal(trans_right.clone(), sum_right.clone()),
                                    PrimitiveJudgment::ClosedIntegerRelation,
                                ),
                            ) {
                                let sum_le_right_goal =
                                    Proposition::LessOrEqual(expr.clone(), right.clone());
                                let sum_le_right = MathematicalOrderTranslation {
                                    addend: addend.clone(),
                                    translated_conclusion: Proposition::IntegerMathLessOrEqual(
                                        trans_left,
                                        trans_right.clone(),
                                    ),
                                    left_substituted_conclusion:
                                        Proposition::IntegerMathLessOrEqual(
                                            sum_left.clone(),
                                            trans_right,
                                        ),
                                    goal: sum_le_right_goal,
                                    left_equality: left_eq,
                                    right_equality: right_eq,
                                }
                                .apply(lifted_node);
                                let eq = self.materialize_oriented_eq(
                                    def_link.premise_id,
                                    def_link.value_on_left,
                                    props,
                                )?;
                                if let Some(transported) =
                                    Self::checked_transport(inputs, sum_le_right, eq, goal)
                                {
                                    return Some(transported);
                                }
                            }
                        }
                    }
                }
            }

            // 1d. Unsigned subtraction upper bound: `left == a - b && a <= right => left <= right`.
            if !strict
                && let ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left: minuend,
                    right: subtrahend,
                } = expr
                && *scalar_type == integer
                && let Some(sub_le) =
                    self.prove_unsigned_sub_le(inputs, props, integer, minuend, subtrahend, right)
            {
                let eq = self.materialize_oriented_eq(
                    def_link.premise_id,
                    def_link.value_on_left,
                    props,
                )?;
                if let Some(transported) = Self::checked_transport(inputs, sub_le, eq, goal) {
                    return Some(transported);
                }
            }

            // 1e. Interval bound transport for `left == a + b` when `hi[a] + hi[b] <= lo[right]`
            // (works for both assumptions and axioms via `ValueEqualityTransport`).
            if !strict
                && matches!(
                    expr,
                    ScalarTerm::ExactIntegerAdd { .. } | ScalarTerm::ExactIntegerSubtract { .. }
                )
                && let Some((right_lo, right_src)) =
                    self.term_endpoint(inputs, right, Direction::Lower)
                && let Some(lifted_unfolded) =
                    lift_exact_integer_order(&Proposition::LessOrEqual(expr.clone(), right.clone()))
                && let Proposition::IntegerMathLessOrEqual(expr_math, right_math) = &lifted_unfolded
            {
                let lo_math = IntegerMathTerm::literal(right_lo);
                if let Some(expr_le_lo) = self.arithmetic(inputs, props, expr_math, &lo_math) {
                    let right_lo_term = ScalarTerm::integer(integer, right_lo).ok()?;
                    let expr_le_right_math = if right == &right_lo_term {
                        expr_le_lo
                    } else if let Some(lo_le_right_scalar) = self.materialize_term_bound(
                        inputs,
                        props,
                        right,
                        Direction::Lower,
                        right_lo,
                        right_src,
                    ) && let Some(lifted_lo_le_right) =
                        proof_admission::lift_fixed_integer_relation(&lo_le_right_scalar.conclusion)
                    {
                        let lo_le_right_math = proof_admission::restate_integer_relation(
                            lifted_lo_le_right,
                            lo_le_right_scalar,
                            inputs.assumptions.len(),
                        );
                        chain_math(expr_le_lo, lo_le_right_math)?
                    } else {
                        return None;
                    };
                    let unfolded_goal = Proposition::LessOrEqual(expr.clone(), right.clone());
                    if lift_exact_integer_order(&unfolded_goal).as_ref()
                        == Some(&expr_le_right_math.conclusion)
                    {
                        let unchanged = primitive(
                            Proposition::IntegerMathEqual(right_math.clone(), right_math.clone()),
                            PrimitiveJudgment::ReflexiveEquality,
                        );
                        let lowered = node(
                            unfolded_goal,
                            ProofRule::IntegerOrderSubstitution {
                                relation: Arc::new(expr_le_right_math),
                                equality: Arc::new(unchanged),
                                endpoint: 1,
                            },
                        );
                        let eq = self.materialize_oriented_eq(
                            def_link.premise_id,
                            def_link.value_on_left,
                            props,
                        )?;
                        if let Some(transported) =
                            Self::checked_transport(inputs, lowered, eq, goal)
                        {
                            return Some(transported);
                        }
                    }
                }
            }
        }

        // 2. Direct unsigned subtraction on `left`: `ExactIntegerSubtract(a, b) <= right` from `a <= right`.
        if !strict
            && let ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left: minuend,
                right: subtrahend,
            } = left
            && *scalar_type == integer
            && let Some(sub_le) =
                self.prove_unsigned_sub_le(inputs, props, integer, minuend, subtrahend, right)
            && sub_le.conclusion == *goal
        {
            return Some(sub_le);
        }

        // 3. Direct transport on `right` when `right` is defined by an arithmetic expression.
        if let ScalarTerm::Value { id: right_id, .. } = right
            && let Some(right_slot) = self.value_slot(*right_id)
            && let Some(def_link) = self.slot_expr_def[right_slot as usize]
            && let Proposition::Equal(def_left, def_right) = props[def_link.premise_id as usize]
        {
            let expr = if def_link.value_on_left {
                def_right
            } else {
                def_left
            };
            let direct_prop = if strict {
                Proposition::LessThan(left.clone(), expr.clone())
            } else {
                Proposition::LessOrEqual(left.clone(), expr.clone())
            };
            if let Some(pid) = self.find_exact_premise(&direct_prop, props) {
                let prem = (*self.materialize_premise(pid, props)).clone();
                let eq = self.materialize_oriented_eq(
                    def_link.premise_id,
                    def_link.value_on_left,
                    props,
                )?;
                if let Some(transported) = Self::checked_transport(inputs, prem, eq, goal) {
                    return Some(transported);
                }
            }
            if !strict {
                let strict_prop = Proposition::LessThan(left.clone(), expr.clone());
                if let Some(pid) = self.find_exact_premise(&strict_prop, props) {
                    let prem = weaken((*self.materialize_premise(pid, props)).clone()).ok()?;
                    let eq = self.materialize_oriented_eq(
                        def_link.premise_id,
                        def_link.value_on_left,
                        props,
                    )?;
                    if let Some(transported) = Self::checked_transport(inputs, prem, eq, goal) {
                        return Some(transported);
                    }
                }
            }
        }

        None
    }

    fn prove_order<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
        allow_transport: bool,
        simd_hint: u8,
    ) -> Option<ProofNode> {
        let strict = matches!(goal, Proposition::LessThan(..));
        // 1. Direct flattened premise match (or weakened `<` / `==` for `<=`).
        if let Some(premise_id) = self.find_exact_premise(goal, props) {
            return Some((*self.materialize_premise(premise_id, props)).clone());
        }
        let integer = left.scalar_type().as_integer()?;
        if integer.is_address() || right.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        if !strict {
            let strict_prop = Proposition::LessThan(left.clone(), right.clone());
            if let Some(premise_id) = self.find_exact_premise(&strict_prop, props) {
                return weaken_arc(self.materialize_premise(premise_id, props)).ok();
            }
            let eq_prop = Proposition::Equal(left.clone(), right.clone());
            if let Some(premise_id) = self.find_exact_premise(&eq_prop, props) {
                return weaken_arc(self.materialize_premise(premise_id, props)).ok();
            }
            if let Some(premise_id) = self.find_symmetric_equality_premise(left, right, props) {
                return flip_arc(self.materialize_premise(premise_id, props))
                    .and_then(weaken)
                    .ok();
            }
            if left == right {
                let eq = Proposition::Equal(left.clone(), right.clone());
                let refl = inputs.checked(eq, PrimitiveJudgment::ReflexiveEquality)?;
                return weaken(refl).ok();
            }
        }
        if matches!(
            (left, right),
            (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
        ) {
            return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
        }
        if !strict
            && matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                    | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
            )
            && let Some(carrier) =
                inputs.checked(goal.clone(), PrimitiveJudgment::IntegerCarrierBound)
        {
            return Some(carrier);
        }

        self.build_soa_and_propagate(inputs, props);

        // 2. Interval comparison (`hi[left] <= lo[right]` or `hi[left] < lo[right]`).
        if simd_hint != HINT_INTERVAL_FAILED
            && let (Some((high_lit, high_src)), Some((low_lit, low_src))) = (
                self.term_endpoint(inputs, left, Direction::Upper),
                self.term_endpoint(inputs, right, Direction::Lower),
            )
            && let Some(comparison) = integer.compare(high_lit, low_lit)
            && !(comparison.is_gt() || (strict && comparison.is_eq()))
        {
            let high_term = ScalarTerm::integer(integer, high_lit).ok()?;
            let low_term = ScalarTerm::integer(integer, low_lit).ok()?;
            let mut proof = if left == &high_term {
                None
            } else {
                Some(self.materialize_term_bound(
                    inputs,
                    props,
                    left,
                    Direction::Upper,
                    high_lit,
                    high_src,
                )?)
            };
            if comparison.is_lt() {
                let gap = if strict {
                    Proposition::LessThan(high_term, low_term.clone())
                } else {
                    Proposition::LessOrEqual(high_term, low_term.clone())
                };
                let bridge = inputs.checked(gap, PrimitiveJudgment::ClosedIntegerRelation)?;
                proof = Some(if let Some(first) = proof {
                    chain(first, bridge).ok()?
                } else {
                    bridge
                });
            }
            if right != &low_term {
                let last = self.materialize_term_bound(
                    inputs,
                    props,
                    right,
                    Direction::Lower,
                    low_lit,
                    low_src,
                )?;
                proof = Some(if let Some(first) = proof {
                    chain(first, last).ok()?
                } else {
                    last
                });
            }
            if let Some(finished) = proof
                && finished.conclusion == *goal
            {
                return Some(finished);
            }
        }

        // 3. Relational transitivity BFS (`start <= mid && mid <= end => start <= end`).
        if let (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) =
            (left, right)
            && let (Some(left_slot), Some(right_slot)) =
                (self.value_slot(*left_id), self.value_slot(*right_id))
            && let Some(bfs_proof) =
                self.prove_relational_bfs(inputs, props, left_slot, right_slot, strict)
            && bfs_proof.conclusion == *goal
        {
            return Some(bfs_proof);
        }

        // 4. All-premise ValueEqualityTransport, discrete successor, difference translation,
        // and unsigned subtraction bounds.
        if allow_transport
            && let Some(transport_proof) =
                self.prove_order_via_expr_def(inputs, props, goal, left, right, strict)
        {
            return Some(transport_proof);
        }

        None
    }

    fn prove_equality<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        if let Some(premise_id) = self.find_exact_premise(goal, props) {
            return Some((*self.materialize_premise(premise_id, props)).clone());
        }
        if left == right {
            return inputs.checked(goal.clone(), PrimitiveJudgment::ReflexiveEquality);
        }
        if let Some(premise_id) = self.find_symmetric_equality_premise(left, right, props) {
            return flip_arc(self.materialize_premise(premise_id, props)).ok();
        }
        self.ensure_binned(inputs, props);

        // Arbitrary-hop Equality BFS (Value == Value, Value == NonValue, NonValue == Value).
        if let (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) =
            (left, right)
        {
            if let (Some(left_slot), Some(right_slot)) =
                (self.value_slot(*left_id), self.value_slot(*right_id))
                && let Some(eq_proof) = self
                    .common_literal(props, left_slot, right_slot)
                    .or_else(|| self.prove_value_equality_bfs(props, left_slot, right_slot))
                && eq_proof.conclusion == *goal
            {
                return Some(eq_proof);
            }
        } else if let ScalarTerm::Value { id: left_id, .. } = left {
            if let Some(left_slot) = self.value_slot(*left_id)
                && let Some(eq_proof) =
                    self.prove_value_to_term_equality_bfs(props, left_slot, right)
                && eq_proof.conclusion == *goal
            {
                return Some(eq_proof);
            }
        } else if let ScalarTerm::Value { id: right_id, .. } = right
            && let Some(right_slot) = self.value_slot(*right_id)
            && let Some(eq_proof) = self.prove_value_to_term_equality_bfs(props, right_slot, left)
        {
            let flipped = flip(eq_proof).ok()?;
            if flipped.conclusion == *goal {
                return Some(flipped);
            }
        }

        // Pinched-interval antisymmetry: `left <= right && right <= left => left == right`.
        if let Some(integer) = left.scalar_type().as_integer()
            && !integer.is_address()
            && right.scalar_type() == ScalarType::Integer(integer)
        {
            self.ensure_intervals_propagated();
            if let (
                Some((left_hi, _)),
                Some((left_lo, _)),
                Some((right_hi, _)),
                Some((right_lo, _)),
            ) = (
                self.term_endpoint(inputs, left, Direction::Upper),
                self.term_endpoint(inputs, left, Direction::Lower),
                self.term_endpoint(inputs, right, Direction::Upper),
                self.term_endpoint(inputs, right, Direction::Lower),
            ) && integer.compare(left_hi, right_lo) == Some(Ordering::Equal)
                && integer.compare(right_hi, left_lo) == Some(Ordering::Equal)
            {
                let fwd_goal = Proposition::LessOrEqual(left.clone(), right.clone());
                let bwd_goal = Proposition::LessOrEqual(right.clone(), left.clone());
                let forward =
                    self.prove_order(inputs, props, &fwd_goal, left, right, false, HINT_NONE)?;
                let backward =
                    self.prove_order(inputs, props, &bwd_goal, right, left, false, HINT_NONE)?;
                return Some(node(
                    goal.clone(),
                    ProofRule::IntegerOrderAntisymmetry {
                        forward: Arc::new(forward),
                        backward: Arc::new(backward),
                    },
                ));
            }
        }
        None
    }

    /// Project simple mathematical comparisons onto a common machine
    /// carrier. The reverse lift must recover this exact judgment, including
    /// the typed value and the original mathematical literal.
    fn prove_lifted_relation<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        goal: &Proposition,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        use IntegerMathTerm::{IntegerLiteral, MathValue};
        match (left, right) {
            (MathValue { source_type, .. }, MathValue { .. } | IntegerLiteral(_))
            | (IntegerLiteral(_), MathValue { source_type, .. })
                if !source_type.is_address() =>
            {
                if matches!(goal, Proposition::IntegerMathLessOrEqual(..))
                    && matches!(left, IntegerLiteral(_)) != matches!(right, IntegerLiteral(_))
                    && let Some(bound) =
                        inputs.checked(goal.clone(), PrimitiveJudgment::IntegerCarrierBound)
                {
                    return Some(bound);
                }
            }
            _ => return None,
        }
        let fixed = proof_admission::lower_integer_math_relation(goal)?;
        if proof_admission::lift_fixed_integer_relation(&fixed).as_ref() != Some(goal) {
            return None;
        }
        let evidence = if let Proposition::Equal(first, second) = &fixed {
            self.prove_equality(inputs, props, &fixed, first, second)?
        } else if let Proposition::LessThan(first, second)
        | Proposition::LessOrEqual(first, second) = &fixed
        {
            self.prove_order(inputs, props, &fixed, first, second, true, HINT_NONE)?
        } else {
            return None;
        };
        Some(proof_admission::restate_integer_relation(
            goal.clone(),
            evidence,
            inputs.assumptions.len(),
        ))
    }

    /// Discharges `IntegerMathLessOrEqual` / `IntegerMathLessThan` / `IntegerMathEqual`
    /// using SIMD-propagated bounds, direct discreteness (`a < b => a + 1 <= b`),
    /// subtraction non-negativity (`b <= a => 0 <= a - b`), scalar lifting, and
    /// affine/translation bound images.
    fn prove_math<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        goal: &Proposition,
        simd_hint: u8,
    ) -> Option<ProofNode> {
        if let Some(premise_id) = self.find_exact_premise(goal, props) {
            return Some((*self.materialize_premise(premise_id, props)).clone());
        }
        match goal {
            Proposition::IntegerMathEqual(left, right) => {
                if left == right {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ReflexiveEquality);
                }
                if let Ok(Some(Ordering::Equal)) = compare_integer_math_terms(left, right) {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                self.prove_lifted_relation(inputs, props, goal, left, right)
            }
            Proposition::IntegerMathLessThan(left, right) => {
                if let Ok(Some(Ordering::Less)) = compare_integer_math_terms(left, right) {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                self.prove_lifted_relation(inputs, props, goal, left, right)
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                if simd_hint == HINT_MATH_PROVED
                    && let Some(image) = self.arithmetic(inputs, props, left, right)
                {
                    return Some(image);
                }
                if let Ok(Some(Ordering::Less | Ordering::Equal)) =
                    compare_integer_math_terms(left, right)
                {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                if let Some(proof) = self.prove_lifted_relation(inputs, props, goal, left, right) {
                    return Some(proof);
                }
                self.build_soa_and_propagate(inputs, props);

                // Pattern 1: `Math(a) + 1 <= Math(b)` from scalar `a < b` (1-node discreteness).
                if let (
                    IntegerMathTerm::Add(lhs_base, lhs_one),
                    IntegerMathTerm::MathValue {
                        source_type: right_ty,
                        value: right_id,
                    },
                ) = (left, right)
                    && **lhs_one == IntegerMathTerm::literal(IntegerValue::Unsigned(1))
                    && let IntegerMathTerm::MathValue {
                        source_type: left_ty,
                        value: left_id,
                    } = lhs_base.as_ref()
                    && left_ty == right_ty
                    && !left_ty.is_address()
                {
                    let scalar_left = ScalarTerm::value(*left_id, ScalarType::Integer(*left_ty));
                    let scalar_right = ScalarTerm::value(*right_id, ScalarType::Integer(*right_ty));
                    let strict_goal =
                        Proposition::LessThan(scalar_left.clone(), scalar_right.clone());
                    if let Some(strict_proof) = self.prove_order(
                        inputs,
                        props,
                        &strict_goal,
                        &scalar_left,
                        &scalar_right,
                        true,
                        HINT_NONE,
                    ) {
                        return Some(node(
                            goal.clone(),
                            ProofRule::IntegerOrderDiscreteness {
                                relation: Arc::new(strict_proof),
                            },
                        ));
                    }
                }

                // Pattern 2: `0 <= Math(a) - Math(b)` from scalar `b <= a` (unsigned underflow).
                if *left == IntegerMathTerm::literal(IntegerValue::Unsigned(0))
                    && let IntegerMathTerm::Subtract(minuend, subtrahend) = right
                    && let (
                        IntegerMathTerm::MathValue {
                            source_type: left_ty,
                            value: left_id,
                        },
                        IntegerMathTerm::MathValue {
                            source_type: right_ty,
                            value: right_id,
                        },
                    ) = (minuend.as_ref(), subtrahend.as_ref())
                    && left_ty == right_ty
                    && !left_ty.is_address()
                {
                    let scalar_a = ScalarTerm::value(*left_id, ScalarType::Integer(*left_ty));
                    let scalar_b = ScalarTerm::value(*right_id, ScalarType::Integer(*right_ty));
                    let le_goal = Proposition::LessOrEqual(scalar_b.clone(), scalar_a.clone());
                    if let Some(le_proof) = self.prove_order(
                        inputs, props, &le_goal, &scalar_b, &scalar_a, true, HINT_NONE,
                    ) {
                        let lifted_goal = Proposition::IntegerMathLessOrEqual(
                            subtrahend.as_ref().clone(),
                            minuend.as_ref().clone(),
                        );
                        let lifted = proof_admission::restate_integer_relation(
                            lifted_goal,
                            le_proof,
                            inputs.assumptions.len(),
                        );
                        let neg_b = IntegerMathTerm::Subtract(
                            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
                            subtrahend.clone(),
                        );
                        let trans_left =
                            IntegerMathTerm::Add(subtrahend.clone(), Box::new(neg_b.clone()));
                        let trans_right =
                            IntegerMathTerm::Add(minuend.clone(), Box::new(neg_b.clone()));
                        if let (Some(left_equality), Some(right_equality)) = (
                            inputs.checked(
                                sorted_math_equal(trans_left.clone(), left.clone()),
                                PrimitiveJudgment::ClosedIntegerRelation,
                            ),
                            inputs.checked(
                                sorted_math_equal(trans_right.clone(), right.clone()),
                                PrimitiveJudgment::ClosedIntegerRelation,
                            ),
                        ) {
                            let translation = MathematicalOrderTranslation {
                                addend: neg_b,
                                translated_conclusion: Proposition::IntegerMathLessOrEqual(
                                    trans_left,
                                    trans_right.clone(),
                                ),
                                left_substituted_conclusion: Proposition::IntegerMathLessOrEqual(
                                    left.clone(),
                                    trans_right,
                                ),
                                goal: goal.clone(),
                                left_equality,
                                right_equality,
                            };
                            return Some(translation.apply(lifted));
                        }
                    }
                }

                self.arithmetic(inputs, props, left, right)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }

    fn arithmetic<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &[&'a Proposition],
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        use IntegerMathTerm as Math;
        let (term, limit, direction) = if let Math::IntegerLiteral(limit) = right {
            (left, limit, Direction::Upper)
        } else if let Math::IntegerLiteral(limit) = left {
            (right, limit, Direction::Lower)
        } else {
            return None;
        };
        let (first, second) = match term {
            Math::Add(first, second)
            | Math::Subtract(first, second)
            | Math::Multiply(first, second)
            | Math::ShiftLeft {
                value: first,
                count: second,
            } => (first, second),
            Math::Embed(_)
            | Math::IntegerLiteral(_)
            | Math::MathValue { .. }
            | Math::Quotient(..)
            | Math::Remainder(..) => return None,
        };
        let Math::MathValue {
            source_type: integer,
            value,
        } = **first
        else {
            return None;
        };
        if integer.is_address() {
            return None;
        }
        let first_term = ScalarTerm::value(value, ScalarType::Integer(integer));

        // Single-variable + literal additive image (`x + k <= limit`, `limit <= x + k`,
        // `x - k <= limit`, `limit <= x - k`).
        if let Math::IntegerLiteral(second_lit) = second.as_ref()
            && matches!(term, Math::Add(..) | Math::Subtract(..))
            && let Some(second_val) = second_lit.as_integer_value(integer)
            && let Some((first_value, first_src)) =
                self.term_endpoint(inputs, &first_term, direction)
            && let Some(limit_value) = limit.as_integer_value(integer)
        {
            let is_add = matches!(term, Math::Add(..));
            let image_val = if is_add {
                integer.exact_add_values(integer, first_value, integer, second_val)?
            } else {
                integer.exact_subtract_values(integer, first_value, integer, second_val)?
            };
            let order = integer.compare(image_val, limit_value)?;
            let fits = match direction {
                Direction::Upper => !order.is_gt(),
                Direction::Lower => !order.is_lt(),
            };
            if !fits {
                return None;
            }
            let first_bound = self.materialize_term_bound(
                inputs,
                props,
                &first_term,
                direction,
                first_value,
                first_src,
            )?;
            let lifted_goal =
                proof_admission::lift_fixed_integer_relation(&first_bound.conclusion)?;
            let lifted_bound = proof_admission::restate_integer_relation(
                lifted_goal.clone(),
                first_bound,
                inputs.assumptions.len(),
            );
            let Proposition::IntegerMathLessOrEqual(lifted_left, lifted_right) = &lifted_goal
            else {
                return None;
            };
            let addend = if is_add {
                second.as_ref().clone()
            } else {
                Math::Subtract(
                    Box::new(Math::literal(IntegerValue::Unsigned(0))),
                    second.clone(),
                )
            };
            let trans_left = Math::Add(Box::new(lifted_left.clone()), Box::new(addend.clone()));
            let trans_right = Math::Add(Box::new(lifted_right.clone()), Box::new(addend.clone()));
            let target_left = match direction {
                Direction::Upper => term.clone(),
                Direction::Lower => Math::literal(image_val),
            };
            let target_right = match direction {
                Direction::Upper => Math::literal(image_val),
                Direction::Lower => term.clone(),
            };
            let left_equality = inputs.checked(
                sorted_math_equal(trans_left.clone(), target_left.clone()),
                PrimitiveJudgment::ClosedIntegerRelation,
            )?;
            let right_equality = inputs.checked(
                sorted_math_equal(trans_right.clone(), target_right.clone()),
                PrimitiveJudgment::ClosedIntegerRelation,
            )?;
            let image = MathematicalOrderTranslation {
                addend,
                translated_conclusion: Proposition::IntegerMathLessOrEqual(
                    trans_left,
                    trans_right.clone(),
                ),
                left_substituted_conclusion: Proposition::IntegerMathLessOrEqual(
                    target_left.clone(),
                    trans_right,
                ),
                goal: Proposition::IntegerMathLessOrEqual(
                    target_left.clone(),
                    target_right.clone(),
                ),
                left_equality,
                right_equality,
            }
            .apply(lifted_bound);
            if target_left == *left && target_right == *right {
                return Some(image);
            }
            let gap = match direction {
                Direction::Upper => {
                    Proposition::IntegerMathLessOrEqual(target_right, right.clone())
                }
                Direction::Lower => Proposition::IntegerMathLessOrEqual(left.clone(), target_left),
            };
            let closed = inputs.checked(gap, PrimitiveJudgment::ClosedIntegerRelation)?;
            return match direction {
                Direction::Upper => chain_math(image, closed),
                Direction::Lower => chain_math(closed, image),
            };
        }

        let second_term = if let Math::MathValue { source_type, value } = **second {
            ScalarTerm::value(value, ScalarType::Integer(source_type))
        } else if let Math::IntegerLiteral(literal) = **second {
            ScalarTerm::integer(integer, literal.as_integer_value(integer)?).ok()?
        } else {
            return None;
        };
        let second_type = second_term.scalar_type().as_integer()?;
        let second_direction = if matches!(term, Math::Subtract(..)) {
            direction.opposite()
        } else if matches!(term, Math::ShiftLeft { .. }) {
            Direction::Upper
        } else {
            direction
        };
        let (first_value, first_src) = self.term_endpoint(inputs, &first_term, direction)?;
        let (second_value, second_src) =
            self.term_endpoint(inputs, &second_term, second_direction)?;
        let limit_value = limit.as_integer_value(integer)?;
        let fits = |candidate| {
            integer
                .compare(candidate, limit_value)
                .is_some_and(|order| match direction {
                    Direction::Upper => !order.is_gt(),
                    Direction::Lower => !order.is_lt(),
                })
        };
        let mut corners = None;
        let target = match term {
            Math::Add(..)
                if fits(integer.exact_add_values(
                    integer,
                    first_value,
                    second_type,
                    second_value,
                )?) =>
            {
                ScalarTerm::exact_integer_add(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::Subtract(..)
                if fits(integer.exact_subtract_values(
                    integer,
                    first_value,
                    second_type,
                    second_value,
                )?) =>
            {
                ScalarTerm::exact_integer_subtract(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::Multiply(..) if integer == second_type => {
                let (opp_first_val, opp_first_src) =
                    self.term_endpoint(inputs, &first_term, direction.opposite())?;
                let (opp_second_val, opp_second_src) =
                    self.term_endpoint(inputs, &second_term, direction.opposite())?;
                for factor in [first_value, opp_first_val] {
                    for other in [second_value, opp_second_val] {
                        let product = match (factor, other) {
                            (IntegerValue::Unsigned(left_u), IntegerValue::Unsigned(right_u)) => {
                                IntegerValue::Unsigned(left_u.checked_mul(right_u)?)
                            }
                            (IntegerValue::Signed(left_s), IntegerValue::Signed(right_s)) => {
                                IntegerValue::Signed(left_s.checked_mul(right_s)?)
                            }
                            (IntegerValue::Unsigned(_), IntegerValue::Signed(_))
                            | (IntegerValue::Signed(_), IntegerValue::Unsigned(_)) => return None,
                        };
                        if !fits(product) {
                            return None;
                        }
                    }
                }
                corners = Some((
                    (opp_first_val, opp_first_src),
                    (opp_second_val, opp_second_src),
                ));
                ScalarTerm::exact_integer_multiply(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::ShiftLeft { .. }
                if matches!(second_value, IntegerValue::Unsigned(_))
                    && matches!(first_value, IntegerValue::Unsigned(_))
                    && direction == Direction::Upper
                    && fits(integer.exact_shift_left(
                        first_value,
                        second_type,
                        second_value,
                    )?) =>
            {
                ScalarTerm::exact_integer_shift_left(
                    integer,
                    second_type,
                    first_term.clone(),
                    second_term.clone(),
                )
                .ok()?
            }
            Math::IntegerLiteral(_)
            | Math::MathValue { .. }
            | Math::Embed(_)
            | Math::Add(..)
            | Math::Subtract(..)
            | Math::Multiply(..)
            | Math::ShiftLeft { .. }
            | Math::Quotient(..)
            | Math::Remainder(..) => return None,
        };
        let mut parts = Vec::with_capacity(if corners.is_some() { 4 } else { 2 });
        parts.push(self.materialize_term_bound(
            inputs,
            props,
            &first_term,
            direction,
            first_value,
            first_src,
        )?);
        if let Some(((opp_first_val, opp_first_src), _)) = corners {
            parts.push(self.materialize_term_bound(
                inputs,
                props,
                &first_term,
                direction.opposite(),
                opp_first_val,
                opp_first_src,
            )?);
        }
        parts.push(self.materialize_term_bound(
            inputs,
            props,
            &second_term,
            second_direction,
            second_value,
            second_src,
        )?);
        if let Some((_, (opp_second_val, opp_second_src))) = corners {
            parts.push(self.materialize_term_bound(
                inputs,
                props,
                &second_term,
                direction.opposite(),
                opp_second_val,
                opp_second_src,
            )?);
        }
        let axioms_cow = inputs.axioms.to_cow();
        let image = affine_image(inputs.context, &axioms_cow, first_term, target, parts).ok()?;
        let Proposition::IntegerMathLessOrEqual(image_left, image_right) = &image.conclusion else {
            return None;
        };
        if image_left == left && image_right == right {
            return Some(image);
        }
        let gap = match direction {
            Direction::Upper if image_left == term => {
                Proposition::IntegerMathLessOrEqual(image_right.clone(), right.clone())
            }
            Direction::Lower if image_right == term => {
                Proposition::IntegerMathLessOrEqual(left.clone(), image_left.clone())
            }
            Direction::Upper | Direction::Lower => return None,
        };
        let closed = inputs.checked(gap, PrimitiveJudgment::ClosedIntegerRelation)?;
        match direction {
            Direction::Upper => chain_math(image, closed),
            Direction::Lower => chain_math(closed, image),
        }
    }

    /// Runs homogeneous 8-wide SIMD pre-checks over all interval-comparison and
    /// unsigned add/sub conjuncts in `parts` before materializing any proofs.
    fn prove_conjunction<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &mut Vec<&'a Proposition>,
        goal: &Proposition,
        parts: &[Proposition],
        depth: u8,
    ) -> Option<ProofNode> {
        if parts.is_empty() || depth >= MAX_GOAL_DEPTH {
            return None;
        }
        if parts.len() >= HASH_INDEX_CONJUNCT_THRESHOLD {
            self.ensure_exact_index(props);
        }
        let mut need_intervals = false;
        let mut has_cheap_bool_or_case = false;
        for part in parts {
            if matches!(part, Proposition::Truth) {
                continue;
            }
            if !Self::goal_supported_top_level(part)
                && self.find_exact_premise(part, props).is_none()
            {
                return None;
            }
            match part {
                Proposition::StructuralCaseMembership { .. } => {
                    has_cheap_bool_or_case = true;
                }
                Proposition::Equal(eq_left, eq_right)
                    if matches!(eq_left, ScalarTerm::Boolean(_))
                        || matches!(eq_right, ScalarTerm::Boolean(_)) =>
                {
                    has_cheap_bool_or_case = true;
                }
                Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IntegerMathLessThan(..) => {
                    if self.find_exact_premise(part, props).is_none() {
                        need_intervals = true;
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        // Fail fast on wrong disjunction arms (e.g. `flag == true && a <= b`)
        // before running multi-wave SIMD interval propagation.
        if need_intervals && has_cheap_bool_or_case {
            self.ensure_binned(inputs, props);
            for part in parts {
                match part {
                    Proposition::StructuralCaseMembership { subject, case } => {
                        let &premise_id = self.cases.get(&(subject.root(), *case))?;
                        if props[premise_id as usize] != part {
                            return None;
                        }
                    }
                    Proposition::Equal(eq_left, eq_right)
                        if matches!(eq_left, ScalarTerm::Boolean(_))
                            || matches!(eq_right, ScalarTerm::Boolean(_)) =>
                    {
                        if eq_left != eq_right
                            && self.find_exact_premise(part, props).is_none()
                            && self
                                .find_symmetric_equality_premise(eq_left, eq_right, props)
                                .is_none()
                            && self
                                .prove_equality(inputs, props, part, eq_left, eq_right)
                                .is_none()
                        {
                            return None;
                        }
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
        }
        if need_intervals {
            self.build_soa_and_propagate(inputs, props);
            self.cmp_u64_lhs.clear();
            self.cmp_u64_rhs.clear();
            self.cmp_u64_strict.clear();
            self.cmp_u64_indices.clear();
            self.cmp_i64_lhs.clear();
            self.cmp_i64_rhs.clear();
            self.cmp_i64_strict.clear();
            self.cmp_i64_indices.clear();
            self.math_add_a.clear();
            self.math_add_b.clear();
            self.math_add_lim.clear();
            self.math_add_indices.clear();
            self.math_sub_a.clear();
            self.math_sub_b.clear();
            self.math_sub_lim.clear();
            self.math_sub_indices.clear();

            for (part_index, part) in parts.iter().enumerate() {
                match part {
                    Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                        let strict = u8::from(matches!(part, Proposition::LessThan(..)));
                        if let Some(integer) = left.scalar_type().as_integer()
                            && !integer.is_address()
                            && right.scalar_type() == ScalarType::Integer(integer)
                            && let (Some((high_lit, _)), Some((low_lit, _))) = (
                                self.term_endpoint(inputs, left, Direction::Upper),
                                self.term_endpoint(inputs, right, Direction::Lower),
                            )
                        {
                            if let (Some(lhs_u), Some(rhs_u)) = (
                                integer_value_as_u64(high_lit),
                                integer_value_as_u64(low_lit),
                            ) {
                                self.cmp_u64_lhs.push(lhs_u);
                                self.cmp_u64_rhs.push(rhs_u);
                                self.cmp_u64_strict.push(strict);
                                self.cmp_u64_indices.push(part_index);
                            } else if let (Some(lhs_s), Some(rhs_s)) = (
                                integer_value_as_i64(high_lit),
                                integer_value_as_i64(low_lit),
                            ) {
                                self.cmp_i64_lhs.push(lhs_s);
                                self.cmp_i64_rhs.push(rhs_s);
                                self.cmp_i64_strict.push(strict);
                                self.cmp_i64_indices.push(part_index);
                            }
                        }
                    }
                    Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::Add(first, second),
                        IntegerMathTerm::IntegerLiteral(limit),
                    ) => {
                        if let IntegerMathTerm::MathValue {
                            source_type: integer,
                            value: first_id,
                        } = first.as_ref()
                            && !integer.is_address()
                            && let Some(lim_u) = limit
                                .as_integer_value(*integer)
                                .and_then(integer_value_as_u64)
                        {
                            let first_term =
                                ScalarTerm::value(*first_id, ScalarType::Integer(*integer));
                            let second_val_opt = if let IntegerMathTerm::MathValue {
                                source_type,
                                value: second_id,
                            } = second.as_ref()
                                && source_type == integer
                            {
                                let second_term =
                                    ScalarTerm::value(*second_id, ScalarType::Integer(*integer));
                                self.term_endpoint(inputs, &second_term, Direction::Upper)
                                    .and_then(|(lit, _)| integer_value_as_u64(lit))
                            } else if let IntegerMathTerm::IntegerLiteral(lit) = second.as_ref() {
                                lit.as_integer_value(*integer)
                                    .and_then(integer_value_as_u64)
                            } else {
                                None
                            };
                            if let (Some(hi_a), Some(hi_b)) = (
                                self.term_endpoint(inputs, &first_term, Direction::Upper)
                                    .and_then(|(lit, _)| integer_value_as_u64(lit)),
                                second_val_opt,
                            ) {
                                self.math_add_a.push(hi_a);
                                self.math_add_b.push(hi_b);
                                self.math_add_lim.push(lim_u);
                                self.math_add_indices.push(part_index);
                            }
                        }
                    }
                    Proposition::IntegerMathLessOrEqual(
                        IntegerMathTerm::IntegerLiteral(limit),
                        IntegerMathTerm::Subtract(first, second),
                    ) => {
                        if let IntegerMathTerm::MathValue {
                            source_type: integer,
                            value: first_id,
                        } = first.as_ref()
                            && !integer.is_address()
                            && let Some(lim_u) = limit
                                .as_integer_value(*integer)
                                .and_then(integer_value_as_u64)
                        {
                            let first_term =
                                ScalarTerm::value(*first_id, ScalarType::Integer(*integer));
                            let second_val_opt = if let IntegerMathTerm::MathValue {
                                source_type,
                                value: second_id,
                            } = second.as_ref()
                                && source_type == integer
                            {
                                let second_term =
                                    ScalarTerm::value(*second_id, ScalarType::Integer(*integer));
                                self.term_endpoint(inputs, &second_term, Direction::Upper)
                                    .and_then(|(lit, _)| integer_value_as_u64(lit))
                            } else if let IntegerMathTerm::IntegerLiteral(lit) = second.as_ref() {
                                lit.as_integer_value(*integer)
                                    .and_then(integer_value_as_u64)
                            } else {
                                None
                            };
                            if let (Some(lo_a), Some(hi_b)) = (
                                self.term_endpoint(inputs, &first_term, Direction::Lower)
                                    .and_then(|(lit, _)| integer_value_as_u64(lit)),
                                second_val_opt,
                            ) {
                                self.math_sub_a.push(lo_a);
                                self.math_sub_b.push(hi_b);
                                self.math_sub_lim.push(lim_u);
                                self.math_sub_indices.push(part_index);
                            }
                        }
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }

            self.part_simd_hints.clear();
            self.part_simd_hints.resize(parts.len(), HINT_NONE);

            if !self.cmp_u64_lhs.is_empty() {
                self.cmp_u64_out.resize(self.cmp_u64_lhs.len(), 0);
                let _ = check_cmp_u64_batch_simd(
                    &self.cmp_u64_lhs,
                    &self.cmp_u64_rhs,
                    &self.cmp_u64_strict,
                    &mut self.cmp_u64_out,
                );
                for index in 0..self.cmp_u64_indices.len() {
                    let part_idx = self.cmp_u64_indices[index];
                    self.part_simd_hints[part_idx] = if self.cmp_u64_out[index] != 0 {
                        HINT_INTERVAL_PROVED
                    } else {
                        HINT_INTERVAL_FAILED
                    };
                }
            }
            if !self.cmp_i64_lhs.is_empty() {
                self.cmp_i64_out.resize(self.cmp_i64_lhs.len(), 0);
                let _ = check_cmp_i64_batch_simd(
                    &self.cmp_i64_lhs,
                    &self.cmp_i64_rhs,
                    &self.cmp_i64_strict,
                    &mut self.cmp_i64_out,
                );
                for index in 0..self.cmp_i64_indices.len() {
                    let part_idx = self.cmp_i64_indices[index];
                    self.part_simd_hints[part_idx] = if self.cmp_i64_out[index] != 0 {
                        HINT_INTERVAL_PROVED
                    } else {
                        HINT_INTERVAL_FAILED
                    };
                }
            }
            if !self.math_add_a.is_empty() {
                self.math_add_out.resize(self.math_add_a.len(), 0);
                let _ = check_math_add_u64_batch_simd(
                    &self.math_add_a,
                    &self.math_add_b,
                    &self.math_add_lim,
                    &mut self.math_add_out,
                );
                for index in 0..self.math_add_indices.len() {
                    let part_idx = self.math_add_indices[index];
                    if self.math_add_out[index] != 0 {
                        self.part_simd_hints[part_idx] = HINT_MATH_PROVED;
                    } else if self.find_exact_premise(&parts[part_idx], props).is_none() {
                        return None;
                    }
                }
            }
            if !self.math_sub_a.is_empty() {
                self.math_sub_out.resize(self.math_sub_a.len(), 0);
                let _ = check_math_sub_u64_batch_simd(
                    &self.math_sub_a,
                    &self.math_sub_b,
                    &self.math_sub_lim,
                    &mut self.math_sub_out,
                );
                for index in 0..self.math_sub_indices.len() {
                    let part_idx = self.math_sub_indices[index];
                    if self.math_sub_out[index] != 0 {
                        self.part_simd_hints[part_idx] = HINT_MATH_PROVED;
                    } else if self.math_sub_lim[index] != 0
                        && self.find_exact_premise(&parts[part_idx], props).is_none()
                    {
                        return None;
                    }
                }
            }
        } else {
            self.part_simd_hints.clear();
        }

        // Lend this level its hints while nested goals use fresh scratch. Return
        // the allocation even when a conjunct fails and search changes arms.
        let local_hints = std::mem::take(&mut self.part_simd_hints);
        let mut proofs = Vec::with_capacity(parts.len());
        let complete = parts.iter().enumerate().try_for_each(|(part_index, part)| {
            let hint = local_hints.get(part_index).copied().unwrap_or(HINT_NONE);
            let subproof = self.prove_goal(inputs, props, part, depth + 1, hint)?;
            proofs.push(Arc::new(subproof));
            Some(())
        });
        self.part_simd_hints = local_hints;
        complete?;
        Some(node(
            goal.clone(),
            ProofRule::ConjunctionIntroduction(proofs),
        ))
    }

    fn prove_goal<'a>(
        &mut self,
        inputs: Inputs<'a>,
        props: &mut Vec<&'a Proposition>,
        goal: &Proposition,
        depth: u8,
        simd_hint: u8,
    ) -> Option<ProofNode> {
        if depth > MAX_GOAL_DEPTH {
            return None;
        }
        // Equality, order and arithmetic share their exact lookup with their
        // internal callers. Probe here only for the other goal kinds.
        if !matches!(
            goal,
            Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathEqual(..)
        ) && let Some(premise_id) = self.find_exact_premise(goal, props)
        {
            return Some((*self.materialize_premise(premise_id, props)).clone());
        }
        match goal {
            Proposition::Truth => Some(primitive(Proposition::Truth, PrimitiveJudgment::Truth)),
            Proposition::Conjunction(parts) => {
                self.prove_conjunction(inputs, props, goal, parts, depth)
            }
            Proposition::Disjunction(parts) => {
                if parts.is_empty() || depth >= MAX_GOAL_DEPTH {
                    return None;
                }
                if parts.len() >= HASH_INDEX_CONJUNCT_THRESHOLD {
                    self.ensure_exact_index(props);
                }
                for (arm_index, arm) in parts.iter().enumerate() {
                    if let Some(disjunct) =
                        self.prove_goal(inputs, props, arm, depth + 1, HINT_NONE)
                    {
                        return Some(node(
                            goal.clone(),
                            ProofRule::DisjunctionIntroduction {
                                disjunct: Arc::new(disjunct),
                                index: arm_index,
                            },
                        ));
                    }
                }
                None
            }
            Proposition::Equal(left, right) => {
                self.prove_equality(inputs, props, goal, left, right)
            }
            Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                self.prove_order(inputs, props, goal, left, right, true, simd_hint)
            }
            Proposition::StructuralCaseMembership { subject, case } => {
                let premise_id = *self.cases.get(&(subject.root(), *case))?;
                if props[premise_id as usize] == goal {
                    return Some((*self.materialize_premise(premise_id, props)).clone());
                }
                None
            }
            Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathEqual(..) => self.prove_math(inputs, props, goal, simd_hint),
            Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }

    #[inline(always)]
    fn goal_supported_top_level(goal: &Proposition) -> bool {
        matches!(
            goal,
            Proposition::Truth
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        )
    }

    /// Before collecting a join's connected premises, try the fixed-size
    /// leaves that can be proved from the typed context alone.
    pub(crate) fn premise_free_arrival(
        context: &PropositionContext,
        values: ProofValues<'_>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        use IntegerMathTerm::{IntegerLiteral, MathValue};
        use ScalarTerm::{Integer, Value};
        let inputs = Inputs {
            context,
            values,
            assumptions: PropositionSlice::Contiguous(&[]),
            axioms: PropositionSlice::Borrowed(&[]),
        };
        if matches!(
            goal,
            Proposition::Truth
                | Proposition::Equal(Value { .. }, Value { .. })
                | Proposition::LessOrEqual(
                    Value { .. } | Integer { .. },
                    Value { .. } | Integer { .. }
                )
                | Proposition::LessThan(Integer { .. }, Integer { .. })
        ) {
            return Self::try_trivial_goal(inputs, goal);
        }
        if matches!(
            goal,
            Proposition::IntegerMathLessOrEqual(MathValue { .. }, IntegerLiteral(_))
                | Proposition::IntegerMathLessOrEqual(IntegerLiteral(_), MathValue { .. })
        ) {
            return inputs.checked(goal.clone(), PrimitiveJudgment::IntegerCarrierBound);
        }
        None
    }

    /// Discharges premise-free trivial goals (`Truth`, reflexivity, closed
    /// integer literals, carrier bounds) in O(1) without touching premises.
    fn try_trivial_goal(inputs: Inputs<'_>, goal: &Proposition) -> Option<ProofNode> {
        match goal {
            Proposition::Truth => Some(primitive(Proposition::Truth, PrimitiveJudgment::Truth)),
            Proposition::Equal(left, right) if left == right => {
                inputs.checked(goal.clone(), PrimitiveJudgment::ReflexiveEquality)
            }
            Proposition::IntegerMathEqual(left, right) => {
                if left == right {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ReflexiveEquality);
                }
                if let Ok(Some(Ordering::Equal)) = compare_integer_math_terms(left, right) {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                None
            }
            Proposition::LessOrEqual(left, right) => {
                if left == right {
                    let eq = Proposition::Equal(left.clone(), right.clone());
                    let refl = inputs.checked(eq, PrimitiveJudgment::ReflexiveEquality)?;
                    return weaken(refl).ok();
                }
                if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
                ) {
                    inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation)
                } else if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                        | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
                ) {
                    inputs.checked(goal.clone(), PrimitiveJudgment::IntegerCarrierBound)
                } else {
                    None
                }
            }
            Proposition::LessThan(left, right) => {
                if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
                ) {
                    inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation)
                } else {
                    None
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                if let Ok(Some(Ordering::Less)) = compare_integer_math_terms(left, right) {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                None
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                if let Ok(Some(Ordering::Less | Ordering::Equal)) =
                    compare_integer_math_terms(left, right)
                {
                    return inputs.checked(goal.clone(), PrimitiveJudgment::ClosedIntegerRelation);
                }
                None
            }
            Proposition::Equal(..)
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }

    /// Zero-allocation direct scan for leaf goals (skipping `reset_premises` and
    /// `Vec` creation when the goal matches an assumption/axiom or its conjuncts).
    fn try_fast_direct_leaf(inputs: Inputs<'_>, goal: &Proposition) -> Option<ProofNode> {
        if matches!(
            goal,
            Proposition::Conjunction(_) | Proposition::Disjunction(_)
        ) {
            return None;
        }
        let goal_disc = std::mem::discriminant(goal);
        for (index, assumption) in inputs.assumptions.iter().enumerate() {
            if let Some(proof) = match_direct_in_premise(
                assumption,
                PremiseOrigin::AssumptionRoot(index),
                goal,
                goal_disc,
                0,
            ) {
                return Some(proof);
            }
        }
        for (index, axiom) in inputs.axioms.iter().enumerate() {
            if let Some(proof) =
                match_direct_in_premise(axiom, PremiseOrigin::AxiomRoot(index), goal, goal_disc, 0)
            {
                return Some(proof);
            }
        }
        None
    }

    pub(crate) fn prove(
        &mut self,
        context: &PropositionContext,
        values: ProofValues<'_>,
        goal: &Proposition,
        assumptions: PropositionSlice<'_>,
        axioms: PropositionSlice<'_>,
    ) -> Option<ProofNode> {
        let inputs = Inputs {
            context,
            values,
            assumptions,
            axioms,
        };
        if let Some(trivial) = Self::try_trivial_goal(inputs, goal) {
            return Some(trivial);
        }
        if let Some(direct) = Self::try_fast_direct_leaf(inputs, goal) {
            return Some(direct);
        }
        if !Self::goal_supported_top_level(goal) {
            return None;
        }
        let mut props: Vec<&Proposition> = Vec::with_capacity(assumptions.len() + axioms.len());
        self.flatten_premises_no_hash(inputs, &mut props);
        if let Some(proof) = self.prove_goal(inputs, &mut props, goal, 0, HINT_NONE) {
            return Some(proof);
        }
        // Only pay the Modus Ponens / hash-index pass if implications exist and
        // the hash-free pass did not already close the goal.
        if !self.pending_implications.is_empty() && !self.implications_fired {
            let before_len = props.len();
            self.ensure_exact_index(&mut props);
            if props.len() > before_len {
                self.binned_ready = false;
                self.intervals_ready = false;
                self.csr_built = false;
                self.eq_csr_built = false;
                return self.prove_goal(inputs, &mut props, goal, 0, HINT_NONE);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;

    #[test]
    fn premise_free_arrivals_require_exact_carrier_limits_and_identity() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let subject = ScalarTerm::value(first, kind);
        let lifted = IntegerMathTerm::MathValue {
            source_type: integer,
            value: first,
        };
        let literal = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        for goal in [
            Proposition::Truth,
            Proposition::Equal(subject.clone(), subject.clone()),
            Proposition::IntegerMathLessOrEqual(literal(0), lifted.clone()),
            Proposition::IntegerMathLessOrEqual(lifted.clone(), literal(255)),
        ] {
            let proof = FlatFacts::premise_free_arrival(&context, values, &goal).unwrap();
            proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
        }
        for goal in [
            Proposition::Equal(subject, ScalarTerm::value(second, kind)),
            Proposition::IntegerMathLessOrEqual(literal(1), lifted.clone()),
            Proposition::IntegerMathLessOrEqual(lifted, literal(254)),
        ] {
            assert!(FlatFacts::premise_free_arrival(&context, values, &goal).is_none());
        }
    }

    #[test]
    fn compound_arrival_uses_exact_typed_definitions_and_math_bounds() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
        let math = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        let subject = IntegerMathTerm::MathValue {
            source_type: integer,
            value: first,
        };
        let equality = Proposition::Equal(left.clone(), right.clone());
        let upper = Proposition::IntegerMathLessThan(subject.clone(), math(8));
        let lower = Proposition::IntegerMathLessOrEqual(math(7), subject.clone());
        let goal = Proposition::Conjunction(vec![equality.clone(), upper, lower]);
        let assumptions = [
            Proposition::Equal(literal(7), left.clone()),
            Proposition::LessThan(left, literal(8)),
        ];
        let axioms = [Proposition::Equal(right.clone(), literal(7))];
        let mut flat = FlatFacts::default();
        let mut prove =
            |target: &Proposition, facts: &[Proposition], definitions: &[Proposition]| {
                flat.prove(
                    &context,
                    values,
                    target,
                    PropositionSlice::Contiguous(facts),
                    PropositionSlice::Contiguous(definitions),
                )
            };
        let proof = prove(&goal, &assumptions, &axioms).unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
        let changed = [Proposition::Equal(right, literal(6))];
        assert!(
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &changed, &proof)
                .is_err()
        );
        assert!(prove(&goal, &assumptions, &changed).is_none());
        assert!(prove(&equality, &assumptions, &[]).is_none());
        let too_small = Proposition::IntegerMathLessThan(subject, math(7));
        assert!(prove(&too_small, &assumptions, &axioms).is_none());
    }

    #[test]
    fn lifted_equality_checks_the_signed_carrier_without_wrapping() {
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let subject = ValueId::new(1).unwrap();
        let context = PropositionContext::from_value_types([(subject, kind)]).unwrap();
        let fixed = ScalarTerm::value(subject, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Signed(value)).unwrap();
        let math = IntegerMathTerm::MathValue {
            source_type: integer,
            value: subject,
        };
        let goal = |value| {
            sorted_math_equal(
                math.clone(),
                IntegerMathTerm::literal(IntegerValue::Signed(value)),
            )
        };
        let mut flat = FlatFacts::default();
        for (value, wrapped) in [(-128, 128), (127, -129)] {
            let assumptions = [Proposition::Equal(fixed.clone(), literal(value))];
            let mut prove = |target: &Proposition| {
                flat.prove(
                    &context,
                    ProofValues::ScalarTypes(&[kind]),
                    target,
                    PropositionSlice::Contiguous(&assumptions),
                    PropositionSlice::Contiguous(&[]),
                )
            };
            let exact = goal(value);
            let proof = prove(&exact).unwrap();
            proof_admission::accept_proof_evidence(&context, &exact, &assumptions, &[], &proof)
                .unwrap();
            assert!(prove(&goal(wrapped)).is_none());
            assert!(
                proof_admission::accept_proof_evidence(
                    &context,
                    &goal(wrapped),
                    &assumptions,
                    &[],
                    &proof,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn flat_guard_orders_require_the_exact_observation_and_typed_operands() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let flag = ValueId::new(3).unwrap();
        let context = PropositionContext::from_value_types([
            (first, kind),
            (second, kind),
            (
                flag,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[
            kind,
            kind,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ]);
        let condition = ScalarTerm::value(
            flag,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let strict = Proposition::LessThan(left.clone(), right.clone());
        let complement = Proposition::LessOrEqual(right.clone(), left.clone());
        let comparison = |operand| {
            Proposition::Equal(
                condition.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: integer,
                    left: Box::new(left.clone()),
                    right: Box::new(operand),
                },
            )
        };
        let definition = comparison(right.clone());
        let reverse = Proposition::Equal(
            condition.clone(),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type: integer,
                left: Box::new(right.clone()),
                right: Box::new(left.clone()),
            },
        );
        let mut flat = FlatFacts::default();
        let mut prove =
            |goal: &Proposition, assumptions: &[Proposition], axioms: &[Proposition]| {
                let Some(proof) = flat.prove(
                    &context,
                    values,
                    goal,
                    PropositionSlice::Contiguous(assumptions),
                    PropositionSlice::Contiguous(axioms),
                ) else {
                    return false;
                };
                proof_admission::accept_proof_evidence(&context, goal, assumptions, axioms, &proof)
                    .unwrap();
                true
            };
        let literal = |value| Math::literal(IntegerValue::Unsigned(value));
        let increment = Proposition::IntegerMathLessOrEqual(
            Math::Add(
                Box::new(Math::MathValue {
                    source_type: integer,
                    value: first,
                }),
                Box::new(literal(1)),
            ),
            literal(255),
        );
        let conjunction = Proposition::Conjunction(vec![strict.clone(), increment.clone()]);
        for positive in [true, false] {
            let observed = Proposition::Equal(condition.clone(), ScalarTerm::Boolean(positive));
            let assumptions = std::slice::from_ref(&observed);
            let axioms = std::slice::from_ref(&definition);
            let (expected, rejected) = if positive {
                (&strict, &complement)
            } else {
                (&complement, &strict)
            };
            assert!(prove(expected, assumptions, axioms));
            assert!(!prove(rejected, assumptions, axioms));
            assert_eq!(prove(&increment, assumptions, axioms), positive);
            assert_eq!(prove(&conjunction, assumptions, axioms), positive);

            // Receiving a <= definition before the observation also works.
            assert!(prove(rejected, &[reverse.clone(), observed.clone()], &[]));
            assert!(!prove(expected, &[reverse.clone(), observed], &[]));
        }
        let observed = Proposition::Equal(condition.clone(), ScalarTerm::Boolean(true));
        assert!(!prove(&strict, &[], &[definition]));
        let signed = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
        let mismatched = comparison(ScalarTerm::value(second, signed));
        assert!(!prove(&strict, &[observed], &[mismatched]));
    }

    #[test]
    fn flat_bounds_use_only_current_typed_premises() {
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Signed(value)).unwrap();
        let assumptions = [Proposition::LessThan(left.clone(), literal(4))];
        let axioms = [Proposition::Equal(literal(4), right.clone())];
        let mut flat = FlatFacts::default();
        let goal = Proposition::LessThan(left.clone(), right.clone());
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&axioms),
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
        let base = flat.slot_value_ids.as_ptr();
        let weaker = [Proposition::LessOrEqual(left.clone(), literal(4))];
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&weaker),
                PropositionSlice::Contiguous(&axioms),
            )
            .is_none()
        );
        assert_eq!(flat.slot_value_ids.as_ptr(), base);
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&[]),
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
        let fixed = [Proposition::Equal(left.clone(), literal(4))];
        let equal = Proposition::Equal(left, right);
        let proof = flat
            .prove(
                &context,
                values,
                &equal,
                PropositionSlice::Borrowed(&[&fixed[0]]),
                PropositionSlice::Contiguous(&axioms),
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &equal, &fixed, &axioms, &proof).unwrap();
        assert!(
            flat.prove(
                &context,
                values,
                &equal,
                PropositionSlice::Contiguous(&weaker),
                PropositionSlice::Contiguous(&axioms),
            )
            .is_none()
        );
    }

    #[test]
    fn flat_membership_requires_the_same_projection_and_current_premise() {
        use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralCaseSubject};

        let context = PropositionContext::default();
        let values = ProofValues::ScalarTypes(&[]);
        let membership = |index| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(
                PlaceId::new(1).unwrap(),
                vec![CanonicalStructuralPathSegment::FixedIndex(index)],
            ),
            case: StructuralCaseId::new(2).unwrap(),
        };
        let goal = membership(0);
        let other = membership(1);
        let mut flat = FlatFacts::default();
        let present = [&goal];
        let premises = PropositionSlice::Borrowed(&present);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                premises,
                PropositionSlice::Contiguous(&[]),
            )
            .unwrap();
        assert_eq!(proof.conclusion, goal);
        assert!(matches!(proof.rule, ProofRule::Assumption { index: 0 }));
        assert!(
            flat.prove(
                &context,
                values,
                &other,
                premises,
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Borrowed(&[]),
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
    }

    #[test]
    fn flat_arithmetic_produces_checked_images_and_refuses_overflow() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let at_most = |id, value| {
            Proposition::LessOrEqual(
                ScalarTerm::value(id, kind),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap(),
            )
        };
        let known = [at_most(first, 10), at_most(second, 2)];
        let leaf = |value| {
            Box::new(Math::MathValue {
                source_type: integer,
                value,
            })
        };
        let mut flat = FlatFacts::default();
        for (term, maximum) in [
            (Math::Add(leaf(first), leaf(second)), 12),
            (Math::Multiply(leaf(first), leaf(second)), 20),
            (
                Math::ShiftLeft {
                    value: leaf(first),
                    count: leaf(second),
                },
                40,
            ),
        ] {
            let goal = Proposition::IntegerMathLessOrEqual(
                term.clone(),
                Math::literal(IntegerValue::Unsigned(maximum)),
            );
            let proof = flat
                .prove(
                    &context,
                    values,
                    &goal,
                    PropositionSlice::Contiguous(&known),
                    PropositionSlice::Contiguous(&[]),
                )
                .expect("flat image");
            proof_admission::accept_proof_evidence(&context, &goal, &known, &[], &proof).unwrap();
            let too_small = Proposition::IntegerMathLessOrEqual(
                term,
                Math::literal(IntegerValue::Unsigned(maximum - 1)),
            );
            assert!(
                flat.prove(
                    &context,
                    values,
                    &too_small,
                    PropositionSlice::Contiguous(&known),
                    PropositionSlice::Contiguous(&[]),
                )
                .is_none()
            );
        }
    }

    #[test]
    fn flat_simd_proves_flattened_relational_chains_successor_and_underflow() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let start = ValueId::new(1).unwrap();
        let pos = ValueId::new(2).unwrap();
        let len = ValueId::new(3).unwrap();
        let next = ValueId::new(4).unwrap();
        let context = PropositionContext::from_value_types([
            (start, kind),
            (pos, kind),
            (len, kind),
            (next, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind]);
        let start_t = ScalarTerm::value(start, kind);
        let pos_t = ScalarTerm::value(pos, kind);
        let len_t = ScalarTerm::value(len, kind);
        let next_t = ScalarTerm::value(next, kind);
        let one_t = ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).unwrap();

        let assumptions = [Proposition::Conjunction(vec![
            Proposition::LessOrEqual(start_t.clone(), pos_t.clone()),
            Proposition::LessThan(pos_t.clone(), len_t.clone()),
            // Successor equation in an assumption conjunct (not just AxiomRoot!)
            Proposition::Equal(
                next_t.clone(),
                ScalarTerm::exact_integer_add(integer, pos_t.clone(), one_t).unwrap(),
            ),
        ])];

        let mut flat = FlatFacts::default();
        let compound_goal = Proposition::Conjunction(vec![
            Proposition::LessThan(start_t.clone(), len_t.clone()),
            Proposition::IntegerMathLessOrEqual(
                Math::Add(
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: pos,
                    }),
                    Box::new(Math::literal(IntegerValue::Unsigned(1))),
                ),
                Math::literal(IntegerValue::Unsigned(u128::from(u64::MAX))),
            ),
            Proposition::IntegerMathLessOrEqual(
                Math::literal(IntegerValue::Unsigned(0)),
                Math::Subtract(
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: len,
                    }),
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: start,
                    }),
                ),
            ),
            Proposition::LessOrEqual(next_t.clone(), len_t.clone()),
            Proposition::Disjunction(vec![
                Proposition::LessThan(len_t.clone(), start_t.clone()),
                Proposition::LessOrEqual(start_t.clone(), pos_t.clone()),
            ]),
        ]);

        let proof = flat
            .prove(
                &context,
                values,
                &compound_goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("compound SIMD proof");
        proof_admission::accept_proof_evidence(&context, &compound_goal, &assumptions, &[], &proof)
            .unwrap();
    }

    #[test]
    fn flat_simd_terminates_cleanly_on_contradictory_cycle() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let ten = ScalarTerm::integer(integer, IntegerValue::Unsigned(10)).unwrap();
        let assumptions = [
            Proposition::LessOrEqual(left.clone(), right.clone()),
            Proposition::LessThan(right.clone(), left.clone()),
            Proposition::LessOrEqual(right.clone(), ten.clone()),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::LessOrEqual(left.clone(), ten);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("acyclic BoundStep DAG produces valid proof even on cyclic premises");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    }

    #[test]
    fn flat_simd_arith_def_propagation_passes_kernel_admission() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let y_id = ValueId::new(3).unwrap();
        let z_id = ValueId::new(4).unwrap();
        let context = PropositionContext::from_value_types([
            (a_id, kind),
            (b_id, kind),
            (y_id, kind),
            (z_id, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind]);
        let a_term = ScalarTerm::value(a_id, kind);
        let b_term = ScalarTerm::value(b_id, kind);
        let y_term = ScalarTerm::value(y_id, kind);
        let z_term = ScalarTerm::value(z_id, kind);
        let lit = |val| ScalarTerm::integer(integer, IntegerValue::Unsigned(val)).unwrap();

        let assumptions = [
            Proposition::LessOrEqual(lit(2), a_term.clone()),
            Proposition::LessOrEqual(a_term.clone(), lit(10)),
            Proposition::LessOrEqual(lit(1), b_term.clone()),
            Proposition::LessOrEqual(b_term.clone(), lit(5)),
        ];
        let axioms = [
            Proposition::Equal(
                y_term.clone(),
                ScalarTerm::exact_integer_add(integer, a_term.clone(), b_term.clone()).unwrap(),
            ),
            Proposition::Equal(
                z_term.clone(),
                ScalarTerm::exact_integer_add(integer, y_term.clone(), lit(1)).unwrap(),
            ),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(z_term.clone(), lit(16)),
            Proposition::LessOrEqual(lit(4), z_term.clone()),
        ]);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&axioms),
            )
            .expect("multi-wave ArithDef propagation proof");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
    }

    #[test]
    fn flat_equality_bfs_and_difference_transport_pass_kernel_admission() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap();
        let v4 = ValueId::new(4).unwrap();
        let len = ValueId::new(5).unwrap();
        let rem = ValueId::new(6).unwrap();
        let end = ValueId::new(7).unwrap();
        let context = PropositionContext::from_value_types([
            (v1, kind),
            (v2, kind),
            (v3, kind),
            (v4, kind),
            (len, kind),
            (rem, kind),
            (end, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind, kind, kind, kind]);
        let t = |id| ScalarTerm::value(id, kind);
        let assumptions = [
            Proposition::Equal(t(v1), t(v2)),
            Proposition::Equal(t(v3), t(v2)),
            Proposition::Equal(t(v3), t(v4)),
            Proposition::Equal(
                t(rem),
                ScalarTerm::exact_integer_subtract(integer, t(len), t(v1)).unwrap(),
            ),
            Proposition::LessOrEqual(t(v2), t(rem)),
            Proposition::Equal(
                t(end),
                ScalarTerm::exact_integer_add(integer, t(v1), t(v2)).unwrap(),
            ),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::Conjunction(vec![
            // 3-hop equality BFS across mixed directions
            Proposition::Equal(t(v1), t(v4)),
            // Difference-translated sum transport: end == v1 + v2 && v2 <= rem && rem == len - v1 => end <= len
            Proposition::LessOrEqual(t(end), t(len)),
            // Unsigned subtraction upper bound: rem == len - v1 => rem <= len
            Proposition::LessOrEqual(t(rem), t(len)),
        ]);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("equality BFS + difference transport proof");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    }
}
