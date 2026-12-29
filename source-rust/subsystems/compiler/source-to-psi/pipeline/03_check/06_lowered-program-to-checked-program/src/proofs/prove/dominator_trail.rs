//! Worker-owned, reversible facts. Search only proposes evidence. Admission
//! independently checks each rule and the synthetic conjunction.
use super::{
    IntegerType, IntegerValue, PrimitiveJudgment, PropId, Proposition, PropositionContext,
    ScalarTerm, ScalarType, ValueId, decide_primitive,
};
use proof_admission::{
    OnlineProofRule as Rule, OnlineProofStream, ProofError, ProofSystemMarker,
    verify_online_proof_stream,
};
use semantic_vocabulary::EvidenceIdentity;
use terminal_check_tables::{FactView, MachinePropositions, ScalarTermView, TermId};

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Origin {
    row: u32,
    parent: u32,
    part: u32,
}

// Direction occupies the low bit. The signedness is invariant for a slot.
// A separate u8 in addition to two u32s and a u64 would require 17 bytes.
struct BoundUndo {
    slot_and_direction: u32,
    old_val: u64,
    old_step: u32,
}
struct UfUndo {
    child: u32,
    parent: u32,
    rank: u32,
}
#[derive(Default, Clone, Copy)]
pub(crate) struct TrailWatermark {
    bounds: u32,
    unions: u32,
    steps: u32,
    rows: u32,
    seen: u32,
    unsigned: u32,
    signed: u32,
    adds: u32,
    signed_adds: u32,
    equalities: u32,
    origins: u32,
}
const _: () = {
    assert!(size_of::<BoundUndo>() == 16);
    assert!(size_of::<UfUndo>() == 12);
    assert!(size_of::<TrailWatermark>() == 44);
};

#[derive(Clone, Copy)]
struct BoundStep {
    bits: u64,
    source: u32,
    first: u32,
    second: u32,
}
#[derive(Default)]
struct RelEdgesSoA {
    left: Vec<u32>,
    right: Vec<u32>,
    source: Vec<u32>,
    strict: Vec<bool>,
}
impl RelEdgesSoA {
    fn truncate(&mut self, len: u32) {
        self.left.truncate(len as usize);
        self.right.truncate(len as usize);
        self.source.truncate(len as usize);
        self.strict.truncate(len as usize);
    }
}
#[derive(Clone, Copy)]
struct Definition {
    result: u32,
    left: u32,
    right: u32,
    literal: u64,
    add: bool,
    source: u32,
}

#[derive(Default)]
pub(crate) struct DominatorTrailState {
    offsets: Vec<u32>,
    slot_offsets: Vec<u32>,
    slot_value_ids: Vec<ValueId>,
    slot_types: Vec<IntegerType>,
    slot_kind: Vec<u8>,
    u64_lo: Vec<u64>,
    u64_hi: Vec<u64>,
    i64_lo: Vec<i64>,
    i64_hi: Vec<i64>,
    best: Vec<[u32; 2]>,
    steps: Vec<BoundStep>,
    bound_undo: Vec<BoundUndo>,
    uf_parent: Vec<u32>,
    uf_rank: Vec<u32>,
    uf_edge_premise: Vec<u32>,
    uf_undo: Vec<UfUndo>,
    rel_u64: RelEdgesSoA,
    rel_i64: RelEdgesSoA,
    arith_defs_u64: Vec<Definition>,
    arith_defs_i64: Vec<Definition>,
    nonval_eqs: Vec<u32>,
    prop_seen_bits: Vec<u64>,
    prop_seen_origin: Vec<u32>,
    prop_seen_trail: Vec<u32>,
    active_rows: Vec<u32>,
    origins: Vec<Origin>,
    needs_relaxation: bool,
    pub(crate) batch: TrailBatch,
}
fn length(len: usize) -> u32 {
    u32::try_from(len).expect("dense machine index")
}
fn number(bits: u64, signed: bool) -> i128 {
    if signed {
        i128::from(bits as i64)
    } else {
        i128::from(bits)
    }
}
fn literal(integer: IntegerType, bits: u64, signed: bool) -> Option<ScalarTerm> {
    ScalarTerm::integer(
        integer,
        if signed {
            IntegerValue::Signed(i128::from(bits as i64))
        } else {
            IntegerValue::Unsigned(u128::from(bits))
        },
    )
    .ok()
}
fn scalar_bits(term: &ScalarTerm) -> Option<u64> {
    let ScalarTerm::Integer { value, .. } = term else {
        return None;
    };
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(*raw).ok(),
        IntegerValue::Signed(raw) => Some(i64::try_from(*raw).ok()? as u64),
    }
}
impl DominatorTrailState {
    pub(crate) fn begin(&mut self, values: usize) {
        self.pop_watermark(TrailWatermark::default());
        self.offsets.clear();
        self.offsets.resize(values, NONE);
        self.slot_offsets.clear();
        self.slot_value_ids.clear();
        self.slot_types.clear();
        self.slot_kind.clear();
        self.u64_lo.clear();
        self.u64_hi.clear();
        self.i64_lo.clear();
        self.i64_hi.clear();
        self.best.clear();
        self.uf_parent.clear();
        self.uf_rank.clear();
        self.uf_edge_premise.clear();
        self.batch.derived.clear();
        self.batch.tokens.clear();
        self.batch.items.clear();
    }
    pub(crate) fn push_watermark(&self) -> TrailWatermark {
        TrailWatermark {
            bounds: length(self.bound_undo.len()),
            unions: length(self.uf_undo.len()),
            steps: length(self.steps.len()),
            rows: length(self.active_rows.len()),
            seen: length(self.prop_seen_trail.len()),
            unsigned: length(self.rel_u64.left.len()),
            signed: length(self.rel_i64.left.len()),
            adds: length(self.arith_defs_u64.len()),
            signed_adds: length(self.arith_defs_i64.len()),
            equalities: length(self.nonval_eqs.len()),
            origins: length(self.origins.len()),
        }
    }
    pub(crate) fn pop_watermark(&mut self, mark: TrailWatermark) {
        self.needs_relaxation |=
            self.origins.len() != mark.origins as usize || self.steps.len() != mark.steps as usize;
        while self.bound_undo.len() > mark.bounds as usize {
            let undo = self.bound_undo.pop().expect("logged bound");
            self.set(
                undo.slot_and_direction >> 1,
                undo.slot_and_direction & 1 != 0,
                undo.old_val,
                undo.old_step,
            );
        }
        for undo in self.uf_undo.drain(mark.unions as usize..).rev() {
            self.uf_parent[undo.child as usize] = undo.child;
            self.uf_edge_premise[undo.child as usize] = NONE;
            self.uf_rank[undo.parent as usize] = undo.rank;
        }
        for index in self.prop_seen_trail.drain(mark.seen as usize..) {
            self.prop_seen_bits[index as usize / 64] &= !(1 << (index % 64));
        }
        self.steps.truncate(mark.steps as usize);
        self.active_rows.truncate(mark.rows as usize);
        self.origins.truncate(mark.origins as usize);
        self.rel_u64.truncate(mark.unsigned);
        self.rel_i64.truncate(mark.signed);
        self.arith_defs_u64.truncate(mark.adds as usize);
        self.arith_defs_i64.truncate(mark.signed_adds as usize);
        self.nonval_eqs.truncate(mark.equalities as usize);
    }
    fn seen(&self, id: PropId) -> Option<u32> {
        let index = id.offset();
        (self.prop_seen_bits.get(index / 64)? & (1 << (index % 64)) != 0)
            .then(|| self.prop_seen_origin[index])
    }
    fn slot(&self, term: &ScalarTerm) -> Option<u32> {
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } = term
        else {
            return None;
        };
        let slot = *self.offsets.get(id.get() as usize - 1)?;
        (self.slot_types.get(slot as usize)? == integer).then_some(slot)
    }
    fn register(&mut self, term: &ScalarTerm) -> Option<u32> {
        if let Some(slot) = self.slot(term) {
            return Some(slot);
        }
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } = term
        else {
            return None;
        };
        let offset = self.offsets.get_mut(id.get() as usize - 1)?;
        if *offset != NONE || self.slot_types.len() >= 1 << 31 {
            return None;
        }
        let (kind, low, high) = super::flat::integer_storage_kind(*integer)?;
        let slot = length(self.slot_types.len());
        *offset = slot;
        self.slot_types.push(*integer);
        self.slot_value_ids.push(*id);
        self.slot_kind.push(kind);
        self.best.push([NONE; 2]);
        self.uf_parent.push(slot);
        self.uf_rank.push(0);
        self.uf_edge_premise.push(NONE);
        if kind == 0 {
            self.slot_offsets.push(length(self.u64_lo.len()));
            self.u64_lo.push(low);
            self.u64_hi.push(high);
        } else {
            self.slot_offsets.push(length(self.i64_lo.len()));
            self.i64_lo.push(low as i64);
            self.i64_hi.push(high as i64);
        }
        Some(slot)
    }
    fn root(&self, mut slot: u32) -> u32 {
        while self.uf_parent[slot as usize] != slot {
            slot = self.uf_parent[slot as usize];
        }
        slot
    }
    fn union(&mut self, left: u32, right: u32, source: u32) {
        let (mut parent, mut child) = (self.root(left), self.root(right));
        if parent == child {
            return;
        }
        if self.uf_rank[parent as usize] < self.uf_rank[child as usize] {
            std::mem::swap(&mut parent, &mut child);
        }
        let rank = self.uf_rank[parent as usize];
        self.uf_undo.push(UfUndo {
            child,
            parent,
            rank,
        });
        self.uf_parent[child as usize] = parent;
        self.uf_edge_premise[child as usize] = source;
        self.uf_rank[parent as usize] += u32::from(rank == self.uf_rank[child as usize]);
    }
    fn endpoint(&self, slot: u32, upper: bool) -> (u64, u32) {
        let index = self.slot_offsets[slot as usize] as usize;
        let bits = match (self.slot_kind[slot as usize] != 0, upper) {
            (false, false) => self.u64_lo[index],
            (false, true) => self.u64_hi[index],
            (true, false) => self.i64_lo[index] as u64,
            (true, true) => self.i64_hi[index] as u64,
        };
        (bits, self.best[slot as usize][upper as usize])
    }
    fn set(&mut self, slot: u32, upper: bool, bits: u64, step: u32) {
        let index = self.slot_offsets[slot as usize] as usize;
        match (self.slot_kind[slot as usize] != 0, upper) {
            (false, false) => self.u64_lo[index] = bits,
            (false, true) => self.u64_hi[index] = bits,
            (true, false) => self.i64_lo[index] = bits as i64,
            (true, true) => self.i64_hi[index] = bits as i64,
        }
        self.best[slot as usize][upper as usize] = step;
    }
    fn tighten(
        &mut self,
        slot: u32,
        upper: bool,
        value: i128,
        source: u32,
        first: u32,
        second: u32,
    ) {
        let (old_val, old_step) = self.endpoint(slot, upper);
        let signed = self.slot_kind[slot as usize] != 0;
        let previous = number(old_val, signed);
        if (upper && value >= previous) || (!upper && value <= previous) {
            return;
        }
        let bits = value as u64;
        if number(bits, signed) != value
            || literal(self.slot_types[slot as usize], bits, signed).is_none()
        {
            return;
        }
        let step = length(self.steps.len());
        self.bound_undo.push(BoundUndo {
            slot_and_direction: slot * 2 + u32::from(upper),
            old_val,
            old_step,
        });
        self.steps.push(BoundStep {
            bits,
            source,
            first,
            second,
        });
        self.set(slot, upper, bits, step);
    }
    fn relation(&mut self, left: &ScalarTerm, right: &ScalarTerm, source: u32, strict: bool) {
        if left.scalar_type() != right.scalar_type() {
            return;
        }
        let delta = i128::from(strict);
        if let Some(first) = self.register(left) {
            let signed = self.slot_kind[first as usize] != 0;
            if let Some(second) = self.register(right) {
                let edges = if signed {
                    &mut self.rel_i64
                } else {
                    &mut self.rel_u64
                };
                edges.left.push(first);
                edges.right.push(second);
                edges.source.push(source);
                edges.strict.push(strict);
            } else if let Some(bits) = scalar_bits(right) {
                self.tighten(
                    first,
                    true,
                    number(bits, signed) - delta,
                    source,
                    NONE,
                    NONE,
                );
            }
        } else if let Some(second) = self.register(right)
            && let Some(bits) = scalar_bits(left)
        {
            self.tighten(
                second,
                false,
                number(bits, self.slot_kind[second as usize] != 0) + delta,
                source,
                NONE,
                NONE,
            );
        }
    }
    pub(crate) fn ingest(
        &mut self,
        arena: &MachinePropositions,
        id: PropId,
        row: u32,
        axiom: bool,
    ) {
        self.active_rows.push(row);
        self.flatten(
            arena,
            id,
            Origin {
                row,
                parent: NONE,
                part: 0,
            },
            axiom,
            0,
        );
    }
    fn flatten(
        &mut self,
        arena: &MachinePropositions,
        id: PropId,
        origin: Origin,
        axiom: bool,

        depth: u8,
    ) {
        if self.seen(id).is_some() || depth > 16 {
            return;
        }
        let Some(view) = arena.view(id) else { return };
        let index = id.offset();
        if self.prop_seen_origin.len() <= index {
            self.prop_seen_origin.resize(index + 1, NONE);
            self.prop_seen_bits.resize(index / 64 + 1, 0);
        }
        let source = length(self.origins.len());
        self.origins.push(origin);
        self.needs_relaxation = true;
        self.prop_seen_origin[index] = source;
        self.prop_seen_bits[index / 64] |= 1 << (index % 64);
        self.prop_seen_trail.push(length(index));
        if let FactView::Conjunction(parts) = view {
            for (part, &child) in parts.iter().enumerate() {
                self.flatten(
                    arena,
                    child,
                    Origin {
                        row: origin.row,
                        parent: source,
                        part: length(part),
                    },
                    false,
                    depth + 1,
                );
            }
            return;
        }

        let (left, right, equal, strict) = match view {
            FactView::Equal(left, right) => (left, right, true, false),
            FactView::LessThan(left, right) => (left, right, false, true),
            FactView::LessOrEqual(left, right) => (left, right, false, false),
            FactView::Truth
            | FactView::Falsehood
            | FactView::CpuSupports(..)
            | FactView::Atom(..)
            | FactView::MathEqual(..)
            | FactView::MathLessThan(..)
            | FactView::MathLessOrEqual(..)
            | FactView::Conjunction(..)
            | FactView::Disjunction(..)
            | FactView::Implication(..)
            | FactView::Case { .. }
            | FactView::Other => return,
        };
        let leaf = |term: TermId| arena.scalar_view(term)?.leaf();
        if let (Some(first), Some(second)) = (leaf(left), leaf(right)) {
            self.record(&first, &second, source, equal, strict);
            return;
        }
        if !equal {
            return;
        }
        self.nonval_eqs.push(source);
        if !axiom {
            return;
        }
        let Some(ScalarTermView::Value(result_id, result_type)) = arena.scalar_view(left) else {
            return;
        };
        let Some(operation) = arena.scalar_view(right) else {
            return;
        };
        let (ScalarTermView::ExactAdd(integer, first, second)
        | ScalarTermView::ExactSub(integer, first, second)) = operation
        else {
            return;
        };
        let add = matches!(operation, ScalarTermView::ExactAdd(..));
        if result_type != ScalarType::Integer(integer) {
            return;
        }
        let Some(result) = self.register(&ScalarTerm::value(result_id, result_type)) else {
            return;
        };
        let Some(first) = leaf(first).and_then(|term| self.register(&term)) else {
            return;
        };
        let Some(operand) = arena.scalar_view(second) else {
            return;
        };
        let (second, literal) = if let ScalarTermView::Integer(kind, value) = operand {
            let Some(bits) = scalar_bits(&ScalarTerm::Integer {
                scalar_type: kind,
                value,
            }) else {
                return;
            };
            (NONE, bits)
        } else if let Some(slot) = operand.leaf().and_then(|term| self.register(&term)) {
            (slot, 0)
        } else {
            return;
        };
        let defs = if self.slot_kind[result as usize] == 0 {
            &mut self.arith_defs_u64
        } else {
            &mut self.arith_defs_i64
        };
        defs.push(Definition {
            result,
            left: first,
            right: second,
            literal,
            add,
            source,
        });
    }
    fn record(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
        source: u32,
        equal: bool,
        strict: bool,
    ) {
        self.relation(left, right, source, strict);
        if equal {
            self.relation(right, left, source, false);
            if let (Some(first), Some(second)) = (self.slot(left), self.slot(right)) {
                self.union(first, second, source);
            } else {
                self.nonval_eqs.push(source);
            }
        }
    }
    fn premise<'a>(
        &self,
        source: u32,
        resolve: impl Fn(u32) -> &'a Proposition + Copy,
    ) -> Option<&'a Proposition> {
        let origin = self.origins[source as usize];
        if origin.parent == NONE {
            return Some(resolve(origin.row));
        }
        let Proposition::Conjunction(parts) = self.premise(origin.parent, resolve)? else {
            return None;
        };
        parts.get(origin.part as usize)
    }
    fn relax(&mut self) {
        if !std::mem::take(&mut self.needs_relaxation) {
            return;
        }
        for _wave in 0..8 {
            let before = self.steps.len();
            for signed in [false, true] {
                let edges = if signed { &self.rel_i64 } else { &self.rel_u64 };
                for index in 0..edges.left.len() {
                    let edges = if signed { &self.rel_i64 } else { &self.rel_u64 };
                    let (left, right, source, delta) = (
                        edges.left[index],
                        edges.right[index],
                        edges.source[index],
                        i128::from(edges.strict[index]),
                    );
                    let (high, first) = self.endpoint(right, true);
                    let (low, second) = self.endpoint(left, false);
                    self.tighten(
                        left,
                        true,
                        number(high, signed) - delta,
                        source,
                        first,
                        NONE,
                    );
                    self.tighten(
                        right,
                        false,
                        number(low, signed) + delta,
                        source,
                        second,
                        NONE,
                    );
                }
                let defs = if signed {
                    &self.arith_defs_i64
                } else {
                    &self.arith_defs_u64
                };
                for index in 0..defs.len() {
                    let def = if signed {
                        self.arith_defs_i64[index]
                    } else {
                        self.arith_defs_u64[index]
                    };
                    for upper in [false, true] {
                        let (left, first) = self.endpoint(def.left, upper);
                        let (right, second) = if def.right == NONE {
                            (def.literal, NONE)
                        } else {
                            self.endpoint(def.right, upper == def.add)
                        };
                        let delta = number(right, signed);
                        self.tighten(
                            def.result,
                            upper,
                            number(left, signed) + if def.add { delta } else { -delta },
                            def.source,
                            first,
                            second,
                        );
                    }
                }
            }
            if self.steps.len() == before {
                break;
            }
        }
    }
}
fn operands(term: &ScalarTerm) -> Option<(bool, &ScalarTerm, &ScalarTerm)> {
    if let ScalarTerm::ExactIntegerAdd { left, right, .. } = term {
        Some((true, left, right))
    } else if let ScalarTerm::ExactIntegerSubtract { left, right, .. } = term {
        Some((false, left, right))
    } else {
        None
    }
}

#[derive(Clone)]
enum Statement {
    Goal,
    Citation,
    Derived(u32),
}
struct TrailToken {
    conclusion: Statement,
    rule: Rule,
    row: Option<u32>,
}
struct Item {
    index: usize,
    start: usize,
    end: usize,
    tier: u8,
}
#[derive(Default)]
pub(crate) struct TrailBatch {
    derived: Vec<Proposition>,
    tokens: Vec<TrailToken>,
    items: Vec<Item>,
}
struct Generator<'a, Resolve> {
    state: &'a DominatorTrailState,
    arena: &'a MachinePropositions,
    context: &'a PropositionContext,
    resolve: Resolve,
    derived: &'a mut Vec<Proposition>,
    tokens: &'a mut Vec<TrailToken>,
    start: usize,
}
impl DominatorTrailState {
    #[cfg(test)]
    pub(crate) fn query<'a>(
        &mut self,
        index: usize,
        goal: &Proposition,
        arena: &MachinePropositions,
        context: &PropositionContext,
        resolve: impl Fn(u32) -> &'a Proposition + Copy,
    ) {
        self.query_with_hint(index, goal, arena, context, resolve, None);
    }
    pub(crate) fn query_with_hint<'a>(
        &mut self,
        index: usize,
        goal: &Proposition,
        arena: &MachinePropositions,
        context: &PropositionContext,
        resolve: impl Fn(u32) -> &'a Proposition + Copy,
        hint: Option<usize>,
    ) {
        let mut tokens = std::mem::take(&mut self.batch.tokens);
        let start = tokens.len();
        let mut derived = std::mem::take(&mut self.batch.derived);
        let checkpoint = derived.len();
        if arena
            .lookup_existing(goal)
            .and_then(|id| self.seen(id))
            .is_none()
        {
            self.relax();
        }
        let mut generator = Generator {
            state: self,
            arena,
            context,
            resolve,
            derived: &mut derived,
            tokens: &mut tokens,
            start,
        };
        if generator.query_conjunction(goal, hint, 0).is_some() {
            let tier = 0;
            self.batch.items.push(Item {
                index,
                start,
                end: tokens.len(),
                tier,
            });
        } else {
            tokens.truncate(start);
            derived.truncate(checkpoint);
        }
        self.batch.derived = derived;
        self.batch.tokens = tokens;
    }
}
impl<'a, Resolve: Fn(u32) -> &'a Proposition + Copy> Generator<'_, Resolve> {
    fn emit(&mut self, conclusion: Proposition, rule: Rule) -> Option<()> {
        if self.tokens.len() - self.start >= 4096 {
            return None;
        }
        let conclusion = if self.tokens.len() == self.start {
            Statement::Goal
        } else {
            let index = length(self.derived.len());
            self.derived.push(conclusion);
            Statement::Derived(index)
        };
        self.tokens.push(TrailToken {
            conclusion,
            rule,
            row: None,
        });
        Some(())
    }
    fn cite(&mut self, source: u32) -> Option<()> {
        let origin = self.state.origins[source as usize];
        if origin.parent != NONE {
            let conclusion = self.state.premise(source, self.resolve)?.clone();
            self.emit(
                conclusion,
                Rule::ConjunctionElimination {
                    conjunct: origin.part as usize,
                },
            )?;
            return self.cite(origin.parent);
        }
        if self.tokens.len() - self.start >= 4096 {
            return None;
        }
        self.tokens.push(TrailToken {
            conclusion: Statement::Citation,
            rule: Rule::Assumption { index: 0 },
            row: Some(origin.row),
        });
        Some(())
    }
    fn exact(&self, goal: &Proposition) -> Option<u32> {
        self.state.seen(self.arena.lookup_existing(goal)?)
    }
    fn primitive(&mut self, goal: &Proposition, judgment: PrimitiveJudgment) -> Option<()> {
        decide_primitive(self.context, goal, judgment).ok()?;
        self.emit(goal.clone(), Rule::Primitive(judgment))
    }
    fn query_disjunct_hint(
        &mut self,
        goal: &Proposition,
        index: usize,
        arm: &Proposition,
        depth: u8,
    ) -> Option<()> {
        self.emit(goal.clone(), Rule::DisjunctionIntroduction { index })?;
        self.goal(arm, depth + 1)
    }
    fn query_conjunction(
        &mut self,
        goal: &Proposition,
        hint: Option<usize>,
        depth: u8,
    ) -> Option<()> {
        if depth > 12 {
            return None;
        }
        if let Some(source) = self.exact(goal) {
            return self.cite(source);
        }
        if let Proposition::Conjunction(parts) = goal {
            self.emit(
                goal.clone(),
                Rule::ConjunctionIntroduction { count: parts.len() },
            )?;
            for part in parts {
                self.query_conjunction(part, hint, depth + 1)?;
            }
            return Some(());
        }
        if let (Proposition::Disjunction(arms), Some(index)) = (goal, hint) {
            return self.query_disjunct_hint(goal, index, arms.get(index)?, depth);
        }
        self.goal(goal, depth)
    }
    fn goal(&mut self, goal: &Proposition, depth: u8) -> Option<()> {
        if depth > 12 {
            return None;
        }
        if let Some(source) = self.exact(goal) {
            return self.cite(source);
        }
        if matches!(goal, Proposition::Conjunction(_)) {
            return self.query_conjunction(goal, None, depth);
        }
        if matches!(goal, Proposition::Truth) {
            return self.primitive(goal, PrimitiveJudgment::Truth);
        }
        if let Proposition::Equal(left, right) = goal {
            if left == right {
                return self.primitive(goal, PrimitiveJudgment::ReflexiveEquality);
            }
            if let Some(source) = self.exact(&Proposition::Equal(right.clone(), left.clone())) {
                self.emit(goal.clone(), Rule::EqualitySymmetry)?;
                return self.cite(source);
            }
            if let (Some(first), Some(second)) = (self.state.slot(left), self.state.slot(right))
                && self.state.root(first) == self.state.root(second)
            {
                return self.path(first, second, true, false);
            }
            for &source in &self.state.nonval_eqs {
                if let Proposition::Equal(first, second) =
                    self.state.premise(source, self.resolve)?
                {
                    let other = if first == left {
                        second
                    } else if second == left {
                        first
                    } else {
                        continue;
                    };
                    if let Some(tail) =
                        self.exact(&Proposition::Equal(other.clone(), right.clone()))
                    {
                        self.emit(
                            goal.clone(),
                            Rule::EqualityTransitivity { right_first: false },
                        )?;
                        self.oriented(source, left, other, true)?;
                        return self.cite(tail);
                    }
                }
            }
            return self.primitive(goal, PrimitiveJudgment::ClosedIntegerRelation);
        }
        if let Proposition::LessOrEqual(left, right) = goal {
            for stronger in [
                Proposition::LessThan(left.clone(), right.clone()),
                Proposition::Equal(left.clone(), right.clone()),
            ] {
                if let Some(source) = self.exact(&stronger) {
                    self.emit(goal.clone(), Rule::IntegerOrderWeakening)?;
                    return self.cite(source);
                }
            }
            if left == right {
                self.emit(goal.clone(), Rule::IntegerOrderWeakening)?;
                return self.primitive(
                    &Proposition::Equal(left.clone(), right.clone()),
                    PrimitiveJudgment::ReflexiveEquality,
                );
            }
            if self
                .primitive(goal, PrimitiveJudgment::IntegerCarrierBound)
                .is_some()
            {
                return Some(());
            }
        }
        if let Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) = goal {
            if left.scalar_type() != right.scalar_type() {
                return None;
            }
            let strict = matches!(goal, Proposition::LessThan(..));
            if let (Some(first), Some(second)) = (self.state.slot(left), self.state.slot(right)) {
                let mark = self.tokens.len();
                let checkpoint = self.derived.len();
                if self.path(first, second, false, strict).is_some() {
                    return Some(());
                }
                self.tokens.truncate(mark);
                self.derived.truncate(checkpoint);
                let (high, first_step) = self.state.endpoint(first, true);
                let (low, second_step) = self.state.endpoint(second, false);
                let signed = self.state.slot_kind[first as usize] != 0;
                if number(high, signed) + i128::from(strict) > number(low, signed) {
                    return None;
                }
                let middle = self.literal(first, high)?;
                self.emit(goal.clone(), transitivity(strict))?;
                self.bound(first, true, first_step, 0)?;
                if high != low {
                    self.emit(
                        order(middle.clone(), right.clone(), strict),
                        transitivity(strict),
                    )?;
                    self.primitive(
                        &order(middle, self.literal(second, low)?, strict),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    )?;
                }
                return self.bound(second, false, second_step, 0);
            }
            let (slot, upper, target) = if let Some(slot) = self.state.slot(left) {
                (slot, true, scalar_bits(right)?)
            } else if let Some(slot) = self.state.slot(right) {
                (slot, false, scalar_bits(left)?)
            } else {
                return self.primitive(goal, PrimitiveJudgment::ClosedIntegerRelation);
            };
            let (bits, step) = self.state.endpoint(slot, upper);
            if bits == target && !strict {
                return self.bound(slot, upper, step, 0);
            }
            let middle = self.literal(slot, bits)?;
            self.emit(goal.clone(), transitivity(strict))?;
            if upper {
                self.bound(slot, true, step, 0)?;
                self.primitive(
                    &order(middle, right.clone(), strict),
                    PrimitiveJudgment::ClosedIntegerRelation,
                )
            } else {
                self.primitive(
                    &order(left.clone(), middle, strict),
                    PrimitiveJudgment::ClosedIntegerRelation,
                )?;
                self.bound(slot, false, step, 0)
            }
        } else if matches!(
            goal,
            Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        ) {
            if self
                .primitive(goal, PrimitiveJudgment::ReflexiveEquality)
                .is_some()
                || self
                    .primitive(goal, PrimitiveJudgment::ClosedIntegerRelation)
                    .is_some()
                || self
                    .primitive(goal, PrimitiveJudgment::IntegerCarrierBound)
                    .is_some()
            {
                return Some(());
            }
            let fixed = proof_admission::lower_integer_math_relation(goal)?;
            if proof_admission::lift_fixed_integer_relation(&fixed).as_ref() != Some(goal) {
                return None;
            }
            self.emit(goal.clone(), Rule::ImplicationElimination)?;
            self.goal(&fixed, depth + 1)?;
            self.emit(
                Proposition::Implication {
                    premise: Box::new(fixed),
                    conclusion: Box::new(goal.clone()),
                },
                Rule::ImplicationIntroduction,
            )?;
            self.emit(goal.clone(), Rule::Assumption { index: usize::MAX })
        } else {
            None
        }
    }
    fn subject(&self, slot: u32) -> ScalarTerm {
        ScalarTerm::value(
            self.state.slot_value_ids[slot as usize],
            ScalarType::Integer(self.state.slot_types[slot as usize]),
        )
    }
    fn literal(&self, slot: u32, bits: u64) -> Option<ScalarTerm> {
        literal(
            self.state.slot_types[slot as usize],
            bits,
            self.state.slot_kind[slot as usize] != 0,
        )
    }
    fn oriented(
        &mut self,
        source: u32,
        left: &ScalarTerm,
        right: &ScalarTerm,
        equal: bool,
    ) -> Option<()> {
        let premise = self.state.premise(source, self.resolve)?;
        if let Proposition::Equal(first, second) = premise {
            if !equal {
                self.emit(
                    Proposition::LessOrEqual(left.clone(), right.clone()),
                    Rule::IntegerOrderWeakening,
                )?;
            }
            if first == right && second == left {
                self.emit(
                    Proposition::Equal(left.clone(), right.clone()),
                    Rule::EqualitySymmetry,
                )?;
            } else if first != left || second != right {
                return None;
            }
        }
        self.cite(source)
    }
    // The union forest establishes connectivity. Its labels refer to real
    // equalities between endpoints, which need not themselves be the roots.
    fn path(&mut self, first: u32, last: u32, equal: bool, strict: bool) -> Option<()> {
        let mut queue = [(NONE, NONE, NONE, false); 64];
        queue[0] = (first, NONE, NONE, false);
        let mut end = 1;
        let mut cursor = 0;
        let edges = if self.state.slot_kind[first as usize] == 0 {
            &self.state.rel_u64
        } else {
            &self.state.rel_i64
        };
        while cursor < end {
            let (slot, _, _, prior_strict) = queue[cursor];
            if slot == last && (!strict || prior_strict) {
                break;
            }
            let mut visit = |next: u32, source: u32, is_strict: bool| {
                let any = prior_strict || is_strict;
                if end < queue.len()
                    && !queue[..end]
                        .iter()
                        .any(|entry| entry.0 == next && (!strict || entry.3 == any))
                {
                    queue[end] = (next, length(cursor), source, any);
                    end += 1;
                }
            };
            if equal {
                for undo in &self.state.uf_undo {
                    let source = self.state.uf_edge_premise[undo.child as usize];
                    let Proposition::Equal(left, right) =
                        self.state.premise(source, self.resolve)?
                    else {
                        return None;
                    };
                    let (left, right) = (self.state.slot(left)?, self.state.slot(right)?);
                    if left == slot {
                        visit(right, source, false)
                    } else if right == slot {
                        visit(left, source, false)
                    }
                }
            } else {
                for index in 0..edges.left.len() {
                    if edges.left[index] == slot {
                        visit(edges.right[index], edges.source[index], edges.strict[index]);
                    }
                }
            }
            cursor += 1;
        }
        if cursor == end || cursor == 0 {
            return None;
        }
        if !equal && !strict && queue[cursor].3 {
            self.emit(
                order(self.subject(first), self.subject(last), false),
                Rule::IntegerOrderWeakening,
            )?;
        }
        // Decode the last edge first, then the prefix.
        while cursor > 0 {
            let (slot, parent, source, any_strict) = queue[cursor];
            if parent != 0 {
                if equal {
                    self.emit(
                        Proposition::Equal(self.subject(first), self.subject(slot)),
                        Rule::EqualityTransitivity { right_first: true },
                    )?;
                } else {
                    self.emit(
                        order(self.subject(first), self.subject(slot), any_strict),
                        if any_strict {
                            Rule::IntegerStrictOrderTransitivity { right_first: true }
                        } else {
                            Rule::IntegerLessOrEqualTransitivity { right_first: true }
                        },
                    )?;
                }
            }
            cursor = parent as usize;
            self.oriented(
                source,
                &self.subject(queue[cursor].0),
                &self.subject(slot),
                equal,
            )?;
        }
        Some(())
    }
    fn step_bits(&self, slot: u32, upper: bool, step: u32) -> Option<u64> {
        if step != NONE {
            return Some(self.state.steps[step as usize].bits);
        }
        let (_, low, high) =
            super::flat::integer_storage_kind(self.state.slot_types[slot as usize])?;
        Some(if upper { high } else { low })
    }
    fn bound(&mut self, slot: u32, upper: bool, step: u32, depth: u8) -> Option<()> {
        if depth > 32 {
            return None;
        }
        let subject = self.subject(slot);
        let limit = self.literal(slot, self.step_bits(slot, upper, step)?)?;
        let goal = if upper {
            order(subject.clone(), limit, false)
        } else {
            order(limit, subject.clone(), false)
        };
        if step == NONE {
            return self.primitive(&goal, PrimitiveJudgment::IntegerCarrierBound);
        }
        let BoundStep {
            source,
            first,
            second,
            ..
        } = self.state.steps[step as usize];
        let premise = self.state.premise(source, self.resolve)?;
        let (left, right) = if let Proposition::Equal(left, right) = premise {
            if left == &subject
                && let Some((add, left, right)) = operands(right)
            {
                self.emit(
                    goal,
                    if add {
                        Rule::IntegerExactAddDefinitionBound {
                            definition_axiom: 0,
                        }
                    } else {
                        Rule::IntegerExactSubtractDefinitionBound {
                            definition_axiom: 0,
                        }
                    },
                )?;
                self.tokens.last_mut()?.row = Some(self.state.origins[source as usize].row);
                self.bound(self.state.slot(left)?, upper, first, depth + 1)?;
                if scalar_bits(right).is_some() {
                    return self.emit(
                        Proposition::Truth,
                        Rule::Primitive(PrimitiveJudgment::Truth),
                    );
                }
                return self.bound(self.state.slot(right)?, upper == add, second, depth + 1);
            }
            if (left == &subject) == upper {
                (left, right)
            } else {
                (right, left)
            }
        } else if let Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) =
            premise
        {
            (left, right)
        } else {
            return None;
        };
        let strict = matches!(premise, Proposition::LessThan(..));
        let other = if upper { right } else { left };
        if strict {
            self.emit(goal.clone(), Rule::IntegerOrderDiscreteness)?;
        }
        if let Some(parent) = self.state.slot(other) {
            let limit = self.literal(parent, self.step_bits(parent, upper, first)?)?;
            let chained = if upper {
                order(subject, limit, strict)
            } else {
                order(limit, subject, strict)
            };
            self.emit(chained, transitivity(strict))?;
            if !upper {
                self.bound(parent, false, first, depth + 1)?;
            }
            self.oriented(source, left, right, false)?;
            if upper {
                self.bound(parent, true, first, depth + 1)?;
            }
            Some(())
        } else {
            self.oriented(source, left, right, false)
        }
    }
}
fn order(left: ScalarTerm, right: ScalarTerm, strict: bool) -> Proposition {
    if strict {
        Proposition::LessThan(left, right)
    } else {
        Proposition::LessOrEqual(left, right)
    }
}
fn transitivity(strict: bool) -> Rule {
    if strict {
        Rule::IntegerStrictOrderTransitivity { right_first: false }
    } else {
        Rule::IntegerLessOrEqualTransitivity { right_first: false }
    }
}

struct TrailProofStream<'a> {
    tokens: &'a [TrailToken],
    items: &'a [Item],
    position: usize,
    pending: usize,
    mapping: &'a [(bool, usize)],
    assumptions: &'a [Proposition],
    axioms: &'a [Proposition],
    derived: &'a [Proposition],
    goals: &'a [Proposition],
}
fn invalid() -> ProofError {
    ProofError::RulePremiseMismatch("dominator trail")
}
impl TrailProofStream<'_> {
    fn read_token(&mut self) -> Result<(Option<Proposition>, Rule), ProofError> {
        let item = self.items.first().ok_or_else(invalid)?;
        let token = self
            .tokens
            .get(item.start + self.position)
            .ok_or_else(invalid)?;
        let conclusion = match token.conclusion {
            Statement::Goal => self.goals.get(self.goals.len() - self.items.len()),
            Statement::Derived(index) => self.derived.get(index as usize),
            Statement::Citation => {
                let &(axiom, index) = self
                    .mapping
                    .get(token.row.ok_or_else(invalid)? as usize)
                    .ok_or_else(invalid)?;
                if axiom {
                    self.axioms.get(index)
                } else {
                    self.assumptions.get(index)
                }
            }
        }
        .ok_or_else(invalid)?;
        // A malformed child count must never let a proof consume a sibling's
        // citations. Each range encodes precisely one complete preorder tree.
        self.pending = self
            .pending
            .checked_sub(1)
            .and_then(|rest| rest.checked_add(token.rule.child_count().ok()?))
            .ok_or_else(invalid)?;
        self.position += 1;
        if (self.pending == 0) != (item.start + self.position == item.end) {
            return Err(invalid());
        }
        if self.pending == 0 {
            self.pending = 1;
            self.items = &self.items[1..];
            self.position = 0;
        }
        let mut rule = token.rule.clone();
        if let Some(row) = token.row {
            let &(axiom, index) = self.mapping.get(row as usize).ok_or_else(invalid)?;
            if let Rule::IntegerExactAddDefinitionBound { definition_axiom }
            | Rule::IntegerExactSubtractDefinitionBound { definition_axiom } = &mut rule
            {
                if !axiom {
                    return Err(invalid());
                }
                *definition_axiom = index;
            } else if matches!(rule, Rule::Assumption { .. }) {
                rule = if axiom {
                    Rule::SemanticAxiom { index }
                } else {
                    Rule::Assumption { index }
                };
            } else {
                return Err(invalid());
            }
        } else if matches!(rule, Rule::Assumption { index: usize::MAX }) {
            rule = Rule::Assumption {
                index: self.assumptions.len(),
            };
        } else if matches!(
            rule,
            Rule::Assumption { .. }
                | Rule::SemanticAxiom { .. }
                | Rule::IntegerExactAddDefinitionBound { .. }
                | Rule::IntegerExactSubtractDefinitionBound { .. }
        ) {
            return Err(invalid());
        }
        Ok((Some(conclusion.clone()), rule))
    }
}
impl OnlineProofStream for TrailProofStream<'_> {
    const NEEDS_CHILD_CONCLUSIONS: bool = false;
    fn next_root(&mut self, goal: &Proposition) -> Result<(Option<Proposition>, Rule), ProofError> {
        // Psi rejects singleton conjunctions. One item is already a root.
        if self.items.len() == 1 {
            return self.read_token();
        }
        Ok((
            Some(goal.clone()),
            Rule::ConjunctionIntroduction {
                count: self.items.len(),
            },
        ))
    }
    fn next_child(
        &mut self,
        _parent: &Rule,
        _conclusion: Option<&Proposition>,
        _siblings: &[&Proposition],
        _position: usize,
    ) -> Result<(Option<Proposition>, Rule), ProofError> {
        self.read_token()
    }
    fn finish_regular_node(
        &mut self,
        _rule: &Rule,
        conclusion: Option<Proposition>,
        _children: &[&Proposition],
    ) -> Result<Proposition, ProofError> {
        conclusion.ok_or_else(invalid)
    }
    fn push_local_scope(&mut self, _assumption: Option<Proposition>) {}
    fn pop_local_scope(&mut self) {}
    fn finish(&mut self) -> Result<(), ProofError> {
        if self.items.is_empty() {
            Ok(())
        } else {
            Err(invalid())
        }
    }
}
pub(crate) struct Verified {
    pub(crate) index: usize,
    pub(crate) assumptions: Vec<Proposition>,
    pub(crate) axioms: Vec<Proposition>,
}
impl TrailBatch {
    pub(crate) fn verify<'a>(
        &mut self,
        context: &PropositionContext,
        row_count: usize,
        goal: impl Fn(usize) -> &'a Proposition,
        premise: impl Fn(usize, u32) -> Option<(bool, &'a Proposition)>,
    ) -> Vec<Result<Verified, usize>> {
        let mut results = Vec::with_capacity(self.items.len());
        if self.items.is_empty() {
            return results;
        }
        let mut mapping = vec![(false, usize::MAX); row_count];
        let mut checked_rows = vec![None; row_count];
        let mut premises = Vec::with_capacity(self.items.len());
        let mut common = 0;
        for item in &mut self.items {
            let mut verified = Verified {
                index: item.index,
                assumptions: Vec::new(),
                axioms: Vec::new(),
            };
            let mut valid = true;
            for token in &self.tokens[item.start..item.end] {
                if let Some(row) = token.row {
                    let Some(checked) = checked_rows.get_mut(row as usize) else {
                        valid = false;
                        break;
                    };
                    let Some((axiom, prop)) = premise(item.index, row) else {
                        valid = false;
                        break;
                    };
                    *checked = Some((axiom, prop));
                    let list = if axiom {
                        &mut verified.axioms
                    } else {
                        &mut verified.assumptions
                    };
                    if !list.contains(prop) {
                        list.push(prop.clone());
                    }
                }
            }
            if !valid || verified.assumptions.len() + verified.axioms.len() > 1024 {
                results.push(Err(item.index));
                item.end = item.start;
                continue;
            }
            item.tier = TrailProofStream::integer_theory_bucket(
                goal(item.index),
                &verified.assumptions,
                &verified.axioms,
            );
            if item.tier <= 3 {
                common = common.max(item.tier);
            }
            premises.push(Some(verified));
        }
        self.items.retain(|item| item.start < item.end);
        // Sort an index into the verified premise lists along with each token range.
        for (index, item) in self.items.iter_mut().enumerate() {
            item.index = index;
            if item.tier <= 3 {
                item.tier = common;
            }
        }
        self.items.sort_unstable_by_key(|item| item.tier);
        let mut remaining = self.items.as_slice();
        while let Some(head) = remaining.first() {
            let (items_limit, nodes_limit) = if head.tier <= 1 {
                (512, 32768)
            } else if head.tier == 2 {
                (512, 24576)
            } else {
                (256, 32768)
            };
            let (mut size, mut nodes, mut rows) = (0, 0, 0);
            for item in remaining.iter().take(items_limit) {
                let entry = premises[item.index].as_ref().expect("unconsumed item");
                rows += entry.assumptions.len() + entry.axioms.len();
                nodes += item.end - item.start;
                if item.tier != head.tier || (size != 0 && (nodes > nodes_limit || rows > 1024)) {
                    break;
                }
                size += 1;
            }
            let (chunk, rest) = remaining.split_at(size);
            remaining = rest;
            let (mut assumptions, mut axioms, mut goals) =
                (Vec::new(), Vec::new(), Vec::with_capacity(size));
            for item in chunk {
                let index = premises[item.index]
                    .as_ref()
                    .expect("unconsumed item")
                    .index;
                goals.push(goal(index).clone());
                for token in &self.tokens[item.start..item.end] {
                    if let Some(row) = token.row
                        && mapping[row as usize].1 == usize::MAX
                    {
                        let (axiom, prop) =
                            checked_rows[row as usize].expect("checked immutable premise");
                        let union = if axiom { &mut axioms } else { &mut assumptions };
                        let slot =
                            union
                                .iter()
                                .position(|prior| prior == prop)
                                .unwrap_or_else(|| {
                                    union.push(prop.clone());
                                    union.len() - 1
                                });
                        mapping[row as usize] = (axiom, slot);
                    }
                }
            }
            let conjunction;
            let (root, parts) = if goals.len() == 1 {
                (&goals[0], goals.as_slice())
            } else {
                conjunction = Proposition::Conjunction(goals);
                let Proposition::Conjunction(ref parts) = conjunction else {
                    unreachable!("constructed conjunction")
                };
                (&conjunction, parts.as_slice())
            };
            let mut stream = TrailProofStream {
                tokens: &self.tokens,
                items: chunk,
                position: 0,
                pending: 1,
                mapping: &mapping,
                assumptions: &assumptions,
                axioms: &axioms,
                derived: &self.derived,
                goals: parts,
            };
            let accepted = verify_online_proof_stream(
                context,
                root,
                &assumptions,
                &axioms,
                EvidenceIdentity::new(1).expect("positive identity"),
                ProofSystemMarker::CURRENT,
                &mut stream,
            )
            .is_ok();
            for item in chunk {
                for token in &self.tokens[item.start..item.end] {
                    if let Some(row) = token.row {
                        mapping[row as usize].1 = usize::MAX;
                    }
                }
                let entry = premises[item.index].take().expect("unique item");
                results.push(if accepted {
                    Ok(entry)
                } else {
                    Err(entry.index)
                });
            }
        }
        self.items.clear();
        self.tokens.clear();
        self.derived.clear();
        results
    }
}

pub(crate) fn eligible(graph: &crate::Graph, mode: crate::AutomaticDischargeMode) -> bool {
    mode != crate::AutomaticDischargeMode::FloorOnly && !graph.has_vector_control_writes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;
    fn integer() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    }
    fn value(index: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(index).unwrap(), ScalarType::Integer(integer()))
    }
    fn constant(bits: u64) -> ScalarTerm {
        literal(integer(), bits, false).unwrap()
    }
    fn context() -> PropositionContext {
        PropositionContext::from_value_types(
            (1..=3).map(|index| (ValueId::new(index).unwrap(), ScalarType::Integer(integer()))),
        )
        .unwrap()
    }

    #[test]
    fn sibling_branch_and_loop_backedge_do_not_leak() {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = context();
        trail.begin(3);
        let then = Proposition::Conjunction(vec![
            Proposition::Equal(value(1), value(2)),
            order(value(2), constant(7), false),
        ]);
        let id = arena.intern_ref(&then);
        let goal = order(value(1), constant(8), true);
        let branch = trail.push_watermark();
        trail.ingest(&arena, id, 0, false);
        trail.query(0, &goal, &arena, &context, |_| &then);
        assert_eq!(trail.batch.items.len(), 1);
        assert!(
            trail
                .batch
                .verify(&context, 1, |_| &goal, |_, _| Some((false, &then)))[0]
                .is_ok()
        );
        trail.pop_watermark(branch);
        trail.query(0, &goal, &arena, &context, |_| &then);
        assert!(trail.batch.items.is_empty());
        assert_ne!(trail.root(0), trail.root(1));
        let latch = trail.push_watermark();
        trail.ingest(&arena, id, 0, false);
        trail.query(0, &then, &arena, &context, |_| &then);
        assert_eq!(trail.batch.items.len(), 1);
        trail.pop_watermark(latch);
        trail.query(1, &then, &arena, &context, |_| &then);
        assert_eq!(trail.batch.items.len(), 1);
        assert!(trail.seen(id).is_none());
    }

    #[test]
    fn a_disjunction_does_not_establish_either_arm() {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        trail.begin(3);
        let left = order(value(1), constant(5), true);
        let right = order(value(2), constant(6), true);
        let either = Proposition::Disjunction(vec![left.clone(), right.clone()]);
        let id = arena.intern_ref(&either);
        trail.ingest(&arena, id, 0, false);
        for goal in [&left, &right] {
            trail.query(0, goal, &arena, &context(), |_| &either);
        }
        assert!(trail.batch.items.is_empty());
    }

    #[test]
    fn hinted_conjunction_requires_the_admitted_arm_index() {
        let context = context();
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let fact = order(value(1), constant(5), false);
        let id = arena.intern_ref(&fact);
        let goal = Proposition::Conjunction(vec![
            Proposition::Disjunction(vec![Proposition::Falsehood, fact.clone()]),
            order(value(1), constant(6), true),
        ]);
        for corrupt in [false, true] {
            trail.begin(3);
            trail.ingest(&arena, id, 0, false);
            trail.query_with_hint(0, &goal, &arena, &context, |_| &fact, Some(2));
            assert!(trail.batch.items.is_empty());
            trail.query_with_hint(0, &goal, &arena, &context, |_| &fact, Some(1));
            assert_eq!(trail.batch.items.len(), 1);
            if corrupt {
                trail.batch.tokens[1].rule = Rule::DisjunctionIntroduction { index: 0 };
            }
            let results = trail
                .batch
                .verify(&context, 1, |_| &goal, |_, _| Some((false, &fact)));
            assert_eq!(results[0].is_err(), corrupt);
        }
    }
    #[test]
    fn rejects_tampered_stream_as_a_whole() {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = context();
        let fact = order(value(1), constant(5), true);
        let id = arena.intern_ref(&fact);
        for corrupt in [false, true] {
            trail.begin(3);
            trail.ingest(&arena, id, 0, false);
            for index in 0..2 {
                trail.query(index, &fact, &arena, &context, |_| &fact);
            }
            if corrupt {
                trail.batch.tokens[1].rule = Rule::Primitive(PrimitiveJudgment::Truth);
                trail.batch.tokens[1].row = None;
                trail.batch.tokens[1].conclusion = Statement::Goal;
            }
            let results = trail
                .batch
                .verify(&context, 1, |_| &fact, |_, _| Some((false, &fact)));
            assert_eq!(results.len(), 2);
            assert!(results.iter().all(|result| result.is_err() == corrupt));
        }
    }

    #[test]
    fn exact_add_and_subtract_bounds_are_admitted_together() {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = context();
        let rows = [
            order(value(1), constant(10), false),
            Proposition::Equal(
                value(2),
                ScalarTerm::exact_integer_add(integer(), value(1), constant(2)).unwrap(),
            ),
            Proposition::Equal(
                value(3),
                ScalarTerm::exact_integer_subtract(integer(), value(2), constant(1)).unwrap(),
            ),
        ];
        trail.begin(3);
        let resolve = |index: u32| &rows[index as usize];
        for (index, row) in rows.iter().enumerate() {
            let id = arena.intern_ref(row);
            trail.ingest(&arena, id, length(index), index != 0);
        }
        let goals = [
            order(value(2), constant(12), false),
            order(value(3), constant(11), false),
        ];
        for (index, goal) in goals.iter().enumerate() {
            trail.query(index, goal, &arena, &context, resolve);
        }
        let verdicts = trail.batch.verify(
            &context,
            rows.len(),
            |index| &goals[index],
            |_, index| Some((index != 0, resolve(index))),
        );
        assert_eq!(verdicts.len(), 2);
        assert!(verdicts.iter().all(Result::is_ok));
    }

    #[test]
    fn transitive_equalities_and_mixed_strict_paths_use_only_live_edges() {
        let context = context();
        let mut trail = DominatorTrailState::default();
        for equal in [false, true] {
            let mut arena = MachinePropositions::default();
            let rows = if equal {
                [
                    Proposition::Equal(value(2), value(1)),
                    Proposition::Equal(value(2), value(3)),
                ]
            } else {
                [
                    order(value(1), value(2), false),
                    order(value(2), value(3), true),
                ]
            };
            let goal = if equal {
                Proposition::Equal(value(1), value(3))
            } else {
                order(value(1), value(3), true)
            };
            let resolve = |index: u32| &rows[index as usize];
            trail.begin(3);
            let first = arena.intern_ref(&rows[0]);
            trail.ingest(&arena, first, 0, false);
            let mark = trail.push_watermark();
            let second = arena.intern_ref(&rows[1]);
            trail.ingest(&arena, second, 1, false);
            trail.query(0, &goal, &arena, &context, resolve);
            assert_eq!(trail.batch.items.len(), 1);
            let results =
                trail
                    .batch
                    .verify(&context, 2, |_| &goal, |_, row| Some((false, resolve(row))));
            assert!(results[0].is_ok());
            trail.pop_watermark(mark);
            trail.query(0, &goal, &arena, &context, resolve);
            assert!(trail.batch.items.is_empty());
        }
    }

    #[test]
    fn live_trail_for_thirty_three_integer_operations_fits_sixteen_kib() {
        // Count live elements (including proof output), not reserved capacity
        // left behind by a larger machine or the immutable input tables.
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = PropositionContext::from_value_types(
            (1..=33).map(|index| (ValueId::new(index).unwrap(), ScalarType::Integer(integer()))),
        )
        .unwrap();
        let rows: Vec<_> = (1..=33)
            .map(|index| order(value(index), constant(index), false))
            .collect();
        let resolve = |index: u32| &rows[index as usize];
        trail.begin(rows.len());
        for (index, goal) in rows.iter().enumerate() {
            let id = arena.intern_ref(goal);
            trail.ingest(&arena, id, length(index), false);
            trail.query(index, goal, &arena, &context, resolve);
        }
        assert_eq!(trail.batch.items.len(), 33);
        macro_rules! live {
            ($($column:expr),+)=>{0 $(+std::mem::size_of_val($column.as_slice()))+};
        }
        let edges =
            |edges: &RelEdgesSoA| live!(edges.left, edges.right, edges.source, edges.strict);
        let bytes = size_of::<DominatorTrailState>()
            + size_of::<TrailWatermark>()
            + edges(&trail.rel_u64)
            + edges(&trail.rel_i64)
            + live!(
                trail.offsets,
                trail.slot_offsets,
                trail.slot_value_ids,
                trail.slot_types,
                trail.slot_kind,
                trail.u64_lo,
                trail.u64_hi,
                trail.i64_lo,
                trail.i64_hi,
                trail.best,
                trail.steps,
                trail.bound_undo,
                trail.uf_parent,
                trail.uf_rank,
                trail.uf_edge_premise,
                trail.uf_undo,
                trail.arith_defs_u64,
                trail.arith_defs_i64,
                trail.nonval_eqs,
                trail.prop_seen_bits,
                trail.prop_seen_origin,
                trail.prop_seen_trail,
                trail.active_rows,
                trail.origins,
                trail.batch.tokens,
                trail.batch.items,
                trail.batch.derived
            );
        assert!(bytes <= 16 * 1024, "live trail uses {bytes} bytes");
    }

    #[test]
    fn control_register_writes_disable_trail() {
        let mut input = crate::test_pipeline::lower_entry_with_core(
            "machine entry(number: u64) -> u64 { transition { _ -> number +% 1u64 } }",
        );
        let machine = input
            .module
            .machines
            .iter_mut()
            .find(|body| body.blocks.iter().any(|block| !block.operations.is_empty()))
            .unwrap();
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = crate::Graph::new(machine.id, machine, tables).unwrap();
        assert!(eligible(&graph, crate::AutomaticDischargeMode::Default));
        assert!(!eligible(&graph, crate::AutomaticDischargeMode::FloorOnly));
        for register in [
            terminal_psi::ControlRegister::Cr0,
            terminal_psi::ControlRegister::Cr4,
        ] {
            let operation = machine
                .blocks
                .iter_mut()
                .flat_map(|block| block.operations.iter_mut())
                .next()
                .unwrap();
            operation.kind = terminal_psi::OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::Write {
                    register: terminal_psi::SystemRegister::Control(register),
                    value: ValueId::new(1).unwrap(),
                },
            };
            let graph = crate::Graph::new(machine.id, machine, tables).unwrap();
            assert!(graph.has_vector_control_writes());
            assert!(!eligible(&graph, crate::AutomaticDischargeMode::Default));
        }
    }
}
