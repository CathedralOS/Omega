//! Worker-owned, reversible facts. Search only proposes evidence. Admission
//! independently checks each rule and the synthetic conjunction.
use super::{
    IntegerType, IntegerValue, PrimitiveJudgment, PropId, Proposition, PropositionContext,
    ScalarTerm, ScalarType, ValueId, decide_primitive,
};
use proof_admission::{
    IntegerCastChainWitness, OnlineProofRule as Rule, OnlineProofStream, ProofError, ProofNode,
    ProofRule, ProofSystemMarker, verify_online_proof_stream,
};
use semantic_vocabulary::EvidenceIdentity;
use std::sync::Arc;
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
    bool_vals: u32,
    bool_defs: u32,
    casts: u32,
    cases: u32,
    guards: u32,
}
const _: () = {
    assert!(size_of::<BoundUndo>() == 16);
    assert!(size_of::<UfUndo>() == 12);
    assert!(size_of::<TrailWatermark>() == 64);
};

#[derive(Clone, Copy)]
struct BoolValUndo {
    value_slot: u32,
    old_val: u8,
    old_source: u32,
}

#[derive(Clone, Copy)]
struct BoolDef {
    bool_slot: u32,
    previous: u32,
    rhs: BoolRule,
    source: u32,
}

#[derive(Clone, Copy)]
enum BoolRule {
    Comparison(TermId),
    Operand(ValueId, TermId),
    Join(PropId),
}

#[derive(Clone, Copy)]
struct CastDef {
    target: u32,
    root: u32,
    row: u32,
}

#[derive(Clone, Copy)]
struct GuardEdge {
    observation_source: u32,
    definition_source: u32,
    is_negated: bool,
    // A comparison key and its previous binding, when this edge records disequality.
    binding: Option<(TermId, u32)>,
}

#[derive(Clone, Copy)]
struct CaseEntry {
    subject_row: u32,
    case: semantic_vocabulary::StructuralCaseId,
    source: u32,
}

// High bit flags a boolean-guard-derived relational edge indexing `guard_edges`.
const GUARD_SOURCE_BIT: u32 = 1 << 31;
const ARITHMETIC_EDGE: u32 = 1 << 29;
// Bit 30 marks a `CastDef` index in `cast_defs` stored in `BoundStep::source`.
const CAST_STEP_FLAG: u32 = 1 << 30;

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
    // Reversible boolean value/definition trail: 0 = unknown, 1 = false, 2 = true.
    bool_val: Vec<u8>,
    bool_source: Vec<u32>,
    bool_undo: Vec<BoolValUndo>,
    bool_heads: Box<[u32]>,
    bool_defs: Vec<BoolDef>,
    guard_edges: Vec<GuardEdge>,
    unequal: Box<[u32]>,
    cast_defs: Vec<CastDef>,
    cases: Vec<CaseEntry>,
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
        self.bool_val.clear();
        self.bool_val.resize(values, 0);
        self.bool_source.clear();
        self.bool_source.resize(values, NONE);
        self.bool_undo.clear();
        if self.bool_heads.len() < values {
            self.bool_heads = vec![NONE; values].into_boxed_slice();
        }
        self.bool_defs.clear();
        self.guard_edges.clear();
        self.cast_defs.clear();
        self.cases.clear();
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
            bool_vals: length(self.bool_undo.len()),
            bool_defs: length(self.bool_defs.len()),
            casts: length(self.cast_defs.len()),
            cases: length(self.cases.len()),
            guards: length(self.guard_edges.len()),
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
        while self.bool_undo.len() > mark.bool_vals as usize {
            let undo = self.bool_undo.pop().expect("logged bool");
            self.bool_val[undo.value_slot as usize] = undo.old_val;
            self.bool_source[undo.value_slot as usize] = undo.old_source;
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
        for def in self.bool_defs.drain(mark.bool_defs as usize..).rev() {
            self.bool_heads[def.bool_slot as usize] = def.previous;
        }
        self.cast_defs.truncate(mark.casts as usize);
        self.cases.truncate(mark.cases as usize);
        for edge in self.guard_edges.drain(mark.guards as usize..).rev() {
            if let Some((term, old)) = edge.binding {
                self.unequal[term.offset()] = old;
            }
        }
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
    fn set_bool_value(&mut self, value_id: ValueId, truth: bool, source: u32) {
        let Some(slot) = usize::try_from(value_id.get().wrapping_sub(1)).ok() else {
            return;
        };
        let Some(current) = self.bool_val.get_mut(slot) else {
            return;
        };
        let encoded = if truth { 2 } else { 1 };
        if *current != 0 {
            return;
        }
        let old_val = *current;
        let old_source = self.bool_source[slot];
        self.bool_undo.push(BoolValUndo {
            value_slot: length(slot),
            old_val,
            old_source,
        });
        *current = encoded;
        self.bool_source[slot] = source;
    }
    fn get_bool_value(&self, value_id: ValueId) -> Option<(bool, u32)> {
        let slot = usize::try_from(value_id.get().wrapping_sub(1)).ok()?;
        let val = *self.bool_val.get(slot)?;
        if val == 0 {
            return None;
        }
        Some((val == 2, self.bool_source[slot]))
    }
    fn record_guard_comparison(
        &mut self,
        arena: &MachinePropositions,
        comparison_term: TermId,
        positive: bool,
        observation_source: u32,
        definition_source: u32,
    ) {
        let Some(view) = arena.scalar_view(comparison_term) else {
            return;
        };
        let leaf = |term: TermId| arena.scalar_view(term)?.leaf();
        match view {
            ScalarTermView::IntegerLessThan(_, left, right) => {
                let (Some(first), Some(second)) = (leaf(left), leaf(right)) else {
                    return;
                };
                let guard_index = length(self.guard_edges.len());
                self.guard_edges.push(GuardEdge {
                    observation_source,
                    definition_source,
                    is_negated: !positive,
                    binding: None,
                });
                let tagged = GUARD_SOURCE_BIT | guard_index;
                if positive {
                    self.relation(&first, &second, tagged, true);
                } else {
                    self.relation(&second, &first, tagged, false);
                }
            }
            ScalarTermView::IntegerLessOrEqual(_, left, right) => {
                let (Some(first), Some(second)) = (leaf(left), leaf(right)) else {
                    return;
                };
                let guard_index = length(self.guard_edges.len());
                self.guard_edges.push(GuardEdge {
                    observation_source,
                    definition_source,
                    is_negated: !positive,
                    binding: None,
                });
                let tagged = GUARD_SOURCE_BIT | guard_index;
                if positive {
                    self.relation(&first, &second, tagged, false);
                } else {
                    self.relation(&second, &first, tagged, true);
                }
            }
            ScalarTermView::IntegerEqual(_, left, right) => {
                let (Some(first), Some(second)) = (leaf(left), leaf(right)) else {
                    return;
                };
                let guard_index = length(self.guard_edges.len());
                self.guard_edges.push(GuardEdge {
                    observation_source,
                    definition_source,
                    is_negated: !positive,
                    binding: if positive {
                        None
                    } else {
                        let index = comparison_term.offset();
                        if self.unequal.len() <= index {
                            let mut heads =
                                vec![NONE; (index + 1).next_power_of_two()].into_boxed_slice();
                            heads[..self.unequal.len()].copy_from_slice(&self.unequal);
                            self.unequal = heads;
                        }
                        Some((
                            comparison_term,
                            std::mem::replace(&mut self.unequal[index], guard_index),
                        ))
                    },
                });
                let tagged = GUARD_SOURCE_BIT | guard_index;
                if !positive {
                    return;
                }
                self.relation(&first, &second, tagged, false);
                self.relation(&second, &first, tagged, false);
            }
            ScalarTermView::BooleanEqual(left, right) => {
                for (target, known) in [(left, right), (right, left)] {
                    let Some(ScalarTermView::Value(
                        target,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )) = arena.scalar_view(target)
                    else {
                        continue;
                    };
                    let known = match arena.scalar_view(known) {
                        Some(ScalarTermView::Value(
                            id,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        )) => self.get_bool_value(id).map(|pair| pair.0),
                        Some(ScalarTermView::Boolean(value)) => Some(value),
                        _ => None,
                    };
                    if let Some(value) = known
                        && self.get_bool_value(target).is_none()
                    {
                        let tagged = GUARD_SOURCE_BIT | length(self.guard_edges.len());
                        self.guard_edges.push(GuardEdge {
                            observation_source,
                            definition_source,
                            is_negated: !positive,
                            binding: None,
                        });
                        self.set_bool_value(target, value == positive, tagged);
                    }
                }
            }
            ScalarTermView::BooleanNot(inner) => {
                if let Some(ScalarTermView::Value(
                    inner_id,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )) = arena.scalar_view(inner)
                {
                    let guard_index = length(self.guard_edges.len());
                    self.guard_edges.push(GuardEdge {
                        observation_source,
                        definition_source,
                        is_negated: true,
                        binding: None,
                    });
                    let tagged = GUARD_SOURCE_BIT | guard_index;
                    self.set_bool_value(inner_id, !positive, tagged);
                }
            }
            ScalarTermView::Value(..)
            | ScalarTermView::Integer(..)
            | ScalarTermView::Boolean(_)
            | ScalarTermView::ExactAdd(..)
            | ScalarTermView::ExactSub(..)
            | ScalarTermView::Other => {}
        }
    }
    fn propagate_join(
        &mut self,
        arena: &MachinePropositions,
        join: PropId,
        source: u32,
        truth: bool,
        observation: u32,
    ) {
        let Some(FactView::Disjunction([first, second])) = arena.view(join) else {
            return;
        };
        for (rejected, survivor) in [(first, second), (second, first)] {
            if let Some(FactView::Conjunction([assignment, _])) = arena.view(*rejected)
                && let Some(FactView::Equal(subject, constant)) = arena.view(*assignment)
                && let Some(ScalarTermView::Boolean(opposite)) = arena.scalar_view(constant)
                && opposite != truth
                && let Some(FactView::Conjunction([alias, guard])) = arena.view(*survivor)
                && let Some(FactView::Equal(result, other)) = arena.view(*alias)
                && result == subject
                && let Some(ScalarTermView::Value(
                    other,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )) = arena.scalar_view(other)
                && let Some(FactView::Equal(condition, expected)) = arena.view(*guard)
                && let Some(ScalarTermView::Value(
                    condition,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )) = arena.scalar_view(condition)
                && let Some(ScalarTermView::Boolean(expected)) = arena.scalar_view(expected)
            {
                let tagged = GUARD_SOURCE_BIT | length(self.guard_edges.len());
                self.guard_edges.push(GuardEdge {
                    observation_source: observation,
                    definition_source: source,
                    is_negated: !truth,
                    binding: None,
                });
                for (id, value) in [(condition, expected), (other, truth)] {
                    self.set_bool_value(id, value, tagged);
                }
                return;
            }
        }
    }
    fn watch_bool(&mut self, id: ValueId, rhs: BoolRule, source: u32) {
        let slot = id.get() as usize - 1;
        if let Some(head) = self.bool_heads.get_mut(slot) {
            let previous = std::mem::replace(head, length(self.bool_defs.len()));
            self.bool_defs.push(BoolDef {
                bool_slot: length(slot),
                previous,
                rhs,
                source,
            });
        }
    }
    fn propagate_bool_value(&mut self, arena: &MachinePropositions, slot: usize) {
        let truth = self.bool_val[slot] == 2;
        let observation_source = self.bool_source[slot];
        let mut index = self.bool_heads[slot];
        while index != NONE {
            let def = self.bool_defs[index as usize];
            index = def.previous;
            match def.rhs {
                BoolRule::Comparison(term) => {
                    self.record_guard_comparison(arena, term, truth, observation_source, def.source)
                }
                BoolRule::Operand(outer, term) => {
                    if let Some((positive, obs)) = self.get_bool_value(outer) {
                        self.record_guard_comparison(arena, term, positive, obs, def.source);
                    }
                }
                BoolRule::Join(join) => {
                    self.propagate_join(arena, join, def.source, truth, observation_source)
                }
            }
        }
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
        let mut pending = self.bool_undo.len();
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
        // First observations are immutable until rollback. Use their undo
        // records as the work queue, so equivalence cycles terminate.
        while pending < self.bool_undo.len() {
            let slot = self.bool_undo[pending].value_slot as usize;
            self.propagate_bool_value(arena, slot);
            pending += 1;
        }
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

        if let FactView::Disjunction([first, second]) = view {
            for arm in [first, second] {
                if let Some(FactView::Conjunction([assignment, _])) = arena.view(*arm)
                    && let Some(FactView::Equal(subject, constant)) = arena.view(*assignment)
                    && let Some(ScalarTermView::Value(
                        result,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )) = arena.scalar_view(subject)
                    && matches!(
                        arena.scalar_view(constant),
                        Some(ScalarTermView::Boolean(_))
                    )
                {
                    self.watch_bool(result, BoolRule::Join(id), source);
                    if let Some((truth, observation)) = self.get_bool_value(result) {
                        self.propagate_join(arena, id, source, truth, observation);
                    }
                    break;
                }
            }
            return;
        }
        if let FactView::Case { subject_row, case } = view {
            self.cases.push(CaseEntry {
                subject_row,
                case,
                source,
            });
            return;
        }
        if let FactView::Implication(premise_id, conclusion_id) = view {
            // Negated boolean guard `(b == true) => Falsehood` establishes `b == false`,
            // and `(b == false) => Falsehood` establishes `b == true`.
            if matches!(arena.view(conclusion_id), Some(FactView::Falsehood))
                && let Some(FactView::Equal(eq_left, eq_right)) = arena.view(premise_id)
            {
                let bool_obs = if let (
                    Some(ScalarTermView::Value(
                        id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )),
                    Some(ScalarTermView::Boolean(val)),
                ) = (arena.scalar_view(eq_left), arena.scalar_view(eq_right))
                {
                    Some((id, !val))
                } else if let (
                    Some(ScalarTermView::Boolean(val)),
                    Some(ScalarTermView::Value(
                        id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )),
                ) = (arena.scalar_view(eq_left), arena.scalar_view(eq_right))
                {
                    Some((id, !val))
                } else {
                    None
                };
                if let Some((bool_id, truth)) = bool_obs {
                    self.set_bool_value(bool_id, truth, source);
                } else if arena
                    .scalar_view(eq_left)
                    .and_then(|term| term.leaf())
                    .is_some_and(|term| term.scalar_type().as_integer().is_some())
                {
                    self.nonval_eqs.push(source);
                }
            }
            return;
        }
        if matches!(
            view,
            FactView::MathEqual(..) | FactView::MathLessThan(..) | FactView::MathLessOrEqual(..)
        ) {
            if let Some(prop) = arena.get(id)
                && let Some(fixed) = proof_admission::lower_integer_math_relation(&prop)
            {
                match &fixed {
                    Proposition::Equal(first, second) => {
                        self.record(first, second, source, true, false);
                    }
                    Proposition::LessThan(first, second) => {
                        self.record(first, second, source, false, true);
                    }
                    Proposition::LessOrEqual(first, second) => {
                        self.record(first, second, source, false, false);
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
            if equal {
                let bool_assign = if let (
                    ScalarTerm::Value {
                        id: bool_id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                    ScalarTerm::Boolean(truth),
                ) = (&first, &second)
                {
                    Some((*bool_id, *truth))
                } else if let (
                    ScalarTerm::Boolean(truth),
                    ScalarTerm::Value {
                        id: bool_id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                ) = (&first, &second)
                {
                    Some((*bool_id, *truth))
                } else {
                    None
                };
                if let Some((bool_id, truth)) = bool_assign {
                    self.set_bool_value(bool_id, truth, source);
                    self.nonval_eqs.push(source);
                    return;
                }
            }
            self.record(&first, &second, source, equal, strict);
            return;
        }
        if !equal {
            return;
        }
        self.nonval_eqs.push(source);
        // Track boolean definitions `b == (x < y)` / `b == (x <= y)` / `b == (x == y)` / `b == !c`.
        if let Some(ScalarTermView::Value(
            result_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )) = arena.scalar_view(left)
            && matches!(
                arena.scalar_view(right),
                Some(
                    ScalarTermView::IntegerLessThan(..)
                        | ScalarTermView::IntegerLessOrEqual(..)
                        | ScalarTermView::IntegerEqual(..)
                        | ScalarTermView::BooleanEqual(..)
                        | ScalarTermView::BooleanNot(_)
                )
            )
        {
            if let Ok(slot) = usize::try_from(result_id.get().wrapping_sub(1))
                && slot < self.bool_val.len()
            {
                self.watch_bool(result_id, BoolRule::Comparison(right), source);
                if let Some(ScalarTermView::BooleanEqual(first, second)) = arena.scalar_view(right)
                {
                    for operand in [first, second] {
                        if let Some(ScalarTermView::Value(
                            id,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        )) = arena.scalar_view(operand)
                        {
                            self.watch_bool(id, BoolRule::Operand(result_id, right), source);
                        }
                    }
                }
                if let Some((truth, obs_source)) = self.get_bool_value(result_id) {
                    self.record_guard_comparison(arena, right, truth, obs_source, source);
                }
            }
            return;
        }
        if !axiom {
            return;
        }
        let Some(ScalarTermView::Value(result_id, result_type)) = arena.scalar_view(left) else {
            return;
        };
        let Some(operation) = arena.scalar_view(right) else {
            return;
        };
        // Handle `IntegerWiden` / `IntegerExactCast` definitions when `ScalarTermView::Other`.
        if matches!(operation, ScalarTermView::Other) {
            if let ScalarType::Integer(target_type) = result_type
                && let Some(Proposition::Equal(_, ref rhs_term)) = arena.get(id)
            {
                if let ScalarTerm::SaturatingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } = rhs_term
                    && *scalar_type == target_type
                    && target_type.is_computational()
                    && target_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    && matches!(left.as_ref(), ScalarTerm::Value { .. })
                    && right.scalar_type() == result_type
                    && scalar_bits(right).is_some()
                {
                    let result = ScalarTerm::value(result_id, result_type);
                    if matches!(rhs_term, ScalarTerm::SaturatingIntegerAdd { .. }) {
                        self.relation(left, &result, ARITHMETIC_EDGE | source, false);
                    } else {
                        self.relation(&result, left, ARITHMETIC_EDGE | source, false);
                    }
                    return;
                }
                let operand = if let ScalarTerm::IntegerWiden {
                    source_type,
                    target_type: cast_target,
                    operand,
                } = rhs_term
                    && *cast_target == target_type
                    && *source_type != target_type
                    && source_type.can_widen_to(target_type)
                {
                    Some((*source_type, operand.as_ref()))
                } else if let ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type: cast_target,
                    operand,
                } = rhs_term
                    && *cast_target == target_type
                    && *source_type != target_type
                    && source_type.can_exact_cast_to(target_type)
                    && !source_type.can_widen_to(target_type)
                {
                    Some((*source_type, operand.as_ref()))
                } else {
                    None
                };
                if let Some((source_type, operand)) = operand
                    && let ScalarTerm::Value {
                        id: root_id,
                        scalar_type: ScalarType::Integer(op_ty),
                    } = operand
                    && *op_ty == source_type
                    && let Some(root_slot) = self.register(operand)
                    && let Some(target_slot) =
                        self.register(&ScalarTerm::value(result_id, result_type))
                {
                    let _ = root_id;
                    self.cast_defs.push(CastDef {
                        target: target_slot,
                        root: root_slot,
                        row: origin.row,
                    });
                }
            }
            return;
        }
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
        if second == NONE
            && integer.is_computational()
            && number(literal, self.slot_kind[result as usize] != 0) >= 0
        {
            let (from, to) = if add {
                (first, result)
            } else {
                (result, first)
            };
            let edges = if self.slot_kind[result as usize] == 0 {
                &mut self.rel_u64
            } else {
                &mut self.rel_i64
            };
            edges.left.push(from);
            edges.right.push(to);
            edges.source.push(ARITHMETIC_EDGE | source);
            edges.strict.push(literal != 0);
        }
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
                    // Arithmetic bounds use their own definition witnesses below.
                    if source & ARITHMETIC_EDGE != 0 {
                        continue;
                    }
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
            for index in 0..self.cast_defs.len() {
                let cast = self.cast_defs[index];
                let root_signed = self.slot_kind[cast.root as usize] != 0;
                for upper in [false, true] {
                    let (root_bits, root_step) = self.endpoint(cast.root, upper);
                    let value = number(root_bits, root_signed);
                    self.tighten(
                        cast.target,
                        upper,
                        value,
                        CAST_STEP_FLAG | length(index),
                        root_step,
                        NONE,
                    );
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
    fn local(&mut self, proposition: &Proposition) -> Option<()> {
        self.emit(proposition.clone(), Rule::Assumption { index: usize::MAX })
    }
    fn explosion(&mut self, goal: &Proposition) -> Option<()> {
        self.emit(goal.clone(), Rule::ConjunctionElimination { conjunct: 1 })?;
        self.emit(
            Proposition::Conjunction(vec![Proposition::Falsehood, goal.clone()]),
            Rule::PredicateDenotation,
        )
    }
    fn join_value(
        &mut self,
        arms: &[Proposition],
        edge: GuardEdge,
        target: &Proposition,
    ) -> Option<()> {
        let [first, second] = arms else { return None };
        let truth = !edge.is_negated;
        self.emit(
            target.clone(),
            Rule::DisjunctionElimination { branch_count: 2 },
        )?;
        self.cite(edge.definition_source)?;
        for arm in [first, second] {
            let Proposition::Conjunction(parts) = arm else {
                return None;
            };
            let [assignment, condition] = parts.as_slice() else {
                return None;
            };
            let Proposition::Equal(subject @ ScalarTerm::Value { id, .. }, rhs) = assignment else {
                return None;
            };
            if rhs == &ScalarTerm::Boolean(!truth) {
                self.explosion(target)?;
                self.emit(
                    Proposition::Falsehood,
                    Rule::ValueEqualityTransport { equality_count: 1 },
                )?;
                self.emit_bool_value(*id, truth, edge.observation_source)?;
            } else if condition == target {
                self.emit(target.clone(), Rule::ConjunctionElimination { conjunct: 1 })?;
                self.local(arm)?;
                continue;
            } else {
                if target != &Proposition::Equal(rhs.clone(), ScalarTerm::Boolean(truth)) {
                    return None;
                }
                self.emit(
                    target.clone(),
                    Rule::EqualityTransitivity { right_first: true },
                )?;
                self.emit_bool_value(*id, truth, edge.observation_source)?;
                self.emit(
                    Proposition::Equal(rhs.clone(), subject.clone()),
                    Rule::EqualitySymmetry,
                )?;
            }
            self.emit(
                assignment.clone(),
                Rule::ConjunctionElimination { conjunct: 0 },
            )?;
            self.local(arm)?;
        }
        Some(())
    }
    fn emit_bool_value(&mut self, value_id: ValueId, truth: bool, source: u32) -> Option<()> {
        let target = Proposition::Equal(
            ScalarTerm::value(
                value_id,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(truth),
        );
        if source & GUARD_SOURCE_BIT != 0 {
            let guard = self.state.guard_edges[(source & !GUARD_SOURCE_BIT) as usize];
            let def_prop = self.state.premise(guard.definition_source, self.resolve)?;
            if let Proposition::Disjunction(arms) = def_prop {
                return self.join_value(arms, guard, &target);
            }
            if let Proposition::Equal(
                ScalarTerm::Value { id: outer, .. },
                ScalarTerm::BooleanEqual { left, right },
            ) = def_prop
            {
                let subject = ScalarTerm::value(
                    value_id,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                );
                let known = if **left == subject {
                    right
                } else if **right == subject {
                    left
                } else {
                    return None;
                };
                let variable = matches!(known.as_ref(), ScalarTerm::Value { .. });
                self.emit(
                    target,
                    Rule::ValueEqualityTransport {
                        equality_count: 1 + usize::from(variable),
                    },
                )?;
                self.cite(guard.definition_source)?;
                if let ScalarTerm::Value { id, .. } = known.as_ref() {
                    let (value, source) = self.state.get_bool_value(*id)?;
                    self.emit_bool_value(*id, value, source)?;
                }
                return self.emit_bool_value(*outer, !guard.is_negated, guard.observation_source);
            }
            let Proposition::Equal(
                ScalarTerm::Value {
                    id: outer_id,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
                ScalarTerm::BooleanNot { operand },
            ) = def_prop
            else {
                return None;
            };
            if operand.as_ref()
                != &ScalarTerm::value(
                    value_id,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )
            {
                return None;
            }
            self.emit(target, Rule::ValueEqualityTransport { equality_count: 1 })?;
            self.cite(guard.definition_source)?;
            return self.emit_bool_value(*outer_id, !truth, guard.observation_source);
        }
        let premise = self.state.premise(source, self.resolve)?;
        match premise {
            Proposition::Equal(first, second) => {
                if first
                    == &ScalarTerm::value(
                        value_id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )
                    && second == &ScalarTerm::Boolean(truth)
                {
                    return self.cite(source);
                }
                if second
                    == &ScalarTerm::value(
                        value_id,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )
                    && first == &ScalarTerm::Boolean(truth)
                {
                    self.emit(target, Rule::EqualitySymmetry)?;
                    return self.cite(source);
                }
                None
            }
            Proposition::Implication {
                premise: negated,
                conclusion,
            } if matches!(conclusion.as_ref(), Proposition::Falsehood) => {
                // Convert `(b == !truth) => Falsehood` into `b == truth` via
                // `StructuralCaseExhaustion` + `DisjunctionElimination`.
                let subj = ScalarTerm::value(
                    value_id,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                );
                let opposite = Proposition::Equal(subj.clone(), ScalarTerm::Boolean(!truth));
                if negated.as_ref() != &opposite
                    && negated.as_ref()
                        != &Proposition::Equal(ScalarTerm::Boolean(!truth), subj.clone())
                {
                    return None;
                }
                let disj = Proposition::Disjunction(vec![
                    Proposition::Equal(subj.clone(), ScalarTerm::Boolean(false)),
                    Proposition::Equal(subj, ScalarTerm::Boolean(true)),
                ]);
                self.emit(
                    target.clone(),
                    Rule::DisjunctionElimination { branch_count: 2 },
                )?;
                self.emit(disj, Rule::StructuralCaseExhaustion)?;
                // Branch 0: local assumption is `b == false`.
                if !truth {
                    self.emit(target.clone(), Rule::Assumption { index: usize::MAX })?;
                } else {
                    self.emit_ex_falso_from_negated(&target, negated, source)?;
                }
                // Branch 1: local assumption is `b == true`.
                if truth {
                    self.emit(target, Rule::Assumption { index: usize::MAX })?;
                } else {
                    self.emit_ex_falso_from_negated(&target, negated, source)?;
                }
                Some(())
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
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
    fn emit_ex_falso_from_negated(
        &mut self,
        goal: &Proposition,
        negated: &Proposition,
        imp_source: u32,
    ) -> Option<()> {
        let conj = Proposition::Conjunction(vec![Proposition::Falsehood, goal.clone()]);
        self.emit(goal.clone(), Rule::ConjunctionElimination { conjunct: 1 })?;
        self.emit(conj, Rule::PredicateDenotation)?;
        self.emit(Proposition::Falsehood, Rule::ImplicationElimination)?;
        // ImplicationElimination child order in online_stream: [premise, implication].
        if matches!(
            negated,
            Proposition::Equal(ScalarTerm::Boolean(_), ScalarTerm::Value { .. })
        ) {
            self.emit(negated.clone(), Rule::EqualitySymmetry)?;
            let Proposition::Equal(b, v) = negated else {
                unreachable!()
            };
            self.emit(
                Proposition::Equal(v.clone(), b.clone()),
                Rule::Assumption { index: usize::MAX },
            )?;
        } else {
            self.emit(negated.clone(), Rule::Assumption { index: usize::MAX })?;
        }
        self.cite(imp_source)
    }
    fn unequal_guard(&self, left: &ScalarTerm, right: &ScalarTerm) -> Option<GuardEdge> {
        if self.state.unequal.is_empty() {
            return None;
        }
        let integer = left.scalar_type().as_integer()?;
        for (first, second) in [(left, right), (right, left)] {
            let comparison =
                ScalarTerm::integer_equal(integer, first.clone(), second.clone()).ok()?;
            if let Some(term) = self.arena.lookup_scalar(&comparison)
                && let Some(&index) = self.state.unequal.get(term.offset())
                && let Some(edge) = self.state.guard_edges.get(index as usize)
            {
                return Some(*edge);
            }
        }
        None
    }
    // The observation makes the comparison false. Transporting an equality
    // through its definition makes it true. The caller supplies that equality.
    fn refute_equality(&mut self, edge: GuardEdge) -> Option<()> {
        let Proposition::Equal(
            flag @ ScalarTerm::Value { id, .. },
            ScalarTerm::IntegerEqual { .. },
        ) = self.state.premise(edge.definition_source, self.resolve)?
        else {
            return None;
        };
        self.emit(
            Proposition::Falsehood,
            Rule::ValueEqualityTransport { equality_count: 1 },
        )?;
        self.emit_bool_value(*id, false, edge.observation_source)?;
        self.emit(
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Rule::ValueEqualityTransport { equality_count: 1 },
        )?;
        self.cite(edge.definition_source)
    }
    // Exhaust the strict comparison. Its negative arm gives the reverse
    // weak bound, hence equality by antisymmetry.
    fn strict_from_unequal(
        &mut self,
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
        depth: u8,
    ) -> Option<()> {
        let integer = left.scalar_type().as_integer()?;
        let guard = self.unequal_guard(left, right);
        if guard.is_none()
            && self
                .arena
                .lookup_existing(&Proposition::Falsehood)
                .is_none()
        {
            return None;
        }
        let equality = Proposition::Equal(left.clone(), right.clone());
        let implication = if guard.is_some() {
            None
        } else {
            let negated = |premise| Proposition::Implication {
                premise: Box::new(premise),
                conclusion: Box::new(Proposition::Falsehood),
            };
            let direct = self.exact(&negated(equality.clone()));
            let flipped = Proposition::Equal(right.clone(), left.clone());
            let source = direct.or_else(|| self.exact(&negated(flipped.clone())))?;
            Some((source, direct.is_none().then_some(flipped)))
        };
        let comparison =
            ScalarTerm::integer_less_than(integer, left.clone(), right.clone()).ok()?;
        let positive = Proposition::Equal(comparison.clone(), ScalarTerm::Boolean(true));
        let negative = Proposition::Equal(comparison, ScalarTerm::Boolean(false));
        self.emit(
            goal.clone(),
            Rule::DisjunctionElimination { branch_count: 2 },
        )?;
        self.emit(
            Proposition::Disjunction(vec![negative.clone(), positive.clone()]),
            Rule::StructuralCaseExhaustion,
        )?;
        self.explosion(goal)?;
        if let Some(edge) = guard {
            self.refute_equality(edge)?;
        } else {
            self.emit(Proposition::Falsehood, Rule::ImplicationElimination)?;
            if let Some((_, Some(flipped))) = &implication {
                self.emit(flipped.clone(), Rule::EqualitySymmetry)?;
            }
        }
        self.emit(equality, Rule::IntegerOrderAntisymmetry)?;
        self.query_conjunction(&order(left.clone(), right.clone(), false), None, depth + 1)?;
        self.emit(
            order(right.clone(), left.clone(), false),
            Rule::PredicateDenotation,
        )?;
        self.local(&negative)?;
        if let Some((source, _)) = implication {
            self.cite(source)?;
        }
        self.emit(goal.clone(), Rule::PredicateDenotation)?;
        self.local(&positive)
    }
    fn emit_guard_relation(&mut self, guard_index: u32, target: &Proposition) -> Option<()> {
        let guard = self.state.guard_edges.get(guard_index as usize)?;
        let def_prop = self.state.premise(guard.definition_source, self.resolve)?;
        let Proposition::Equal(
            ScalarTerm::Value {
                id: bool_id,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            },
            _,
        ) = def_prop
        else {
            return None;
        };
        let truth = !guard.is_negated;
        // ValueEqualityTransport child order in online_stream: [equalities..., premise].
        self.emit(
            target.clone(),
            Rule::ValueEqualityTransport { equality_count: 1 },
        )?;
        self.cite(guard.definition_source)?;
        self.emit_bool_value(*bool_id, truth, guard.observation_source)
    }
    fn emit_math_restate(&mut self, source: u32, target: &Proposition) -> Option<()> {
        let premise = self.state.premise(source, self.resolve)?;
        if premise == target {
            return self.cite(source);
        }
        if proof_admission::lift_fixed_integer_relation(target).as_ref() != Some(premise)
            && proof_admission::lower_integer_math_relation(premise).as_ref() != Some(target)
        {
            return None;
        }
        self.emit(target.clone(), Rule::ImplicationElimination)?;
        self.cite(source)?;
        self.emit(
            Proposition::Implication {
                premise: Box::new(premise.clone()),
                conclusion: Box::new(target.clone()),
            },
            Rule::ImplicationIntroduction,
        )?;
        self.emit(target.clone(), Rule::Assumption { index: usize::MAX })
    }
    fn query_disjunct_hint(
        &mut self,
        goal: &Proposition,
        index: usize,
        arm: &Proposition,
        depth: u8,
    ) -> Option<()> {
        self.emit(goal.clone(), Rule::DisjunctionIntroduction { index })?;
        self.query_conjunction(arm, None, depth + 1)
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
        if matches!(goal, Proposition::Falsehood) {
            for edge in &self.state.guard_edges {
                if edge.binding.is_some()
                    && let Proposition::Equal(_, ScalarTerm::IntegerEqual { left, right, .. }) =
                        self.state.premise(edge.definition_source, self.resolve)?
                    && let Some(equality) = self
                        .exact(&Proposition::Equal((**left).clone(), (**right).clone()))
                        .or_else(|| {
                            self.exact(&Proposition::Equal((**right).clone(), (**left).clone()))
                        })
                {
                    self.refute_equality(*edge)?;
                    return self.cite(equality);
                }
            }
            for &source in &self.state.nonval_eqs {
                if let Proposition::Implication {
                    premise,
                    conclusion,
                } = self.state.premise(source, self.resolve)?
                    && matches!(conclusion.as_ref(), Proposition::Falsehood)
                    && let Some(equality) = self.exact(premise)
                {
                    self.emit(Proposition::Falsehood, Rule::ImplicationElimination)?;
                    self.cite(equality)?;
                    return self.cite(source);
                }
            }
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
        if let Proposition::Disjunction(arms) = goal {
            if let Some(index) = hint {
                return self.query_disjunct_hint(goal, index, arms.get(index)?, depth);
            }
            // Scan arms for any arm directly provable on the trail so cascading
            // short-circuit `&&`/`||` join arrivals discharge without full search.
            for (index, arm) in arms.iter().enumerate() {
                let mark = self.tokens.len();
                let checkpoint = self.derived.len();
                if self.query_disjunct_hint(goal, index, arm, depth).is_some() {
                    return Some(());
                }
                self.tokens.truncate(mark);
                self.derived.truncate(checkpoint);
            }
            return None;
        }
        if let Proposition::StructuralCaseMembership { subject, case } = goal {
            if let Some(subject_row) = self.arena.lookup_case_subject(subject)
                && let Some(entry) = self
                    .state
                    .cases
                    .iter()
                    .find(|entry| entry.subject_row == subject_row && entry.case == *case)
            {
                return self.cite(entry.source);
            }
            return None;
        }
        if let Proposition::Implication {
            premise: imp_premise,
            conclusion: imp_conclusion,
        } = goal
        {
            // Direct negated guard: `(b == true) => Falsehood` when `b == false` is known
            // (and symmetric `(b == false) => Falsehood` when `b == true` is known).
            if matches!(imp_conclusion.as_ref(), Proposition::Falsehood) {
                if let Proposition::Equal(left, right) = imp_premise.as_ref()
                    && let Some(edge) = self.unequal_guard(left, right)
                {
                    self.emit(goal.clone(), Rule::ImplicationIntroduction)?;
                    self.refute_equality(edge)?;
                    return self.local(imp_premise);
                }
                let bool_goal = if let Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                    ScalarTerm::Boolean(val),
                ) = imp_premise.as_ref()
                {
                    Some((*id, *val, false))
                } else if let Proposition::Equal(
                    ScalarTerm::Boolean(val),
                    ScalarTerm::Value {
                        id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                ) = imp_premise.as_ref()
                {
                    Some((*id, *val, true))
                } else {
                    None
                };
                if let Some((bool_id, assumed_val, flipped)) = bool_goal
                    && let Some((known_val, source)) = self.state.get_bool_value(bool_id)
                    && known_val != assumed_val
                {
                    let eq_false_true = Proposition::Equal(
                        ScalarTerm::Boolean(known_val),
                        ScalarTerm::Boolean(assumed_val),
                    );
                    self.emit(goal.clone(), Rule::ImplicationIntroduction)?;
                    self.emit(Proposition::Falsehood, Rule::PredicateDenotation)?;
                    self.emit(
                        eq_false_true,
                        Rule::EqualityTransitivity { right_first: false },
                    )?;
                    self.emit(
                        Proposition::Equal(
                            ScalarTerm::Boolean(known_val),
                            ScalarTerm::value(
                                bool_id,
                                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                            ),
                        ),
                        Rule::EqualitySymmetry,
                    )?;
                    self.emit_bool_value(bool_id, known_val, source)?;
                    if flipped {
                        self.emit(
                            Proposition::Equal(
                                ScalarTerm::value(
                                    bool_id,
                                    ScalarType::BooleanBits(
                                        semantic_vocabulary::BooleanWidth::BYTE,
                                    ),
                                ),
                                ScalarTerm::Boolean(assumed_val),
                            ),
                            Rule::EqualitySymmetry,
                        )?;
                    }
                    return self.emit(
                        imp_premise.as_ref().clone(),
                        Rule::Assumption { index: usize::MAX },
                    );
                }
                // Negated integer order guard `(a < b) => Falsehood` when `b <= a` holds,
                // or `(a <= b) => Falsehood` when `b < a` holds.
                if let Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) =
                    imp_premise.as_ref()
                    && left.scalar_type() == right.scalar_type()
                    && left.scalar_type().as_integer().is_some()
                {
                    let assumed_strict = matches!(imp_premise.as_ref(), Proposition::LessThan(..));
                    let opposite = order(right.clone(), left.clone(), !assumed_strict);
                    let mark = self.tokens.len();
                    let checkpoint = self.derived.len();
                    let combined = Proposition::LessThan(left.clone(), left.clone());
                    let lifted = proof_admission::lift_fixed_integer_relation(&combined);
                    if let Some(lifted_irrefl) = lifted
                        && decide_primitive(
                            self.context,
                            &Proposition::Implication {
                                premise: Box::new(lifted_irrefl.clone()),
                                conclusion: Box::new(Proposition::Falsehood),
                            },
                            PrimitiveJudgment::ClosedIntegerRelation,
                        )
                        .is_ok()
                    {
                        self.emit(goal.clone(), Rule::ImplicationIntroduction)?;
                        self.emit(Proposition::Falsehood, Rule::ImplicationElimination)?;
                        // [premise: lifted_irrefl, implication: lifted_irrefl => Falsehood]
                        // First restate `combined` (`left < left`) to `lifted_irrefl`.
                        self.emit(lifted_irrefl.clone(), Rule::ImplicationElimination)?;
                        self.emit(
                            combined.clone(),
                            Rule::IntegerStrictOrderTransitivity { right_first: false },
                        )?;
                        let left_ok = self
                            .emit(
                                imp_premise.as_ref().clone(),
                                Rule::Assumption { index: usize::MAX },
                            )
                            .is_some();
                        let right_ok =
                            left_ok && self.query_conjunction(&opposite, None, depth + 1).is_some();
                        if right_ok {
                            self.emit(
                                Proposition::Implication {
                                    premise: Box::new(combined),
                                    conclusion: Box::new(lifted_irrefl.clone()),
                                },
                                Rule::ImplicationIntroduction,
                            )?;
                            self.emit(
                                lifted_irrefl.clone(),
                                Rule::Assumption { index: usize::MAX },
                            )?;
                            return self.primitive(
                                &Proposition::Implication {
                                    premise: Box::new(lifted_irrefl),
                                    conclusion: Box::new(Proposition::Falsehood),
                                },
                                PrimitiveJudgment::ClosedIntegerRelation,
                            );
                        }
                    }
                    self.tokens.truncate(mark);
                    self.derived.truncate(checkpoint);
                }
            }
            return None;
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
            // Boolean value equality `b == true/false` from reversible boolean trail.
            if let (
                ScalarTerm::Value {
                    id: bool_id,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
                ScalarTerm::Boolean(truth),
            ) = (left, right)
            {
                if let Some((known, source)) = self.state.get_bool_value(*bool_id)
                    && known == *truth
                {
                    return self.emit_bool_value(*bool_id, *truth, source);
                }
            } else if let (
                ScalarTerm::Boolean(truth),
                ScalarTerm::Value {
                    id: bool_id,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
            ) = (left, right)
                && let Some((known, source)) = self.state.get_bool_value(*bool_id)
                && known == *truth
            {
                self.emit(goal.clone(), Rule::EqualitySymmetry)?;
                return self.emit_bool_value(*bool_id, *truth, source);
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
            if strict && left != right {
                let mark = self.tokens.len();
                let checkpoint = self.derived.len();
                if self.strict_from_unequal(goal, left, right, depth).is_some() {
                    return Some(());
                }
                self.tokens.truncate(mark);
                self.derived.truncate(checkpoint);
            }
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
            self.query_conjunction(&fixed, None, depth + 1)?;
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
    fn arithmetic_order(&mut self, source: u32, from: &ScalarTerm, to: &ScalarTerm) -> Option<()> {
        let Proposition::Equal(result, operation) = self.state.premise(source, self.resolve)?
        else {
            return None;
        };
        let integer = result.scalar_type().as_integer()?;
        let zero = ScalarTerm::integer(integer, integer.zero()).ok()?;
        if let Some((add, _, amount)) = operands(operation) {
            if *amount == zero {
                self.emit(
                    order(from.clone(), to.clone(), false),
                    Rule::ValueEqualityTransport { equality_count: 1 },
                )?;
                self.cite(source)?;
                let expanded = if add {
                    order(from.clone(), operation.clone(), false)
                } else {
                    order(operation.clone(), to.clone(), false)
                };
                return self.primitive(&expanded, PrimitiveJudgment::ClosedIntegerRelation);
            }
            self.emit(
                order(from.clone(), to.clone(), true),
                if add {
                    Rule::IntegerAddOrder
                } else {
                    Rule::IntegerSubtractOrder
                },
            )?;
            self.cite(source)?;
            return self.primitive(
                &order(zero, amount.clone(), true),
                PrimitiveJudgment::ClosedIntegerRelation,
            );
        }
        if let ScalarTerm::SaturatingIntegerSubtract { right, .. } = operation {
            self.emit(
                order(from.clone(), to.clone(), false),
                Rule::IntegerSubtractAntitone,
            )?;
            self.cite(source)?;
            return self.subtract_order_tail(to, zero, right);
        }
        let ScalarTerm::SaturatingIntegerAdd { right, .. } = operation else {
            return None;
        };
        self.saturated_sum(source, from, to, right, zero, operation)
    }
    fn subtract_order_tail(
        &mut self,
        base: &ScalarTerm,
        zero: ScalarTerm,
        amount: &ScalarTerm,
    ) -> Option<()> {
        let reflexive = Proposition::Equal(base.clone(), base.clone());
        self.primitive(&reflexive, PrimitiveJudgment::ReflexiveEquality)?;
        let same = order(base.clone(), base.clone(), false);
        let positive = order(zero, amount.clone(), false);
        self.emit(
            Proposition::Conjunction(vec![same.clone(), positive.clone()]),
            Rule::ConjunctionIntroduction { count: 2 },
        )?;
        self.emit(same, Rule::IntegerOrderWeakening)?;
        self.primitive(&reflexive, PrimitiveJudgment::ReflexiveEquality)?;
        self.primitive(&positive, PrimitiveJudgment::ClosedIntegerRelation)
    }
    // Split at the last input that fits. Above it the sum reaches the
    // carrier maximum. Below it subtracting the increment recovers the input.
    fn saturated_sum(
        &mut self,
        source: u32,
        base: &ScalarTerm,
        result: &ScalarTerm,
        amount: &ScalarTerm,
        zero: ScalarTerm,
        sum: &ScalarTerm,
    ) -> Option<()> {
        use semantic_vocabulary::IntegerMathTerm as Math;
        let integer = base.scalar_type().as_integer()?;
        let maximum = ScalarTerm::integer(integer, integer.maximum_value()?).ok()?;
        let threshold = literal(
            integer,
            scalar_bits(&maximum)?.checked_sub(scalar_bits(amount)?)?,
            false,
        )?;
        let comparison =
            ScalarTerm::integer_less_or_equal(integer, base.clone(), threshold.clone()).ok()?;
        let fits = Proposition::Equal(comparison.clone(), ScalarTerm::Boolean(true));
        let clamps = Proposition::Equal(comparison, ScalarTerm::Boolean(false));
        let goal = order(base.clone(), result.clone(), false);
        self.emit(
            goal.clone(),
            Rule::DisjunctionElimination { branch_count: 2 },
        )?;
        self.emit(
            Proposition::Disjunction(vec![clamps.clone(), fits.clone()]),
            Rule::StructuralCaseExhaustion,
        )?;
        self.emit(goal.clone(), transitivity(false))?;
        self.primitive(
            &order(base.clone(), maximum.clone(), false),
            PrimitiveJudgment::IntegerCarrierBound,
        )?;
        let witness = Arc::new(super::IntegerAffineWitness {
            root: base.clone(),
            target: result.clone(),
            definition_axioms: vec![0],
            literal_axioms: vec![None],
        });
        self.emit(
            order(maximum.clone(), result.clone(), false),
            Rule::IntegerAffineBound { witness },
        )?;
        self.tokens.last_mut()?.row = Some(self.state.origins[source as usize].row);
        self.emit(
            order(threshold.clone(), base.clone(), false),
            Rule::IntegerOrderWeakening,
        )?;
        self.emit(
            order(threshold.clone(), base.clone(), true),
            Rule::PredicateDenotation,
        )?;
        self.local(&clamps)?;

        self.emit(goal, Rule::IntegerSubtractAntitone)?;
        let difference = |term: ScalarTerm| {
            ScalarTerm::saturating_integer_subtract(integer, term, amount.clone()).ok()
        };
        self.emit(
            Proposition::Equal(base.clone(), difference(result.clone())?),
            Rule::ValueEqualityTransport { equality_count: 1 },
        )?;
        self.cite(source)?;
        let identity = Proposition::Equal(base.clone(), difference(sum.clone())?);
        let addend = Math::embed(amount.clone())?;
        let plus = |term: &ScalarTerm| {
            Some(Math::Add(
                Box::new(Math::embed(term.clone())?),
                Box::new(addend.clone()),
            ))
        };
        let bound = Proposition::IntegerMathLessOrEqual(plus(base)?, Math::embed(maximum.clone())?);
        self.emit(identity.clone(), Rule::ImplicationElimination)?;
        self.emit(bound.clone(), transitivity(false))?;
        self.emit(
            Proposition::IntegerMathLessOrEqual(plus(base)?, plus(&threshold)?),
            Rule::IntegerMathOrderTranslation {
                addend: Arc::new(addend.clone()),
            },
        )?;
        let fixed = order(base.clone(), threshold.clone(), false);
        let lifted = proof_admission::lift_fixed_integer_relation(&fixed)?;
        self.emit(lifted.clone(), Rule::ImplicationElimination)?;
        self.emit(fixed.clone(), Rule::PredicateDenotation)?;
        self.local(&fits)?;
        self.emit(
            Proposition::Implication {
                premise: Box::new(fixed),
                conclusion: Box::new(lifted.clone()),
            },
            Rule::ImplicationIntroduction,
        )?;
        self.local(&lifted)?;
        self.primitive(
            &Proposition::IntegerMathLessOrEqual(plus(&threshold)?, Math::embed(maximum)?),
            PrimitiveJudgment::ClosedIntegerRelation,
        )?;
        self.primitive(
            &Proposition::Implication {
                premise: Box::new(bound),
                conclusion: Box::new(identity),
            },
            PrimitiveJudgment::ClosedIntegerRelation,
        )?;
        self.subtract_order_tail(result, zero, amount)
    }
    fn oriented(
        &mut self,
        source: u32,
        left: &ScalarTerm,
        right: &ScalarTerm,
        equal: bool,
    ) -> Option<()> {
        if source & ARITHMETIC_EDGE != 0 {
            return self.arithmetic_order(source & !ARITHMETIC_EDGE, left, right);
        }
        if source & GUARD_SOURCE_BIT != 0 {
            let guard_index = source & !GUARD_SOURCE_BIT;
            let target = if equal {
                Proposition::Equal(left.clone(), right.clone())
            } else {
                // Determine whether this guard yields `<`, `<=`, or `==`.
                let guard = self.state.guard_edges.get(guard_index as usize)?;
                let def_prop = self.state.premise(guard.definition_source, self.resolve)?;
                let Proposition::Equal(_, rhs) = def_prop else {
                    return None;
                };
                if let ScalarTerm::IntegerLessThan { .. } = rhs {
                    if !guard.is_negated {
                        Proposition::LessThan(left.clone(), right.clone())
                    } else {
                        Proposition::LessOrEqual(left.clone(), right.clone())
                    }
                } else if let ScalarTerm::IntegerLessOrEqual { .. } = rhs {
                    if !guard.is_negated {
                        Proposition::LessOrEqual(left.clone(), right.clone())
                    } else {
                        Proposition::LessThan(left.clone(), right.clone())
                    }
                } else if let ScalarTerm::IntegerEqual {
                    left: eq_left,
                    right: eq_right,
                    ..
                } = rhs
                    && !guard.is_negated
                {
                    // `b == (x == y)` with `b == true` denotes `x == y`.
                    self.emit(
                        Proposition::LessOrEqual(left.clone(), right.clone()),
                        Rule::IntegerOrderWeakening,
                    )?;
                    if left == eq_right.as_ref() && right == eq_left.as_ref() {
                        self.emit(
                            Proposition::Equal(left.clone(), right.clone()),
                            Rule::EqualitySymmetry,
                        )?;
                    } else if left != eq_left.as_ref() || right != eq_right.as_ref() {
                        return None;
                    }
                    return self.emit_guard_relation(
                        guard_index,
                        &Proposition::Equal(eq_left.as_ref().clone(), eq_right.as_ref().clone()),
                    );
                } else {
                    return None;
                }
            };
            return self.emit_guard_relation(guard_index, &target);
        }
        let premise = self.state.premise(source, self.resolve)?;
        if matches!(
            premise,
            Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        ) {
            let lowered = proof_admission::lower_integer_math_relation(premise)?;
            if let Proposition::Equal(first, second) = &lowered {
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
                return self.emit_math_restate(source, &lowered);
            }
            return self.emit_math_restate(source, &lowered);
        }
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
        if source & CAST_STEP_FLAG != 0 {
            let cast_index = (source & !CAST_STEP_FLAG) as usize;
            let cast = self.state.cast_defs.get(cast_index)?;
            let witness = Arc::new(IntegerCastChainWitness {
                root: self.subject(cast.root),
                target: subject,
                definition_axioms: vec![0],
            });
            self.emit(goal, Rule::IntegerCastBound { witness })?;
            self.tokens.last_mut()?.row = Some(cast.row);
            return self.bound(cast.root, upper, first, depth + 1);
        }
        if source & GUARD_SOURCE_BIT != 0 {
            let guard_index = source & !GUARD_SOURCE_BIT;
            let guard = self.state.guard_edges.get(guard_index as usize)?;
            let def_prop = self.state.premise(guard.definition_source, self.resolve)?;
            let Proposition::Equal(_, rhs) = def_prop else {
                return None;
            };
            let (left, right, strict) = if let ScalarTerm::IntegerLessThan { left, right, .. } = rhs
            {
                if !guard.is_negated {
                    (left.as_ref(), right.as_ref(), true)
                } else {
                    (right.as_ref(), left.as_ref(), false)
                }
            } else if let ScalarTerm::IntegerLessOrEqual { left, right, .. } = rhs {
                if !guard.is_negated {
                    (left.as_ref(), right.as_ref(), false)
                } else {
                    (right.as_ref(), left.as_ref(), true)
                }
            } else if let ScalarTerm::IntegerEqual { left, right, .. } = rhs
                && !guard.is_negated
            {
                if (left.as_ref() == &subject) == upper {
                    (left.as_ref(), right.as_ref(), false)
                } else {
                    (right.as_ref(), left.as_ref(), false)
                }
            } else {
                return None;
            };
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
                return Some(());
            }
            return self.oriented(source, left, right, false);
        }
        let premise = self.state.premise(source, self.resolve)?;
        let lowered_math;
        let premise = if matches!(
            premise,
            Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        ) {
            lowered_math = proof_admission::lower_integer_math_relation(premise)?;
            &lowered_math
        } else {
            premise
        };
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
    local_depth: usize,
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
            } else if let Rule::IntegerAffineBound { witness } = &mut rule {
                if !axiom || witness.definition_axioms.len() != 1 {
                    return Err(invalid());
                }
                Arc::make_mut(witness).definition_axioms[0] = index;
            } else if let Rule::IntegerCastBound { witness } = &mut rule {
                if !axiom || witness.definition_axioms.len() != 1 {
                    return Err(invalid());
                }
                Arc::make_mut(witness).definition_axioms[0] = index;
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
            let local_slot = self.local_depth.checked_sub(1).ok_or_else(invalid)?;
            rule = Rule::Assumption {
                index: self.assumptions.len() + local_slot,
            };
        } else if matches!(
            rule,
            Rule::Assumption { .. }
                | Rule::SemanticAxiom { .. }
                | Rule::IntegerExactAddDefinitionBound { .. }
                | Rule::IntegerExactSubtractDefinitionBound { .. }
                | Rule::IntegerCastBound { .. }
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
    fn push_local_scope(&mut self, _assumption: Option<Proposition>) {
        self.local_depth += 1;
    }
    fn pop_local_scope(&mut self) {
        self.local_depth = self.local_depth.saturating_sub(1);
    }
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
    pub(crate) proof: Option<ProofNode>,
}

/// Reconstructs a single standalone `ProofNode` tree from a kernel-verified
/// trail item's token slice, remapping its premise indices into the item's own
/// local `(assumptions, axioms)` slices for `ObligationEvidenceSeal::seal`.
fn materialize_item_proof_node(
    tokens: &[TrailToken],
    derived: &[Proposition],
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    checked_rows: &[Option<(bool, &Proposition)>],
) -> Option<ProofNode> {
    struct Frame {
        conclusion: Proposition,
        rule: Rule,
        total_children: usize,
        children: Vec<Arc<ProofNode>>,
        pushed_scope: bool,
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut local_depth = 0usize;
    let mut cursor = 0usize;
    let mut completed: Option<ProofNode> = None;

    while cursor < tokens.len() {
        let token = &tokens[cursor];
        cursor += 1;
        let conclusion = match token.conclusion {
            Statement::Goal => goal.clone(),
            Statement::Derived(index) => derived.get(index as usize)?.clone(),
            Statement::Citation => {
                let row = token.row? as usize;
                let (_, prop) = (*checked_rows.get(row)?)?;
                prop.clone()
            }
        };
        let mut rule = token.rule.clone();
        if let Some(row) = token.row {
            let (is_axiom, prop) = (*checked_rows.get(row as usize)?)?;
            let local_index = if is_axiom {
                axioms.iter().position(|candidate| candidate == prop)?
            } else {
                assumptions.iter().position(|candidate| candidate == prop)?
            };
            if let Rule::IntegerExactAddDefinitionBound { definition_axiom }
            | Rule::IntegerExactSubtractDefinitionBound { definition_axiom } = &mut rule
            {
                if !is_axiom {
                    return None;
                }
                *definition_axiom = local_index;
            } else if let Rule::IntegerAffineBound { witness } = &mut rule {
                if !is_axiom || witness.definition_axioms.len() != 1 {
                    return None;
                }
                Arc::make_mut(witness).definition_axioms[0] = local_index;
            } else if let Rule::IntegerCastBound { witness } = &mut rule {
                if !is_axiom || witness.definition_axioms.len() != 1 {
                    return None;
                }
                Arc::make_mut(witness).definition_axioms[0] = local_index;
            } else if matches!(rule, Rule::Assumption { .. }) {
                rule = if is_axiom {
                    Rule::SemanticAxiom { index: local_index }
                } else {
                    Rule::Assumption { index: local_index }
                };
            } else {
                return None;
            }
        } else if matches!(rule, Rule::Assumption { index: usize::MAX }) {
            let local_slot = local_depth.checked_sub(1)?;
            rule = Rule::Assumption {
                index: assumptions.len() + local_slot,
            };
        } else if matches!(
            rule,
            Rule::Assumption { .. }
                | Rule::SemanticAxiom { .. }
                | Rule::IntegerExactAddDefinitionBound { .. }
                | Rule::IntegerExactSubtractDefinitionBound { .. }
                | Rule::IntegerCastBound { .. }
        ) {
            return None;
        }
        let total_children = rule.child_count().ok()?;
        if total_children == 0 {
            let leaf_rule = match rule {
                Rule::Primitive(judgment) => ProofRule::Primitive(judgment),
                Rule::SemanticAxiom { index } => ProofRule::SemanticAxiom { index },
                Rule::Assumption { index } => ProofRule::Assumption { index },
                Rule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
                Rule::ValueEqualityTransport { .. }
                | Rule::PredicateDenotation
                | Rule::ConjunctionIntroduction { .. }
                | Rule::ConjunctionElimination { .. }
                | Rule::DisjunctionIntroduction { .. }
                | Rule::DisjunctionElimination { .. }
                | Rule::ImplicationIntroduction
                | Rule::ImplicationElimination
                | Rule::EqualityTransitivity { .. }
                | Rule::EqualitySymmetry
                | Rule::IntegerOrderWeakening
                | Rule::IntegerOrderDiscreteness
                | Rule::IntegerMathOrderTranslation { .. }
                | Rule::IntegerOrderAntisymmetry
                | Rule::IntegerSubtractOrder
                | Rule::IntegerAddOrder
                | Rule::IntegerSubtractAntitone
                | Rule::IntegerLessOrEqualTransitivity { .. }
                | Rule::IntegerStrictOrderTransitivity { .. }
                | Rule::IntegerOrderSubstitution { .. }
                | Rule::IntegerAffineBound { .. }
                | Rule::IntegerExactAddDefinitionBound { .. }
                | Rule::IntegerExactSubtractDefinitionBound { .. }
                | Rule::IntegerCastBound { .. }
                | Rule::IntegerCorrelatedForbiddenRoots { .. }
                | Rule::IntegerPowerOfTwoOrder
                | Rule::IeeeFloatOrderChain { .. }
                | Rule::FloatMeaningNormalization { .. }
                | Rule::FloatIntegerConversion { .. }
                | Rule::IntegerFloatExact
                | Rule::IntegerMultiplyOrder
                | Rule::IntegerMathRemainderZero { .. } => return None,
            };
            let mut finished = ProofNode {
                conclusion,
                rule: leaf_rule,
            };
            loop {
                let Some(mut parent) = stack.pop() else {
                    if cursor != tokens.len() {
                        return None;
                    }
                    completed = Some(finished);
                    break;
                };
                parent.children.push(Arc::new(finished));
                if parent.children.len() < parent.total_children {
                    // For DisjunctionElimination, child 0 is the disjunction (no scope);
                    // branches 1..=branch_count each open a local scope of depth +1.
                    if matches!(parent.rule, Rule::DisjunctionElimination { .. })
                        && parent.children.len() == 1
                    {
                        local_depth += 1;
                        parent.pushed_scope = true;
                    }
                    stack.push(parent);
                    break;
                }
                if parent.pushed_scope {
                    local_depth = local_depth.saturating_sub(1);
                }
                finished = build_proof_node(parent.conclusion, parent.rule, parent.children)?;
            }
        } else {
            let pushed_scope = matches!(rule, Rule::ImplicationIntroduction);
            if pushed_scope {
                local_depth += 1;
            }
            stack.push(Frame {
                conclusion,
                rule,
                total_children,
                children: Vec::with_capacity(total_children),
                pushed_scope,
            });
        }
    }
    if !stack.is_empty() {
        return None;
    }
    completed
}

fn build_proof_node(
    conclusion: Proposition,
    rule: Rule,
    mut children: Vec<Arc<ProofNode>>,
) -> Option<ProofNode> {
    // Reorder children from OnlineProofStream canonical decode order to ProofRule field order.
    match &rule {
        Rule::ImplicationElimination => {
            if children.len() != 2 {
                return None;
            }
            children.swap(0, 1);
        }
        Rule::EqualityTransitivity { right_first }
        | Rule::IntegerLessOrEqualTransitivity { right_first }
        | Rule::IntegerStrictOrderTransitivity { right_first } => {
            if children.len() != 2 {
                return None;
            }
            if *right_first {
                children.swap(0, 1);
            }
        }
        Rule::IntegerOrderSubstitution { order_mode, .. } => {
            if children.len() != 2 {
                return None;
            }
            if *order_mode == 0 {
                children.swap(0, 1);
            }
        }
        Rule::ValueEqualityTransport { equality_count } => {
            if children.len() != equality_count.checked_add(1)? {
                return None;
            }
            children.rotate_right(1);
        }
        Rule::PredicateDenotation
        | Rule::Primitive(_)
        | Rule::SemanticAxiom { .. }
        | Rule::Assumption { .. }
        | Rule::ConjunctionIntroduction { .. }
        | Rule::ConjunctionElimination { .. }
        | Rule::DisjunctionIntroduction { .. }
        | Rule::DisjunctionElimination { .. }
        | Rule::ImplicationIntroduction
        | Rule::EqualitySymmetry
        | Rule::IntegerOrderWeakening
        | Rule::IntegerOrderDiscreteness
        | Rule::IntegerMathOrderTranslation { .. }
        | Rule::IntegerOrderAntisymmetry
        | Rule::IntegerSubtractOrder
        | Rule::IntegerAddOrder
        | Rule::IntegerSubtractAntitone
        | Rule::IntegerAffineBound { .. }
        | Rule::IntegerExactAddDefinitionBound { .. }
        | Rule::IntegerExactSubtractDefinitionBound { .. }
        | Rule::IntegerCastBound { .. }
        | Rule::IntegerCorrelatedForbiddenRoots { .. }
        | Rule::IntegerPowerOfTwoOrder
        | Rule::IeeeFloatOrderChain { .. }
        | Rule::FloatMeaningNormalization { .. }
        | Rule::FloatIntegerConversion { .. }
        | Rule::IntegerFloatExact
        | Rule::StructuralCaseExhaustion
        | Rule::IntegerMultiplyOrder
        | Rule::IntegerMathRemainderZero { .. } => {}
    }
    let mut iter = children.into_iter();
    let proof_rule = match rule {
        Rule::ValueEqualityTransport { .. } => ProofRule::ValueEqualityTransport {
            premise: iter.next()?,
            equalities: iter.collect(),
        },
        Rule::PredicateDenotation => ProofRule::PredicateDenotation {
            premise: iter.next()?,
        },
        Rule::ConjunctionIntroduction { .. } => ProofRule::ConjunctionIntroduction(iter.collect()),
        Rule::ConjunctionElimination { conjunct } => ProofRule::ConjunctionElimination {
            conjunction: iter.next()?,
            conjunct,
        },
        Rule::DisjunctionIntroduction { index } => ProofRule::DisjunctionIntroduction {
            disjunct: iter.next()?,
            index,
        },
        Rule::DisjunctionElimination { .. } => ProofRule::DisjunctionElimination {
            disjunction: iter.next()?,
            branches: iter.collect(),
        },
        Rule::ImplicationIntroduction => ProofRule::ImplicationIntroduction { body: iter.next()? },
        Rule::ImplicationElimination => ProofRule::ImplicationElimination {
            implication: iter.next()?,
            premise: iter.next()?,
        },
        Rule::EqualityTransitivity { .. } => ProofRule::EqualityTransitivity {
            left_equals_middle: iter.next()?,
            middle_equals_right: iter.next()?,
        },
        Rule::EqualitySymmetry => ProofRule::EqualitySymmetry {
            equality: iter.next()?,
        },
        Rule::IntegerOrderWeakening => ProofRule::IntegerOrderWeakening {
            relation: iter.next()?,
        },
        Rule::IntegerOrderDiscreteness => ProofRule::IntegerOrderDiscreteness {
            relation: iter.next()?,
        },
        Rule::IntegerMathOrderTranslation { addend } => ProofRule::IntegerMathOrderTranslation {
            relation: iter.next()?,
            addend,
        },
        Rule::IntegerOrderAntisymmetry => ProofRule::IntegerOrderAntisymmetry {
            forward: iter.next()?,
            backward: iter.next()?,
        },
        Rule::IntegerSubtractOrder => ProofRule::IntegerSubtractOrder {
            difference: iter.next()?,
            positive: iter.next()?,
        },
        Rule::IntegerAddOrder => ProofRule::IntegerAddOrder {
            sum: iter.next()?,
            positive: iter.next()?,
        },
        Rule::IntegerSubtractAntitone => ProofRule::IntegerSubtractAntitone {
            smaller: iter.next()?,
            larger: iter.next()?,
            order: iter.next()?,
        },
        Rule::IntegerLessOrEqualTransitivity { .. } => ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: iter.next()?,
            middle_less_or_equal_right: iter.next()?,
        },
        Rule::IntegerStrictOrderTransitivity { .. } => ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: iter.next()?,
            middle_to_right: iter.next()?,
        },
        Rule::IntegerOrderSubstitution { endpoint, .. } => ProofRule::IntegerOrderSubstitution {
            relation: iter.next()?,
            equality: iter.next()?,
            endpoint,
        },
        Rule::IntegerAffineBound { witness } => ProofRule::IntegerAffineBound {
            root_bound: iter.next()?,
            witness,
        },
        Rule::IntegerExactAddDefinitionBound { definition_axiom } => {
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: iter.next()?,
                right_bound: iter.next()?,
                definition_axiom,
            }
        }
        Rule::IntegerExactSubtractDefinitionBound { definition_axiom } => {
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: iter.next()?,
                right_bound: iter.next()?,
                definition_axiom,
            }
        }
        Rule::IntegerCastBound { witness } => ProofRule::IntegerCastBound {
            root_bound: iter.next()?,
            witness,
        },
        Rule::IntegerPowerOfTwoOrder => ProofRule::IntegerPowerOfTwoOrder {
            order: iter.next()?,
        },
        Rule::IntegerMultiplyOrder => ProofRule::IntegerMultiplyOrder {
            nonnegative: iter.next()?,
            relation: iter.next()?,
        },
        Rule::Primitive(_)
        | Rule::SemanticAxiom { .. }
        | Rule::Assumption { .. }
        | Rule::IntegerCorrelatedForbiddenRoots { .. }
        | Rule::IeeeFloatOrderChain { .. }
        | Rule::FloatMeaningNormalization { .. }
        | Rule::FloatIntegerConversion { .. }
        | Rule::IntegerFloatExact
        | Rule::StructuralCaseExhaustion
        | Rule::IntegerMathRemainderZero { .. } => return None,
    };
    Some(ProofNode {
        conclusion,
        rule: proof_rule,
    })
}

impl TrailBatch {
    #[cfg(test)]
    pub(crate) fn verify<'a>(
        &mut self,
        context: &PropositionContext,
        row_count: usize,
        goal: impl Fn(usize) -> &'a Proposition,
        premise: impl Fn(usize, u32) -> Option<(bool, &'a Proposition)>,
    ) -> Vec<Result<Verified, usize>> {
        self.verify_with_proof_requests(context, row_count, goal, premise, |_| false)
    }

    pub(crate) fn verify_with_proof_requests<'a>(
        &mut self,
        context: &PropositionContext,
        row_count: usize,
        goal: impl Fn(usize) -> &'a Proposition,
        premise: impl Fn(usize, u32) -> Option<(bool, &'a Proposition)>,
        needs_proof: impl Fn(usize) -> bool,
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
                proof: None,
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
                local_depth: 0,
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
                let mut entry = premises[item.index].take().expect("unique item");
                if accepted {
                    if needs_proof(entry.index) {
                        let materialized = materialize_item_proof_node(
                            &self.tokens[item.start..item.end],
                            &self.derived,
                            goal(entry.index),
                            &entry.assumptions,
                            &entry.axioms,
                            &checked_rows,
                        );
                        if let Some(proof_node) = materialized {
                            entry.proof = Some(proof_node);
                            results.push(Ok(entry));
                        } else {
                            results.push(Err(entry.index));
                        }
                    } else {
                        results.push(Ok(entry));
                    }
                } else {
                    results.push(Err(entry.index));
                }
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

    fn flag(index: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(index).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }
    fn observed(index: u64, truth: bool) -> Proposition {
        Proposition::Equal(flag(index), ScalarTerm::Boolean(truth))
    }
    fn check_branch(rows: &[(bool, Proposition)], goals: &[Proposition], missing: &[Proposition]) {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = PropositionContext::from_value_types((1..=7).map(|index| {
            (
                ValueId::new(index).unwrap(),
                if index <= 3 {
                    ScalarType::Integer(integer())
                } else {
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                },
            )
        }))
        .unwrap();
        trail.begin(7);
        let mark = trail.push_watermark();
        let resolve = |row: u32| &rows[row as usize].1;
        for (index, (axiom, row)) in rows.iter().enumerate() {
            let id = arena.intern_ref(row);
            trail.ingest(&arena, id, length(index), *axiom);
        }
        for goal in missing {
            trail.query(0, goal, &arena, &context, resolve);
            assert!(trail.batch.items.is_empty(), "unexpected {goal:?}");
        }
        for goal in goals {
            trail.query(0, goal, &arena, &context, resolve);
            assert_eq!(trail.batch.items.len(), 1, "missing {goal:?}");
            let checked = trail.batch.verify_with_proof_requests(
                &context,
                rows.len(),
                |_| goal,
                |_, row| Some((rows[row as usize].0, resolve(row))),
                |_| true,
            );
            let hit = checked[0]
                .as_ref()
                .unwrap_or_else(|_| panic!("rejected {goal:?} with {rows:?}"));
            proof_admission::check_proof_evidence(
                &context,
                goal,
                &hit.assumptions,
                &hit.axioms,
                hit.proof.as_ref().unwrap(),
            )
            .expect("standalone proof");
        }
        trail.pop_watermark(mark);
        for goal in goals {
            trail.query(0, goal, &arena, &context, resolve);
            assert!(trail.batch.items.is_empty(), "leaked {goal:?}");
        }
    }
    #[test]
    fn unequal_guard_refines_both_orders_and_excludes_equality() {
        let definition = Proposition::Equal(
            flag(4),
            ScalarTerm::integer_equal(integer(), value(1), constant(10)).unwrap(),
        );
        let equality = Proposition::Equal(value(1), constant(10));
        let negation = Proposition::Implication {
            premise: Box::new(equality.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        };
        for (left, right) in [(value(1), constant(10)), (constant(10), value(1))] {
            check_branch(
                &[
                    (false, negation.clone()),
                    (false, order(left.clone(), right.clone(), false)),
                ],
                &[order(left.clone(), right.clone(), true)],
                &[],
            );
            check_branch(
                &[
                    (true, definition.clone()),
                    (false, observed(4, false)),
                    (false, order(left.clone(), right.clone(), false)),
                ],
                &[negation.clone(), order(left, right, true)],
                &[],
            );
        }
        check_branch(
            &[
                (true, definition),
                (false, observed(4, false)),
                (false, equality),
            ],
            &[Proposition::Falsehood],
            &[],
        );
    }
    #[test]
    fn unequal_variables_refute_the_reverse_order() {
        let equal = Proposition::Equal(value(1), value(2));
        let negated = Proposition::Implication {
            premise: Box::new(equal.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let def = Proposition::Equal(
            flag(4),
            ScalarTerm::integer_equal(integer(), value(1), value(2)).unwrap(),
        );
        check_branch(
            &[
                (true, def),
                (false, observed(4, false)),
                (false, order(value(1), value(2), false)),
            ],
            &[negated.clone(), order(value(1), value(2), true)],
            &[],
        );
        check_branch(
            &[(false, negated), (false, equal)],
            &[Proposition::Falsehood],
            &[],
        );
    }
    #[test]
    fn arithmetic_edges_preserve_clamping_and_wrapping() {
        let strict = order(value(1), value(2), true);
        let weak = order(value(1), value(2), false);
        let row = |term| [(true, Proposition::Equal(value(2), term))];
        check_branch(
            &row(ScalarTerm::exact_integer_add(integer(), value(1), constant(1)).unwrap()),
            &[strict.clone(), weak.clone()],
            &[],
        );
        check_branch(
            &row(ScalarTerm::exact_integer_subtract(integer(), value(1), constant(1)).unwrap()),
            &[order(value(2), value(1), true)],
            &[],
        );
        check_branch(
            &row(ScalarTerm::exact_integer_add(integer(), value(1), constant(0)).unwrap()),
            std::slice::from_ref(&weak),
            std::slice::from_ref(&strict),
        );
        check_branch(
            &row(
                ScalarTerm::saturating_integer_subtract(integer(), value(1), constant(1)).unwrap(),
            ),
            &[order(value(2), value(1), false)],
            &[order(value(2), value(1), true)],
        );
        check_branch(
            &row(ScalarTerm::wrapping_integer_add(integer(), value(1), constant(1)).unwrap()),
            &[],
            std::slice::from_ref(&weak),
        );
        check_branch(
            &row(ScalarTerm::saturating_integer_add(integer(), value(1), constant(1)).unwrap()),
            &[weak],
            &[strict],
        );
    }
    #[test]
    fn join_requires_a_refuted_arm_and_propagates_boolean_equality() {
        for truth in [true, false] {
            let join = Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![observed(4, !truth), observed(5, !truth)]),
                Proposition::Conjunction(vec![
                    Proposition::Equal(flag(4), flag(6)),
                    observed(5, truth),
                ]),
            ]);
            let goals = [observed(5, truth), observed(6, truth)];
            check_branch(&[(false, join.clone())], &[], &goals);
            check_branch(
                &[(false, join.clone()), (false, observed(4, truth))],
                &goals,
                &[],
            );
            check_branch(&[(false, observed(4, truth)), (false, join)], &goals, &[]);
            let definition = Proposition::Equal(
                flag(7),
                ScalarTerm::boolean_equal(flag(4), flag(5)).unwrap(),
            );
            check_branch(
                &[
                    (true, definition),
                    (false, observed(7, true)),
                    (false, observed(4, truth)),
                ],
                &[observed(5, truth)],
                &[],
            );
        }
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
            + std::mem::size_of_val(trail.bool_heads.as_ref())
            + std::mem::size_of_val(trail.unequal.as_ref())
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
                trail.bool_val,
                trail.bool_source,
                trail.bool_undo,
                trail.bool_defs,
                trail.guard_edges,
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

    #[test]
    fn operation_safety_seal_materializes_and_fails_closed_on_tamper() {
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        let context = context();
        let rows = [
            order(value(1), constant(10), true),
            Proposition::Equal(
                value(2),
                ScalarTerm::exact_integer_add(integer(), value(1), constant(1)).unwrap(),
            ),
        ];
        let resolve = |index: u32| &rows[index as usize];
        let safe_goal = order(value(2), constant(10), false);
        let unsafe_goal = order(value(2), constant(9), true);
        trail.begin(3);
        for (index, row) in rows.iter().enumerate() {
            let id = arena.intern_ref(row);
            trail.ingest(&arena, id, length(index), index == 1);
        }
        trail.query(0, &safe_goal, &arena, &context, resolve);
        trail.query(1, &unsafe_goal, &arena, &context, resolve);
        assert_eq!(
            trail.batch.items.len(),
            1,
            "only provable OperationSafety bound enters batch"
        );
        let verdicts = trail.batch.verify_with_proof_requests(
            &context,
            rows.len(),
            |index| if index == 0 { &safe_goal } else { &unsafe_goal },
            |_, row| Some((row == 1, resolve(row))),
            |_| true,
        );
        assert_eq!(verdicts.len(), 1);
        let hit = verdicts[0]
            .as_ref()
            .expect("safe OperationSafety bound must pass online_stream");
        let proof_node = hit
            .proof
            .as_ref()
            .expect("sealed OperationSafety hit must materialize standalone ProofNode");
        proof_admission::accept_proof_evidence(
            &context,
            &safe_goal,
            &hit.assumptions,
            &hit.axioms,
            proof_node,
        )
        .expect("materialized ProofNode must pass full kernel acceptance");
        let envelope = proof_admission::ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: proof_node.clone(),
        };
        let seal = terminal_codec::ObligationEvidenceSeal::seal(
            semantic_vocabulary::MachineId::new(1).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
            &safe_goal,
            &hit.assumptions,
            &hit.axioms,
            &envelope,
        )
        .expect("seal encoding must succeed");
        assert!(seal.intact().expect("seal intact check"));
        assert!(seal.goal_matches(&safe_goal).expect("goal decode"));
        let decoded = seal.decode_hypotheses_and_oracle().expect("decode oracle");
        terminal_codec::ObligationEvidenceSeal::verify_oracle_streams_online(
            &context,
            &safe_goal,
            &decoded.assumptions,
            &decoded.axioms,
            &decoded.axioms,
            decoded.identity,
            decoded.proof_system_marker,
            decoded.bit_bytes,
            decoded.literal_bytes,
        )
        .expect("sealed OperationSafety oracle bitstream must pass online verification");

        // Negative twin: forging a token for the out-of-bounds goal must fail closed.
        trail.begin(3);
        for (index, row) in rows.iter().enumerate() {
            let id = arena.intern_ref(row);
            trail.ingest(&arena, id, length(index), index == 1);
        }
        trail.query(0, &safe_goal, &arena, &context, resolve);
        let forged = trail.batch.verify_with_proof_requests(
            &context,
            rows.len(),
            |_| &unsafe_goal,
            |_, row| Some((row == 1, resolve(row))),
            |_| true,
        );
        assert!(
            forged[0].is_err(),
            "forged token claiming unsafe goal must fail closed"
        );
    }

    #[test]
    fn boolean_guards_negations_cases_math_casts_and_unhinted_disjunctions() {
        use semantic_vocabulary::{
            IntegerMathTerm, PlaceId, StructuralCaseId, StructuralCaseSubject, StructuralPlaceKind,
        };
        let u8_ty = integer();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap(); // bool flag b = (v1 < v2)
        let v4 = ValueId::new(4).unwrap(); // bool flag c = !b
        let v5 = ValueId::new(5).unwrap(); // u64 widened from v1
        let v6 = ValueId::new(6).unwrap(); // bool flag d established via (d == false) => Falsehood
        let v7 = ValueId::new(7).unwrap(); // bool flag e = (v8 < v2) with e == false => v2 <= v8
        let v8 = ValueId::new(8).unwrap(); // u8 value constrained by negated comparison & math premise
        let v9 = ValueId::new(9).unwrap(); // u8 value constrained by ingested IntegerMathLessThan
        let ctx = PropositionContext::from_value_types_and_places(
            [
                (v1, ScalarType::Integer(u8_ty)),
                (v2, ScalarType::Integer(u8_ty)),
                (
                    v3,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                (
                    v4,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                (v5, ScalarType::Integer(u64_ty)),
                (
                    v6,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                (
                    v7,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                (v8, ScalarType::Integer(u8_ty)),
                (v9, ScalarType::Integer(u8_ty)),
            ],
            [(
                PlaceId::new(1).unwrap(),
                StructuralPlaceKind::Parameter { position: 0 },
            )],
        )
        .unwrap();
        let s1 = ScalarTerm::value(v1, ScalarType::Integer(u8_ty));
        let s2 = ScalarTerm::value(v2, ScalarType::Integer(u8_ty));
        let s8 = ScalarTerm::value(v8, ScalarType::Integer(u8_ty));
        let s9 = ScalarTerm::value(v9, ScalarType::Integer(u8_ty));
        let b = ScalarTerm::value(
            v3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let c = ScalarTerm::value(
            v4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let w = ScalarTerm::value(v5, ScalarType::Integer(u64_ty));
        let d = ScalarTerm::value(
            v6,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let e = ScalarTerm::value(
            v7,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let case_subject = StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new());
        let case_a = StructuralCaseId::new(1).unwrap();
        let case_b = StructuralCaseId::new(2).unwrap();

        let rows = [
            // 0: b == (v1 < v2)
            Proposition::Equal(
                b.clone(),
                ScalarTerm::integer_less_than(u8_ty, s1.clone(), s2.clone()).unwrap(),
            ),
            // 1: c == !b
            Proposition::Equal(
                c.clone(),
                ScalarTerm::BooleanNot {
                    operand: Box::new(b.clone()),
                },
            ),
            // 2: c == false  (=> b == true => v1 < v2)
            Proposition::Equal(c.clone(), ScalarTerm::Boolean(false)),
            // 3: v2 <= 20u8
            order(s2.clone(), constant(20), false),
            // 4: w == widen(v1: u8 -> u64) (axiom)
            Proposition::Equal(
                w.clone(),
                ScalarTerm::IntegerWiden {
                    source_type: u8_ty,
                    target_type: u64_ty,
                    operand: Box::new(s1.clone()),
                },
            ),
            // 5: case_subject in case_a
            Proposition::StructuralCaseMembership {
                subject: case_subject.clone(),
                case: case_a,
            },
            // 6: (d == false) => Falsehood  (=> d == true via StructuralCaseExhaustion)
            Proposition::Implication {
                premise: Box::new(Proposition::Equal(d.clone(), ScalarTerm::Boolean(false))),
                conclusion: Box::new(Proposition::Falsehood),
            },
            // 7: e == (v8 < v2)
            Proposition::Equal(
                e.clone(),
                ScalarTerm::integer_less_than(u8_ty, s8.clone(), s2.clone()).unwrap(),
            ),
            // 8: e == false  (=> v2 <= v8)
            Proposition::Equal(e.clone(), ScalarTerm::Boolean(false)),
            // 9: MathLessThan(v9, v1)  (ingested math ranking premise => v9 < v1 => v9 <= 18u8)
            Proposition::IntegerMathLessThan(
                IntegerMathTerm::MathValue {
                    source_type: u8_ty,
                    value: v9,
                },
                IntegerMathTerm::MathValue {
                    source_type: u8_ty,
                    value: v1,
                },
            ),
        ];
        let mut arena = MachinePropositions::default();
        let mut trail = DominatorTrailState::default();
        trail.begin(9);
        let resolve = |index: u32| &rows[index as usize];
        for (index, row) in rows.iter().enumerate() {
            let id = arena.intern_ref(row);
            trail.ingest(&arena, id, length(index), index == 4);
        }

        let math_rank_goal = Proposition::IntegerMathLessThan(
            IntegerMathTerm::MathValue {
                source_type: u8_ty,
                value: v1,
            },
            IntegerMathTerm::MathValue {
                source_type: u8_ty,
                value: v2,
            },
        );
        let cast_goal = Proposition::LessOrEqual(
            w.clone(),
            ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(19)).unwrap(),
        );
        let neg_guard_goal = Proposition::Implication {
            premise: Box::new(Proposition::Equal(b.clone(), ScalarTerm::Boolean(false))),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let neg_order_goal = Proposition::Implication {
            premise: Box::new(Proposition::LessOrEqual(s2.clone(), s1.clone())),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let case_goal = Proposition::StructuralCaseMembership {
            subject: case_subject.clone(),
            case: case_a,
        };
        let unhinted_disj_goal = Proposition::Disjunction(vec![
            Proposition::Falsehood,
            order(s1.clone(), s2.clone(), true),
        ]);
        let positive_goals = [
            order(s1.clone(), s2.clone(), true),
            Proposition::Equal(b.clone(), ScalarTerm::Boolean(true)),
            math_rank_goal,
            cast_goal,
            neg_guard_goal,
            neg_order_goal,
            case_goal,
            unhinted_disj_goal,
            Proposition::Equal(d.clone(), ScalarTerm::Boolean(true)),
            order(s2.clone(), s8.clone(), false),
            order(s9.clone(), constant(18), false),
        ];
        for (index, goal) in positive_goals.iter().enumerate() {
            trail.query(index, goal, &arena, &ctx, resolve);
        }
        assert_eq!(
            trail.batch.items.len(),
            positive_goals.len(),
            "all positive boolean/negation/case/math/cast/disjunction goals must discharge on trail"
        );
        let verdicts = trail.batch.verify_with_proof_requests(
            &ctx,
            rows.len(),
            |index| &positive_goals[index],
            |_, row| Some((row == 4, resolve(row))),
            |_| true,
        );
        assert_eq!(verdicts.len(), positive_goals.len());
        for (index, verdict) in verdicts.iter().enumerate() {
            let hit = verdict.as_ref().unwrap_or_else(|_| {
                panic!(
                    "goal {index} ({:?}) failed online verification",
                    positive_goals[index]
                )
            });
            let proof = hit.proof.as_ref().expect("materialized proof");
            proof_admission::accept_proof_evidence(
                &ctx,
                &positive_goals[index],
                &hit.assumptions,
                &hit.axioms,
                proof,
            )
            .unwrap_or_else(|err| panic!("goal {index} standalone ProofNode rejected: {err:?}"));
        }

        // Negative twins: wrong boolean polarity, wrong case, unproved reverse rank, tighter cast bound.
        let negative_goals = [
            Proposition::Equal(b.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(d, ScalarTerm::Boolean(false)),
            order(s8, s2.clone(), true),
            order(s9, constant(17), false),
            order(s2, s1, true),
            Proposition::StructuralCaseMembership {
                subject: case_subject,
                case: case_b,
            },
            Proposition::LessOrEqual(
                w,
                ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(18)).unwrap(),
            ),
            Proposition::Implication {
                premise: Box::new(Proposition::Equal(b, ScalarTerm::Boolean(true))),
                conclusion: Box::new(Proposition::Falsehood),
            },
        ];
        for (index, goal) in negative_goals.iter().enumerate() {
            trail.query(index, goal, &arena, &ctx, resolve);
        }
        assert!(
            trail.batch.items.is_empty(),
            "all negative twins must fail closed on DominatorTrailState"
        );
    }
}
