// The one prover. We build a proof evidence tree for a goal from the hypotheses
// we are given, in the kernel's own rules, and decide nothing ourselves: every
// node we emit is re-checked by `verify_obligation`, and any proof evidence the
// kernel refuses is `Unproved`.
//
// The core mechanism is interval bounds carried as proof. Each integer value
// gets a best upper and lower literal bound (`Prover::bounds`), each paired
// with a proof node concluding `v <= U` or `L <= v`:
// - the carrier bound of its type (`IntegerCarrierBound`);
// - a hypothesis that bounds it directly, or relates it to another value whose
//   bound is chained (`<=` transitivity, weakening, discreteness, symmetry,
//   conjunction elimination);
// - its own result equation for an exact add or subtract, mapped from its
//   operands' bounds (`IntegerExactAddDefinitionBound` and subtract twin);
// - its own result equation for an exact multiply (`IntegerAffineBound` carried
//   through `ValueEqualityTransport` and restated via `IntegerOrderSubstitution`),
//   or a wrapping/saturating product/add/subtract/divide/remainder via the
//   kernel's corner bounds when every corner fits;
// - its own result equation for a divide, remainder, shift, bitwise and, or
//   bitwise or with one literal operand (`ranges`), or an exact left shift by
//   an open count carried onto the output like a product.
//
// Goals decompose structurally (`search/structural.rs`), transport through value
// equalities (`search/transport.rs`), translate across arithmetic offsets
// (`search/translation.rs`), and fall back to bounded disjunction case splits
// (`CASE_COMBINATION_BUDGET = 64`) and contradiction search (`search/splitting.rs`).
// To avoid stack overflows on deep contracts or 2 MiB test threads, recursive
// frames switch to a fresh 8 MiB scoped thread (`with_search_stack`) at
// `STACK_LIMIT_CALLER` / `STACK_LIMIT_WORKER` / `STACK_LIMIT_CONTINUATION`.
//
// Scope boundary: hypotheses arrive as two lists, exactly as the kernel receives
// them — assumptions (entry `requires`, callee `ensures`) and semantic axioms
// (operation result equations). Nothing here reads a source name or text.
// Unbounded operations (`search/reach.rs`) are reported as `Incomplete` rather
// than falsely claiming the unproved goal is false.
//
// Provenance: unit and regression tests live in `tests.rs` and the inline
// `search_budget_tests` and `candidate_map_dirty_reset_tests` modules below.

use std::cmp::Ordering;
use std::hash::BuildHasher;
use std::sync::Arc;

/// The prover's indexes hash propositions and terms only to choose
/// candidates; exact equality still decides every match. They need no
/// protection against chosen collisions, so they use the workspace's
/// multiply-rotate hasher rather than SipHash.
type CandidateHash = arena::BuildIndexHasher;

enum CandidateSlot<K, V> {
    Empty,
    Occupied(K, V),
}

// Flat open-addressed hash table keyed by `CandidateHash` for prover caches
// and temporary traversal tables. `dirty_slots` lets `clear` reset only
// touched slots in O(len) while keeping the warm backing allocation.
pub(in crate::proofs::prove) struct CandidateMap<K, V> {
    slots: Vec<CandidateSlot<K, V>>, // Power-of-two capacity (`0` or `>= 16`); grown at 70% load.
    dirty_slots: Vec<usize>,         // Indices transitioned from `Empty`, drained on `clear()`.
    len: usize,                      // Live `Occupied` entries.
}

impl<K, V> Default for CandidateMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            dirty_slots: Vec::new(),
            len: 0,
        }
    }
}

impl<K, V> CandidateMap<K, V> {
    #[cfg(test)]
    pub(in crate::proofs::prove) fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(in crate::proofs::prove) fn clear(&mut self) {
        if self.len > 0 {
            for index in self.dirty_slots.drain(..) {
                self.slots[index] = CandidateSlot::Empty;
            }
            self.len = 0;
        }
    }
}

impl<K: Eq + std::hash::Hash, V> CandidateMap<K, V> {
    fn hash_key<Q: ?Sized + std::hash::Hash>(key: &Q) -> usize {
        CandidateHash::default().hash_one(key) as usize
    }

    fn grow(&mut self) {
        let target_len = (self.slots.len() * 2).max(16);
        let old = std::mem::replace(
            &mut self.slots,
            (0..target_len).map(|_| CandidateSlot::Empty).collect(),
        );
        self.dirty_slots.clear();
        self.len = 0;
        let mask = target_len - 1;
        for slot in old {
            if let CandidateSlot::Occupied(key, value) = slot {
                let mut index = Self::hash_key(&key) & mask;
                loop {
                    if matches!(self.slots[index], CandidateSlot::Empty) {
                        self.slots[index] = CandidateSlot::Occupied(key, value);
                        self.dirty_slots.push(index);
                        self.len += 1;
                        break;
                    }
                    index = (index + 1) & mask;
                }
            }
        }
    }

    pub(in crate::proofs::prove) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
        Q: ?Sized + Eq + std::hash::Hash,
    {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(key) & mask;
        loop {
            match &self.slots[index] {
                CandidateSlot::Empty => return None,
                CandidateSlot::Occupied(existing, value) if existing.borrow() == key => {
                    return Some(value);
                }
                CandidateSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }

    pub(in crate::proofs::prove) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
        Q: ?Sized + Eq + std::hash::Hash,
    {
        self.get(key).is_some()
    }

    pub(in crate::proofs::prove) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::hash_key(&key) & mask;
        loop {
            match &mut self.slots[index] {
                CandidateSlot::Empty => {
                    self.dirty_slots.push(index);
                    self.slots[index] = CandidateSlot::Occupied(key, value);
                    self.len += 1;
                    return None;
                }
                CandidateSlot::Occupied(existing, existing_value) if existing == &key => {
                    return Some(std::mem::replace(existing_value, value));
                }
                CandidateSlot::Occupied(_, _) => {}
            }
            index = (index + 1) & mask;
        }
    }
}

use proof_admission::{
    CheckedValueEquations, IntegerAffineWitness, OwnedCheckedValueEquations, PrimitiveJudgment,
    ProofNode, ProofRule, check_integer_affine_witness, check_value_equality_denotation,
    compare_integer_math_terms, decide_primitive, lift_exact_integer_order,
    lower_integer_math_relation, map_integer_affine_bound,
};
use semantic_vocabulary::{
    IntegerCarrier, IntegerMathTerm, IntegerType, IntegerValue, Proposition, PropositionContext,
    ScalarTerm, ScalarType, ValueId,
};

mod arithmetic;
#[path = "counterexample/counterexample.rs"]
mod counterexample;
pub(crate) mod dominator_trail;
mod flat;
mod floats;
pub(crate) use flat::FlatFacts;
use terminal_check_tables::PropId;
mod ordering;
mod search;
#[cfg(test)]
mod tests;

pub(crate) use counterexample::{CallResultWitness, ResultWitness};
pub(crate) use ordering::{CounterexampleSubject, OrderCounterexample};
pub(crate) use search::CheckingScratch;
pub use search::ProofSearchActivity;
pub(crate) use search::fact_tables::PropositionSlice;
#[cfg(test)]
use search::fact_tables::exact_fact_hash_eligible;
use search::fact_tables::{
    ActiveCut, Assumptions, BoundFactCursor, BoundFacts, ExactFacts, ImplicationConclusions,
};

use crate::known::{Fact, ProofValues, ValueRows, is_branch_fact};

/// Why no proof evidence was built. Diagnostic only.
pub(crate) type Unproven = &'static str;

/// How many arm combinations one obligation's case splits may cover
/// (`wiki/spec/proofs/contracts.md`, "Case splits": "for up to 64 arm
/// combinations per obligation"). A goal proved with no split is one
/// combination; splitting one of them over a `k`-way disjunction adds `k - 1`.
/// A split that fails gives its combinations back: only a proof evidence's case
/// tree spends them. Running out supplies no premise or partial proof evidence.
const CASE_COMBINATION_BUDGET: usize = 64;

/// The work one goal's search may do, its branches and the side conditions
/// of its bounds included: a step for each goal started, and a step for each
/// known fact a case branch prepares again. A bound on a value may ask for
/// the sign of another term, which asks for further bounds, so over many
/// path facts an unprovable goal could otherwise search for minutes. The
/// largest proof in the compiler's tests takes under 27,000 steps. Running
/// out leaves the obligation unproved at `proof_search_goal_steps` (code 37),
/// never as a proof.
const PROOF_STEP_BUDGET: usize = diagnostics::CoverageForm::ProofGoalSteps.limit() as usize;
/// Steps one search scope (one machine's checking, say) may spend on goals
/// that run out of budget before each later goal there gets only
/// `EXHAUSTED_SCOPE_STEP_BUDGET`. Without it, a body whose goals are all out
/// of reach costs the full budget once per goal.
const EXHAUSTED_SCOPE_ALLOWANCE: usize = PROOF_STEP_BUDGET;
const EXHAUSTED_SCOPE_STEP_BUDGET: usize = 8_192;
const STEPS_EXHAUSTED: &str = "the proof search exceeded its step budget";
/// Maximum recursive nesting of `arithmetic_interval -> land -> prove_direct_subgoal`.
/// Prevents cyclic or expanding open-term images from looping across `value_equalities`.
pub(in crate::proofs::prove) const MAX_LANDING_DEPTH: u8 = 2;
/// Maximum recursive proof-search frames per stack segment before continuing
/// on a fresh `worker_budget::WORKER_STACK_BYTES` (8 MiB) scoped thread:
/// 24 on an arbitrary caller or 2 MiB test thread, 96 on an 8 MiB budget
/// worker, and 128 on a dedicated 8 MiB continuation stack.
const STACK_LIMIT_CALLER: u16 = 24;
const STACK_LIMIT_WORKER: u16 = 96;
const STACK_LIMIT_CONTINUATION: u16 = 128;

/// Build the candidate fact's tree with explicit invocation-owned work state.
/// Opposite-search proof work belongs to its own construction.
fn fact_proof_for_refutation(
    facts: &[Fact],
    index: usize,
    activity: &mut ProofSearchActivity,
) -> ProofNode {
    #[cfg(test)]
    {
        let mut work = crate::known::FactProofWork::default();
        let proof = facts[index].proof_with_work(facts, &mut work);
        activity.refutation_fact_nodes = activity.refutation_fact_nodes.saturating_add(work.nodes);
        proof
    }
    #[cfg(not(test))]
    {
        let _ = activity;
        facts[index].proof(facts)
    }
}

/// Count the fact nodes built for a selected bound in tests.
fn fact_proof_for_literal_bound(
    facts: &[Fact],
    index: usize,
    activity: &mut ProofSearchActivity,
) -> ProofNode {
    #[cfg(test)]
    {
        let mut work = crate::known::FactProofWork::default();
        let proof = facts[index].proof_with_work(facts, &mut work);
        activity.literal_bound_fact_nodes =
            activity.literal_bound_fact_nodes.saturating_add(work.nodes);
        proof
    }
    #[cfg(not(test))]
    {
        let _ = activity;
        facts[index].proof(facts)
    }
}

/// Classify a goal after proof search has failed. A covered form receives
/// `NoDerivation`. Other forms receive `NoRuleForGoalForm` and the checker
/// reports the obligation as incomplete. Proof search can still establish
/// such a goal, for example by combining known bounds on a sum's operands.
/// `fixed` identifies values whose equations supply a literal, so a closed
/// mathematical comparison can be evaluated after substitution.
fn covered<F: Fn(ValueId) -> bool, W: Fn(ValueId) -> bool>(
    goal: &Proposition,
    fixed: &F,
    width: &W,
) -> bool {
    // The kernel also decides open expressions whose difference is constant.
    // Both comparison outcomes are covered: an unequal result is a refused
    // obligation, rather than an unsupported mathematical goal.
    if let Proposition::IntegerMathEqual(left, right)
    | Proposition::IntegerMathLessThan(left, right)
    | Proposition::IntegerMathLessOrEqual(left, right) = goal
        && matches!(compare_integer_math_terms(left, right), Ok(Some(_)))
    {
        return true;
    }
    match goal {
        Proposition::Truth | Proposition::Falsehood => true,
        Proposition::DeclarationIdentity(clause)
            if clause.is_float_meaning()
                || clause.is_byte_contents()
                || clause.integer_subjects().is_some() =>
        {
            true
        }
        Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::CpuSupports(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => true,
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().all(|part| covered(part, fixed, width))
        }
        // The premise is only assumed; the conclusion is what is proved.
        Proposition::Implication { conclusion, .. } => covered(conclusion, fixed, width),
        Proposition::Equal(left, right) if byte_predicate_goal(left, right) => true,
        Proposition::Equal(left, right)
            if matches!(
                left.scalar_type(),
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
            ) && matches!(
                right.scalar_type(),
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
            ) && matches!(
                (left, right),
                (ScalarTerm::Value { .. }, ScalarTerm::Boolean(_))
                    | (ScalarTerm::Boolean(_), ScalarTerm::Value { .. })
                    | (ScalarTerm::Boolean(_), ScalarTerm::Boolean(_))
            ) =>
        {
            true
        }
        Proposition::LessOrEqual(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::Equal(left, right) => {
            matches!(left.scalar_type(), ScalarType::Integer(_))
                && search::reach::within_rules(left)
                && search::reach::within_rules(right)
        }
        // A comparison of two closed terms is the kernel's to evaluate
        // (`Prover::closed`), whatever its relation.
        Proposition::IntegerMathEqual(left, right) => {
            left == right
                || (closed_mathematical(left, fixed) && closed_mathematical(right, fixed))
                || (covered(
                    &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                    fixed,
                    width,
                ) && covered(
                    &Proposition::IntegerMathLessOrEqual(right.clone(), left.clone()),
                    fixed,
                    width,
                ))
        }
        Proposition::IntegerMathLessThan(left, right) => {
            closed_mathematical(left, fixed) && closed_mathematical(right, fixed)
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            if closed_mathematical(left, fixed) && closed_mathematical(right, fixed) {
                return true;
            }
            // A range at a parameter width (`widths`).
            if arithmetic::widths::mentions_parameter_width(left, width)
                || arithmetic::widths::mentions_parameter_width(right, width)
            {
                return arithmetic::widths::covered(left, right, width);
            }
            // `Prover::arithmetic_interval` bounds one operation over values
            // and literals. A mathematical sum keeps each leaf's own carrier;
            // subtraction and multiplication retain their scalar signatures.
            // Deeper clause expressions are outside this covered subset.
            let leaf = |term: &IntegerMathTerm| match term {
                IntegerMathTerm::MathValue { source_type, .. } => Some(Some(*source_type)),
                IntegerMathTerm::IntegerLiteral(_) => Some(None),
                IntegerMathTerm::Embed(_)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => None,
            };
            let bounded = |term: &IntegerMathTerm| match term {
                IntegerMathTerm::Add(first, second) => {
                    leaf(first).is_some() && leaf(second).is_some()
                }
                IntegerMathTerm::Subtract(first, second)
                | IntegerMathTerm::Multiply(first, second) => match (leaf(first), leaf(second)) {
                    (Some(first), Some(second)) => {
                        first.is_none() || second.is_none() || first == second
                    }
                    _ => false,
                },
                IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..)
                | IntegerMathTerm::MathValue { .. } => true,
                IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::Embed(_) => false,
            };
            match (left, right) {
                (term, IntegerMathTerm::IntegerLiteral(_))
                | (IntegerMathTerm::IntegerLiteral(_), term) => bounded(term),
                (IntegerMathTerm::MathValue { .. }, IntegerMathTerm::MathValue { .. }) => true,
                _ => false,
            }
        }
        Proposition::Atom(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. } => false,
    }
}

fn byte_predicate_goal(left: &ScalarTerm, right: &ScalarTerm) -> bool {
    matches!(
        (left, right),
        (
            ScalarTerm::ByteSequencePredicate { .. },
            ScalarTerm::Boolean(true)
        ) | (
            ScalarTerm::Boolean(true),
            ScalarTerm::ByteSequencePredicate { .. }
        )
    )
}

/// Whether `term` is literals, values that `fixed` says are literals, and
/// arithmetic over them.
fn closed_mathematical<F: Fn(ValueId) -> bool>(term: &IntegerMathTerm, fixed: &F) -> bool {
    match term {
        IntegerMathTerm::IntegerLiteral(_) => true,
        IntegerMathTerm::MathValue { value, .. } => fixed(*value),
        IntegerMathTerm::Embed(scalar) => matches!(
            scalar.as_ref(),
            semantic_vocabulary::scalar_integer_literal!()
        ),
        IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..)
        | IntegerMathTerm::ShiftLeft { .. } => term
            .operands()
            .into_iter()
            .all(|operand| closed_mathematical(operand, fixed)),
    }
}

/// How many literals `Prover::literal_bounds` tries as a bound that holds by
/// cases. Each is one or two goals; what lies beyond is simply not described.
const INTERVAL_CANDIDATES: usize = 12;

/// The literals `proposition` compares `subject` with, at any depth.
fn compared_literals(
    proposition: &Proposition,
    subject: &ScalarTerm,
    found: &mut Vec<IntegerValue>,
) {
    match proposition {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts {
                compared_literals(part, subject, found);
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            compared_literals(premise, subject, found);
            compared_literals(conclusion, subject, found);
        }
        Proposition::LessOrEqual(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::Equal(left, right) => {
            for (value, other) in [(left, right), (right, left)] {
                if value == subject
                    && let Some((_, literal)) = other.integer_value()
                    && !found.contains(&literal)
                {
                    found.push(literal);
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Direction {
    Upper,
    Lower,
}

impl Direction {
    const fn index(self) -> usize {
        match self {
            Self::Upper => 0,
            Self::Lower => 1,
        }
    }

    const fn opposite(self) -> Self {
        match self {
            Self::Upper => Self::Lower,
            Self::Lower => Self::Upper,
        }
    }

    const fn prefers(self, order: Option<Ordering>) -> bool {
        matches!(
            (self, order),
            (Self::Upper, Some(Ordering::Less)) | (Self::Lower, Some(Ordering::Greater))
        )
    }

    /// Whether `next` is a strictly tighter bound than `best` in this
    /// direction; no bound yet is always improved. A tie keeps `best`.
    ///
    /// The bound search recurses through its callers close to a test
    /// thread's stack limit; these two helpers are inlined so they add no
    /// frame to it (`checking_required_floor` overflows otherwise).
    #[inline(always)]
    fn improves(self, integer: IntegerType, next: &Bound, best: Option<&Bound>) -> bool {
        !best.is_some_and(|best| !self.prefers(next.literal.compare(integer, &best.literal)))
    }

    /// The tighter of two bounds in this direction, `best` on a tie.
    #[inline(always)]
    fn tighter(self, integer: IntegerType, best: Bound, next: Bound) -> Bound {
        if self.improves(integer, &next, Some(&best)) {
            next
        } else {
            best
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum Arithmetic {
    Add,
    Subtract,
    Multiply,
}

/// Most endpoints fit the carrier's compact integer representation. Keep the
/// exact mathematical value when a wider carrier's endpoint exceeds it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum BoundLiteral {
    Compact(IntegerValue),
    Wide(bignum::BigInt),
}

impl From<IntegerValue> for BoundLiteral {
    fn from(value: IntegerValue) -> Self {
        Self::Compact(value)
    }
}

impl BoundLiteral {
    fn from_big(integer: IntegerType, value: bignum::BigInt) -> Option<Self> {
        if !integer.admits_big(&value) {
            return None;
        }
        Some(
            integer
                .compact_literal(&value)
                .map(Self::Compact)
                .unwrap_or(Self::Wide(value)),
        )
    }

    fn from_scalar(term: &ScalarTerm) -> Option<Self> {
        if let ScalarTerm::Integer { value, .. } = term {
            return Some(Self::Compact(*value));
        }
        let (integer, value) = term.integer_big()?;
        Self::from_big(integer, value)
    }

    fn compact(&self) -> Option<IntegerValue> {
        match self {
            Self::Compact(value) => Some(*value),
            Self::Wide(_) => None,
        }
    }

    fn big(&self) -> bignum::BigInt {
        match self {
            Self::Compact(value) => IntegerType::big_from_compact(*value),
            Self::Wide(value) => value.clone(),
        }
    }

    fn compare(&self, integer: IntegerType, other: &Self) -> Option<Ordering> {
        match (self, other) {
            (Self::Compact(left), Self::Compact(right)) => integer.compare(*left, *right),
            (Self::Compact(left), Self::Wide(right)) => {
                integer.compare_big_with(&IntegerType::big_from_compact(*left), integer, right)
            }
            (Self::Wide(left), Self::Compact(right)) => {
                integer.compare_big_with(left, integer, &IntegerType::big_from_compact(*right))
            }
            (Self::Wide(left), Self::Wide(right)) => integer.compare_big_with(left, integer, right),
        }
    }

    fn stepped(&self, integer: IntegerType, direction: Direction) -> Option<Self> {
        let increase = direction == Direction::Lower;
        if let Self::Compact(value) = self
            && let Some(next) = step(*value, increase)
        {
            return integer.admits(next).then_some(Self::Compact(next));
        }
        let delta = bignum::BigInt::from_i128(if increase { 1 } else { -1 });
        Self::from_big(integer, self.big().add(&delta))
    }

    fn scalar(&self, integer: IntegerType) -> Option<ScalarTerm> {
        match self {
            Self::Compact(value) => ScalarTerm::integer(integer, *value).ok(),
            Self::Wide(value) => ScalarTerm::integer_literal(integer, value.clone()).ok(),
        }
    }
}

/// A literal bound on one value and the node that proves it.
#[derive(Debug, Clone)]
struct Bound {
    literal: BoundLiteral,
    proof: ProofNode,
}

struct ComparisonSide {
    literal: BoundLiteral,
    /// Present for an expression. A value's proof stays in the bound cache
    /// until the comparison succeeds.
    expression_proof: Option<ProofNode>,
}

/// A failed offset translation keeps the original relation for its fallback.
enum OffsetTranslation {
    Translated(Bound),
    Original(ProofNode),
}

/// Endpoint checks finish before the incoming proof is consumed.
struct MathematicalOrderTranslation {
    addend: IntegerMathTerm,
    translated_conclusion: Proposition,
    left_substituted_conclusion: Proposition,
    goal: Proposition,
    left_equality: ProofNode,
    right_equality: ProofNode,
}

impl MathematicalOrderTranslation {
    fn apply(self, relation: ProofNode) -> ProofNode {
        let translated = node(
            self.translated_conclusion,
            ProofRule::IntegerMathOrderTranslation {
                relation: Arc::new(relation),
                addend: std::sync::Arc::new(self.addend),
            },
        );
        let after_left = node(
            self.left_substituted_conclusion,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(translated),
                equality: Arc::new(self.left_equality),
                endpoint: 0,
            },
        );
        node(
            self.goal,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(after_left),
                equality: Arc::new(self.right_equality),
                endpoint: 1,
            },
        )
    }
}

/// Keep the fact's origin until its endpoint can improve the bound. Expanding
/// a discarded candidate would copy its entire supporting proof for nothing.
#[derive(Clone, Copy)]
enum CompoundOrder {
    Relation { fact: usize, strict: bool },
    Equality { fact: usize },
    ReversedEquality { fact: usize },
}

impl CompoundOrder {
    fn strict(self) -> bool {
        matches!(self, Self::Relation { strict: true, .. })
    }
}

#[derive(Debug, Clone)]
enum Slot {
    Unknown,                        // Not yet queried in this prover/scope.
    InProgress(Option<Arc<Bound>>), // Currently settling; holds best completed bound so far for re-entrant reads.
    Done(Option<Arc<Bound>>), // Settled; `None` means no bound tighter than carrier was found.
}

pub(crate) struct Prover<'a> {
    // Caller-supplied context, policy, and fixed premises for this branch.
    mode: crate::AutomaticDischargeMode,
    activity: &'a mut ProofSearchActivity,
    context: &'a PropositionContext,
    assumptions: Assumptions<'a>,
    normalized_premises: crate::known::NormalizedPremises,
    axioms: PropositionSlice<'a>,
    contiguous_axioms: std::cell::OnceCell<Vec<Proposition>>,
    values: ProofValues<'a>,
    width_binders: std::cell::OnceCell<Arc<[ValueId]>>, // Sorted parameter widths of this immutable proof value environment.
    facts: Vec<Fact<'a>>,
    exact_facts: ExactFacts,
    // Lazy indexes over `facts`, built on first query of each kind.
    /// Actual implication facts, built lazily on first goal-directed elimination.
    implications: std::cell::OnceCell<ImplicationConclusions>,
    /// Earliest axiom index equating a scalar term to an integer literal,
    /// built lazily once per `Prover` so `ranges::landing` runs in O(1).
    literal_landings: std::cell::OnceCell<CandidateMap<&'a ScalarTerm, usize>>,
    float_meaning_index: std::cell::OnceCell<floats::float_meaning::FloatMeaningIndex>,
    float_integer_equalities: std::cell::OnceCell<floats::float_integer::Equalities>,
    /// Checked definitions for transport: Boolean values, literals, exact
    /// initial-content aliases, and semantic integer expressions retaining
    /// their selected arithmetic meaning, each citing its prepared fact.
    equations: Vec<usize>,
    definitions: ValueRows<Option<usize>>,
    fact_users: Option<crate::known::FactUserIndex>,
    /// `equations` extended by arrivals' compound equalities, which only
    /// `by_transport` cites after `equations` alone fails (`Known`).
    arrival_equations: Vec<usize>,
    arrival_definitions: ValueRows<Option<usize>>,
    transport: crate::known::TransportInputs,
    // Memoized bounds and domain solver caches for this branch's fixed premises.
    /// `[upper, lower]` in the exact declared value namespace, allocated on
    /// first bound write so goals proved from exact facts or closed arithmetic
    /// do not allocate dense value tables.
    bounds: Option<Box<BoundTable>>,
    /// Memoized bounds for non-zero `assumptions.scoped_depth`, keyed by
    /// `(value, direction, scoped_depth)` so in-place branch/implication
    /// refutation stays memoized without mixing assumption indices with
    /// `scoped_depth == 0`.
    scoped_bounds: CandidateMap<(ValueId, u8, u32), Slot>,
    /// Each branch indexes its own facts lazily on first bound/order/disjunction query.
    bound_facts: std::cell::OnceCell<Box<BoundFacts>>,
    spare_bound_facts: std::cell::Cell<Option<Box<BoundFacts>>>,
    /// Active recursive depth inside `settle_bound_slot`, used to defer
    /// iterative chain prewarming until bound recursion actually gets deep.
    bound_search_depth: u16,
    bound_hit_in_progress: bool,
    /// Guard preventing `prewarm_deep_bounds` from re-entering itself while
    /// settling bottom-up dependencies.
    prewarming_bounds: bool,
    /// Ensures `recycle_scratch` returns pooled buffers at most once (including on `Drop`).
    scratch_recycled: bool,
    /// All order facts stay fixed within one branch. Repeated failed goals
    /// share the result of looking for a positive cycle among those facts.
    order_contradiction: std::cell::OnceCell<Option<Arc<ProofNode>>>,
    /// For each term asked about, the facts that bound it from above and
    /// from below (`mathematical_relation_image`), by `Direction::index`.
    facts_bounding: [CandidateMap<IntegerMathTerm, Option<Arc<[usize]>>>; 2],
    arithmetic_image_table: [CandidateMap<IntegerMathTerm, ArithmeticImageEntry>; 2],
    /// Each fact as a mathematical relation, allocated lazily the first time a
    /// bound image asks for it.
    fact_relations: std::cell::OnceCell<
        Arc<[std::sync::OnceLock<Option<arithmetic::mathematical_bounds::FactRelation>>]>,
    >,
    /// Integer relation fact indices built lazily only when a math-bound query
    /// cannot narrow candidates through `BoundFacts::value_facts`.
    integer_relation_facts: std::cell::OnceCell<Arc<[usize]>>,
    /// Pre-normalized equality differences (`second - first`) cached once per
    /// prover for `translated_equality_order`.
    math_equality_diffs:
        std::cell::OnceCell<Arc<arithmetic::mathematical_bounds::EqualityDiffIndex>>,
    /// Fact indices of `IntegerMathLessOrEqual`/`IntegerMathLessThan` with an `Add`
    /// endpoint per direction, built lazily once for `mathematical_composed_image`.
    math_composed_orders: std::cell::OnceCell<[Box<[usize]>; 2]>,
    /// Active `(upper, literal, component_min_fact_index)` queries inside BFS
    /// `equal_term_order`, preventing re-entry into the same equality component
    /// while still allowing nested subgoals to search distinct components that
    /// share the same boundary literal (e.g. `4096`, `u32::MAX`, `u64::MAX`).
    active_equal_term_limits: [Option<(bool, semantic_vocabulary::IntegerMathLiteral, u32)>; 16],
    active_equal_term_limit_len: u8,
    /// Pre-parsed difference-constraint graph built lazily on first order
    /// search so repeated queries never re-parse facts or fan out through zero.
    order_graph: std::cell::OnceCell<ordering::premise_order::OrderGraph>,
    /// Full contradiction search result (`Falsehood` proof or none) for this
    /// `Prover`'s fixed facts when `local_only == false` and the search did not
    /// exhaust its step budget.
    contradiction_result: Option<Option<Arc<ProofNode>>>,
    /// Pre-reduced row-echelon basis of this `Prover`'s fixed linear equations,
    /// built lazily once and shared across `linear_equality` and `linear_order`.
    linear_system: arithmetic::linear::LinearCache,
    /// Exposed integer order facts and their distances (`end - start`), built
    /// lazily once per `Prover` so `translated_fact_order` does not re-denote
    /// every order fact on every subgoal.
    translated_order_facts: Option<Arc<[search::translation::TranslatedOrderFact]>>,
    /// Same as `linear_system`, skipping opaque `ScalarTerm::Value` equalities
    /// that `Form::of_scalar` cannot expand; built lazily once on fallback.
    linear_only_system: std::cell::OnceCell<Option<Arc<arithmetic::linear::CachedLinearSystem>>>,
    /// Shared checked linear-only value equalities reused by `linear_only_system`
    /// and `linear_order_premises` so acyclic filtering and kernel validation run once.
    linear_only_equalities:
        std::cell::OnceCell<Option<Arc<arithmetic::linear::LinearOnlyEqualities>>>,
    /// Pre-denoted and parsed linear order premises for `linear_order_from_premise`,
    /// built lazily once per `Prover`.
    linear_order_premises:
        std::cell::OnceCell<Option<Arc<arithmetic::linear::CachedLinearOrderPremises>>>,
    /// Whether a failed goal may split over a disjunctive fact. Guard
    /// contradiction search disables this to avoid re-entering itself.
    case_split: bool,
    /// Arm combinations still available to this obligation's case trees,
    /// beyond the one every goal starts with. Shared with each branch and
    /// returned after its search; a failed split restores what it took.
    remaining_case_combinations: usize,
    /// A split could not start because the obligation's combinations ran
    /// out. The refusal is then a resource diagnostic, not "no proof".
    case_combinations_exhausted: bool,
    /// Bitmask of `transport_through` modes already applied at `transported_depth`
    /// so `prove_direct_subgoal(&target)` does not redundantly re-denote `target`.
    in_transport_at: Option<(usize, u8)>,
    /// True while inside `landed_transport(..., false)` so nested subgoals
    /// (such as bound searches or compound target parts) do not cascade into
    /// recursive `landed_transport` calls.
    in_landed_transport: bool,
    /// True while inside `landed_denotation` so settling literal bounds for one
    /// candidate value does not re-enter `landed_denotation` recursively.
    in_landed_denotation: bool,
    /// True when an earlier conjunct in a `Conjunction` spent case combinations
    /// before a later conjunct exhausted the remaining budget.
    conjunction_spent_combinations: bool,
    /// True when the active `prove_goal` frame verified a concrete scalar
    /// counterexample falsifying its goal (directly or inside a split arm).
    found_scalar_counterexample: bool,
    skip_call_counterexample: bool,
    #[cfg(test)]
    call_model_attempted: std::cell::Cell<bool>,
    /// Set by `branch` when a split arm failed because it verified a concrete
    /// scalar counterexample for the same goal.
    child_counterexample_for_goal: bool,
    /// Whether the current `prove` subgoal (or a branch it spawned) hit
    /// case-combination exhaustion. Unlike the sticky `case_combinations_exhausted`
    /// flag, this is scoped per `prove` frame so an earlier exhausted split does
    /// not disable `failed_goals` memoization for later direct subgoals.
    subgoal_case_exhausted: bool,
    /// A branch already assumes one alternative of each cut on this path.
    /// Splitting that exact predicate again supplies no new information.
    active_cuts: Vec<ActiveCut>,
    /// Number of `active_cuts` inherited when this `Prover` was constructed.
    /// `failed_goals` is only consulted/populated while `active_cuts.len()`
    /// equals this baseline (never during `split_with_scope`'s temporary push).
    initial_active_cuts: usize,
    /// An auxiliary sign query can revisit its parent through contradiction
    /// search. The same goal under these unchanged premises supplies no proof.
    active_goals: Vec<PropId>,
    /// Bitmask of `active_goals` indices (`< 128`) hit directly or via a
    /// cycle-scoped memo entry during the current subgoal.
    active_goal_hit_mask: u128,
    /// True if a cycle hit an `active_goals` index `>= 128` during the current
    /// subgoal (too deep for the bitmask; disables memoization for that chain).
    active_goal_hit_overflow: bool,
    /// Subgoals that failed under this `Prover`'s fixed premises, partitioned by
    /// `(case_split, refuting, interior_sum_search)` bucket and keyed by
    /// `goal` -> `(exact Unproven error, ancestor_hit_mask)`.
    /// Entries with `ancestor_hit_mask == 0` are unconditional; entries with a
    /// nonzero mask are valid while all ancestors in the mask stay on
    /// `active_goals` and are evicted when the deepest ancestor pops.
    failed_goals: FailedGoals,
    /// Per-fact unit-disjunction classification (`0` = unknown, `1` = unit,
    /// `2` = non-unit), allocated lazily on first `split_candidate` check so
    /// repeated goals and case splits never re-test the same disjunction.
    unit_disjunction_state: Vec<u8>,
    /// Rollback buckets indexed by the deepest `active_goals` depth an entry in
    /// `failed_goals` depends on; stored as a lazy intrusive `u32` list into
    /// `scoped_failed_nodes` and drained when that `active_goals` frame pops.
    scoped_failed_head: Vec<u32>,
    scoped_failed_nodes: Vec<(u8, PropId, u32)>,
    scoped_failed_live: usize,
    /// A direct Falsehood or unreachable query already searches these premises
    /// for a contradiction. Repeating that search for another conclusion adds
    /// no information and multiplies work by the order facts at each level.
    in_disjunct_arm_split: bool,
    refuting: bool,
    /// A product-slack step is already searching for its lower half;
    /// nesting another multiplies work by the order facts at each level.
    slack_search: bool,
    /// An interior-sum edge step is already searching for `output < end`;
    /// nesting another multiplies work by the offset rooms at each level.
    interior_sum_search: bool,
    /// `linear_order_from_premise` is already searching for a residual bound;
    /// re-entering from nested bound queries would multiply work without bound.
    in_linear_order_premise: bool,
    /// Current nesting depth of `arithmetic_interval -> land -> prove_direct_subgoal`.
    /// Prevents cyclic or expanding open-term images from looping unboundedly across subgoals.
    landing_depth: u8,
    /// True if any subgoal under the current goal hit `MAX_LANDING_DEPTH`,
    /// so its failure must not be cached in `failed_goals`.
    subgoal_landing_truncated: bool,
    /// Steps this goal's search may still take (`PROOF_STEP_BUDGET`).
    /// Shared with each branch and returned after its search.
    remaining_steps: usize,
    /// The search ran out of steps. The refusal is then a resource
    /// diagnostic, not "no proof".
    steps_exhausted: bool,
    /// A case branch shares its parent's step budget; a top-level prover
    /// gives each goal it is asked for a fresh one.
    branch: bool,
    /// True once `Fact::share_proof_cells(&mut self.facts)` has promoted inline
    /// proof cells on this prover, avoiding O(facts) rescans on sibling branches.
    proof_cells_shared: bool,
    /// True when `equations` includes any `ScalarTerm::Application` equation.
    has_application_equations: bool,
    /// True when `facts` contains any `Proposition::Implication` fact.
    has_implications: bool,
    /// The budget the last top-level goal was given.
    step_limit: usize,
    /// Optional seed subjects for advisory unreachable-branch `Falsehood`
    /// probes, scoping disjunction splitting to the newly introduced branch
    /// facts instead of unrelated dominating disjunctions.
    advisory_seed_subjects: Option<Arc<[ScalarTerm]>>,
    /// Optional reduced step budget for speculative bound probes (`literal_bounds`).
    speculative_step_limit: Option<usize>,
    /// True once a speculative bound probe on this prover already ran
    /// `contradiction` without finding one, avoiding O(K) redundant
    /// contradiction searches across `literal_bounds` binary search probes.
    speculative_no_contradiction: bool,
    /// A theorem's sum subjects, bound to their declarations, so that a goal
    /// may conclude one is in one of its cases. Empty outside a theorem.
    data_subjects: &'a [proof_admission::DataSubject],
}

fn node(conclusion: Proposition, rule: ProofRule) -> ProofNode {
    ProofNode { conclusion, rule }
}

fn primitive(conclusion: Proposition, judgment: PrimitiveJudgment) -> ProofNode {
    node(conclusion, ProofRule::Primitive(judgment))
}

fn step(value: IntegerValue, increase: bool) -> Option<IntegerValue> {
    match (value, increase) {
        (IntegerValue::Signed(value), true) => value.checked_add(1).map(IntegerValue::Signed),
        (IntegerValue::Signed(value), false) => value.checked_sub(1).map(IntegerValue::Signed),
        (IntegerValue::Unsigned(value), true) => value.checked_add(1).map(IntegerValue::Unsigned),
        (IntegerValue::Unsigned(value), false) => value.checked_sub(1).map(IntegerValue::Unsigned),
    }
}

fn collect_term_values(term: &ScalarTerm, out: &mut Vec<ValueId>) {
    if let ScalarTerm::Value { id, .. } = term {
        if !out.contains(id) {
            out.push(*id);
        }
        return;
    }
    for operand in term.operands() {
        collect_term_values(operand, out);
    }
}

/// The subjects `term` names: "an exact value or place, including a
/// projection such as `items.length`" (`wiki/spec/proofs/contracts.md`,
/// "Order reasoning"). A layout query or other application is one subject,
/// as is a field read; literals name none.
fn collect_term_subjects(term: &ScalarTerm, out: &mut Vec<ScalarTerm>) {
    match term {
        semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::Boolean(_)
        | ScalarTerm::IeeeFloatLiteral(_) => {
            return;
        }
        ScalarTerm::Value { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
            if !out.contains(term) =>
        {
            out.push(term.clone());
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {}
    }
    for operand in term.operands() {
        collect_term_subjects(operand, out);
    }
}

fn proposition_subjects(proposition: &Proposition) -> Vec<ScalarTerm> {
    let mut subjects = Vec::new();
    proposition.visit_scalar_terms(|term| collect_term_subjects(term, &mut subjects));
    proposition.visit_integer_math_terms(|term| {
        if let semantic_vocabulary::IntegerMathTerm::MathValue { source_type, value } = term {
            let scalar = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
            if !subjects.contains(&scalar) {
                subjects.push(scalar);
            }
        }
    });
    subjects
}

/// The modular ring decision applies to equalities with wrapping arithmetic.
fn wrapping_equality_terms(goal: &Proposition) -> Option<(&ScalarTerm, &ScalarTerm)> {
    let (left, right) = goal.as_equal()?;
    let wrapping = |term: &ScalarTerm| {
        matches!(
            term,
            ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
        )
    };
    (wrapping(left) || wrapping(right)).then_some((left, right))
}

/// The equation still needed to connect the goal's endpoints through this fact,
/// and whether that fact comes first in the transitivity proof.
fn missing_equality<'a>(
    left: &'a ScalarTerm,
    right: &'a ScalarTerm,
    fact: &'a Proposition,
) -> Option<(&'a ScalarTerm, &'a ScalarTerm, bool)> {
    let (first, second) = fact.as_equal()?;
    if second == right && first != left {
        Some((left, first, false))
    } else if first == left && second != right {
        Some((second, right, true))
    } else {
        None
    }
}

fn term_shares_value(term: &ScalarTerm, targets: &[ValueId]) -> bool {
    if let ScalarTerm::Value { id, .. } = term {
        return targets.contains(id);
    }
    term.operands()
        .into_iter()
        .any(|operand| term_shares_value(operand, targets))
}

fn boolean_value_literal(proposition: &Proposition) -> Option<(ValueId, bool)> {
    match proposition {
        Proposition::Equal(
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
            },
            ScalarTerm::Boolean(value),
        )
        | Proposition::Equal(
            ScalarTerm::Boolean(value),
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
            },
        ) => Some((*id, *value)),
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

fn reserve_cases(available: &mut usize, exhausted: &mut bool, count: usize) -> Option<usize> {
    // A k-way split turns this goal's one combination into k.
    let Some(remaining) = (*available).checked_sub(count.saturating_sub(1)) else {
        *exhausted = true;
        return None;
    };
    Some(std::mem::replace(available, remaining))
}

fn typed_boolean_value_literal(proposition: &Proposition) -> Option<(ValueId, ScalarType, bool)> {
    match proposition {
        Proposition::Equal(
            ScalarTerm::Value {
                id,
                scalar_type: scalar_type @ (ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)),
            },
            ScalarTerm::Boolean(value),
        )
        | Proposition::Equal(
            ScalarTerm::Boolean(value),
            ScalarTerm::Value {
                id,
                scalar_type: scalar_type @ (ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)),
            },
        ) => Some((*id, *scalar_type, *value)),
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

fn boolean_tests(
    alternative: &Proposition,
) -> impl Iterator<Item = (ValueId, ScalarType, bool)> + '_ {
    let terms = match alternative {
        Proposition::Conjunction(parts) => parts.as_slice(),
        term @ Proposition::Truth
        | term @ Proposition::Falsehood
        | term @ Proposition::Atom(_)
        | term @ Proposition::CpuSupports(_)
        | term @ Proposition::Equal(..)
        | term @ Proposition::LessThan(..)
        | term @ Proposition::LessOrEqual(..)
        | term @ Proposition::IntegerMathEqual(..)
        | term @ Proposition::IntegerMathLessThan(..)
        | term @ Proposition::IntegerMathLessOrEqual(..)
        | term @ Proposition::IeeeFloatComparison { .. }
        | term @ Proposition::ScalarIeeeFloatComparison { .. }
        | term @ Proposition::StructuralCaseMembership { .. }
        | term @ Proposition::Disjunction(_)
        | term @ Proposition::Implication { .. }
        | term @ Proposition::ContentConservation(_)
        | term @ Proposition::FloatIntegerConversion(_)
        | term @ Proposition::IeeeFloatIntegerExact { .. }
        | term @ Proposition::IntegerIeeeFloatExact { .. }
        | term @ Proposition::DeclarationIdentity(_)
        | term @ Proposition::IsMere(_)
        | term @ Proposition::Squash(_)
        | term @ Proposition::Boxed(_)
        | term @ Proposition::Universal { .. }
        | term @ Proposition::PortWritten { .. }
        | term @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(term),
    };
    terms.iter().filter_map(|term| match term {
        Proposition::Implication {
            premise,
            conclusion,
        } if matches!(**conclusion, Proposition::Falsehood) => typed_boolean_value_literal(premise)
            .map(|(id, scalar_type, value)| (id, scalar_type, !value)),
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
        | Proposition::ModelSpecificWritten { .. } => typed_boolean_value_literal(term),
    })
}

fn collect_proposition_values(proposition: &Proposition, out: &mut Vec<ValueId>) {
    proposition.visit_scalar_terms(|term| collect_term_values(term, out));
    proposition.visit_integer_math_terms(|term| {
        if let semantic_vocabulary::IntegerMathTerm::MathValue { value, .. } = term {
            out.push(*value);
        }
    });
}

fn append_distinct_positive_boolean_choice(parts: &[Proposition], out: &mut Vec<ValueId>) -> bool {
    if parts.is_empty() {
        return false;
    }
    let start = out.len();
    for part in parts {
        let Some((id, true)) = boolean_value_literal(part) else {
            out.truncate(start);
            return false;
        };
        if out[start..].contains(&id) {
            out.truncate(start);
            return false;
        }
        out.push(id);
    }
    true
}

fn distinct_positive_boolean_choice(parts: &[Proposition]) -> Option<Vec<ValueId>> {
    let mut ids = Vec::new();
    append_distinct_positive_boolean_choice(parts, &mut ids).then_some(ids)
}

fn mutual_exclusion_members(proposition: &Proposition) -> Option<(ValueId, Vec<ValueId>)> {
    let Proposition::Implication {
        premise,
        conclusion,
    } = proposition
    else {
        return None;
    };
    let (chosen, true) = boolean_value_literal(premise)? else {
        return None;
    };
    let mut others = Vec::new();
    match conclusion.as_ref() {
        Proposition::Conjunction(conjuncts) => {
            if conjuncts.is_empty() {
                return None;
            }
            for item in conjuncts {
                let (other, false) = boolean_value_literal(item)? else {
                    return None;
                };
                if other == chosen {
                    return None;
                }
                others.push(other);
            }
        }
        single @ Proposition::Truth
        | single @ Proposition::Falsehood
        | single @ Proposition::Atom(_)
        | single @ Proposition::CpuSupports(_)
        | single @ Proposition::Equal(..)
        | single @ Proposition::LessThan(..)
        | single @ Proposition::LessOrEqual(..)
        | single @ Proposition::IntegerMathEqual(..)
        | single @ Proposition::IntegerMathLessThan(..)
        | single @ Proposition::IntegerMathLessOrEqual(..)
        | single @ Proposition::IeeeFloatComparison { .. }
        | single @ Proposition::ScalarIeeeFloatComparison { .. }
        | single @ Proposition::StructuralCaseMembership { .. }
        | single @ Proposition::Disjunction(_)
        | single @ Proposition::Implication { .. }
        | single @ Proposition::ContentConservation(_)
        | single @ Proposition::FloatIntegerConversion(_)
        | single @ Proposition::IeeeFloatIntegerExact { .. }
        | single @ Proposition::IntegerIeeeFloatExact { .. }
        | single @ Proposition::DeclarationIdentity(_)
        | single @ Proposition::IsMere(_)
        | single @ Proposition::Squash(_)
        | single @ Proposition::Boxed(_)
        | single @ Proposition::Universal { .. }
        | single @ Proposition::PortWritten { .. }
        | single @ Proposition::ModelSpecificWritten { .. } => {
            let (other, false) = boolean_value_literal(single)? else {
                return None;
            };
            if other == chosen {
                return None;
            }
            others.push(other);
        }
    }
    Some((chosen, others))
}

fn term_mentions(term: &ScalarTerm, target: &ScalarTerm) -> bool {
    term == target
        || term
            .operands()
            .into_iter()
            .any(|operand| term_mentions(operand, target))
}

/// When `term` is built from `subject` by exact fixed-carrier additions and
/// subtractions with closed integer offsets, returns `term - subject`.
fn exact_constant_offset(
    term: &ScalarTerm,
    subject: &ScalarTerm,
    integer: IntegerType,
) -> Option<bignum::BigInt> {
    if term == subject {
        return Some(bignum::BigInt::zero());
    }
    let literal = |term: &ScalarTerm| {
        let (value_type, value) = term.integer_big()?;
        (value_type == integer).then_some(value)
    };
    match term {
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer => {
            if let Some(value) = literal(right) {
                return Some(exact_constant_offset(left, subject, integer)?.add(&value));
            }
            let value = literal(left)?;
            Some(exact_constant_offset(right, subject, integer)?.add(&value))
        }
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } if *scalar_type == integer => {
            let value = literal(right)?;
            Some(exact_constant_offset(left, subject, integer)?.sub(&value))
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

/// `value - delta` when representable in `integer`.
fn shift_integer_value(
    integer: IntegerType,
    value: IntegerValue,
    delta: i128,
) -> Option<IntegerValue> {
    let shifted = match value {
        IntegerValue::Signed(signed_value) => {
            IntegerValue::Signed(signed_value.checked_sub(delta)?)
        }
        IntegerValue::Unsigned(unsigned_value) => {
            let result = if delta >= 0 {
                unsigned_value.checked_sub(delta.unsigned_abs())?
            } else {
                unsigned_value.checked_add(delta.unsigned_abs())?
            };
            IntegerValue::Unsigned(result)
        }
    };
    integer.admits(shifted).then_some(shifted)
}

fn sorted_math_equal(first: IntegerMathTerm, second: IntegerMathTerm) -> Proposition {
    if first <= second {
        Proposition::IntegerMathEqual(first, second)
    } else {
        Proposition::IntegerMathEqual(second, first)
    }
}

fn is_bare_scalar(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value { .. } | semantic_vocabulary::scalar_integer_literal!()
    )
}

/// The two sides of a `<=` or `<`, and whether it is strict.
fn order(proposition: &Proposition) -> Option<(bool, &ScalarTerm, &ScalarTerm)> {
    match proposition {
        Proposition::LessOrEqual(left, right) => Some((false, left, right)),
        Proposition::LessThan(left, right) => Some((true, left, right)),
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

/// This rule needs one side to evaluate to an integer constant. Skip other
/// orders before searching for the opposite or expanding their evidence;
/// neither can produce a proof evidence record through this rule.
fn order_with_closed_endpoint(
    proposition: &Proposition,
) -> Option<(bool, &ScalarTerm, &ScalarTerm)> {
    let order @ (_, left, right) = order(proposition)?;
    (left.integer_value().is_some() || right.integer_value().is_some()).then_some(order)
}

fn math_order_with_closed_endpoint(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    let order @ (_, left, right) = ordering::premise_order::math_order(proposition)?;
    (matches!(left, IntegerMathTerm::IntegerLiteral(_))
        || matches!(right, IntegerMathTerm::IntegerLiteral(_)))
    .then_some(order)
}

/// Chains `a R b` and `b R' c` into `a R'' c`, strict when either step is.
fn chain(first: ProofNode, second: ProofNode) -> Result<ProofNode, Unproven> {
    let (Some((first_strict, left, _)), Some((second_strict, _, right))) =
        (order(&first.conclusion), order(&second.conclusion))
    else {
        return Err("chain over a step that is not an order");
    };
    let (left, right) = (left.clone(), right.clone());
    Ok(if first_strict || second_strict {
        node(
            Proposition::LessThan(left, right),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: Arc::new(first),
                middle_to_right: Arc::new(second),
            },
        )
    } else {
        node(
            Proposition::LessOrEqual(left, right),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        )
    })
}

/// `low + addend <= high + addend` from `low <= high`.
fn translate(proof: ProofNode, addend: IntegerMathTerm) -> Option<ProofNode> {
    let Proposition::IntegerMathLessOrEqual(low, high) = &proof.conclusion else {
        return None;
    };
    let conclusion = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(Box::new(low.clone()), Box::new(addend.clone())),
        IntegerMathTerm::Add(Box::new(high.clone()), Box::new(addend.clone())),
    );
    Some(node(
        conclusion,
        ProofRule::IntegerMathOrderTranslation {
            relation: Arc::new(proof),
            addend: std::sync::Arc::new(addend),
        },
    ))
}

/// The two ends of a proved mathematical `<=`.
fn ends(proof: &ProofNode) -> Option<(&IntegerMathTerm, &IntegerMathTerm)> {
    match &proof.conclusion {
        Proposition::IntegerMathLessOrEqual(low, high) => Some((low, high)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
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

/// Chain two mathematical order facts, preserving a strict step on either side.
fn chain_math(first: ProofNode, second: ProofNode) -> Option<ProofNode> {
    let (left_strict, low, first_middle) = ordering::premise_order::math_order(&first.conclusion)?;
    let (right_strict, second_middle, high) =
        ordering::premise_order::math_order(&second.conclusion)?;
    if first_middle != second_middle {
        return None;
    }
    let (conclusion, rule) = if left_strict || right_strict {
        (
            Proposition::IntegerMathLessThan(low.clone(), high.clone()),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: Arc::new(first),
                middle_to_right: Arc::new(second),
            },
        )
    } else {
        (
            Proposition::IntegerMathLessOrEqual(low.clone(), high.clone()),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        )
    };
    Some(node(conclusion, rule))
}

/// An equality or strict order implies the corresponding non-strict order.
fn weaken(relation: ProofNode) -> Result<ProofNode, Unproven> {
    weaken_arc(Arc::new(relation))
}

fn weaken_arc(relation: Arc<ProofNode>) -> Result<ProofNode, Unproven> {
    let (Proposition::Equal(left, right) | Proposition::LessThan(left, right)) =
        &relation.conclusion
    else {
        return Err("weakening requires an equality or strict order");
    };
    let conclusion = Proposition::LessOrEqual(left.clone(), right.clone());
    Ok(node(
        conclusion,
        ProofRule::IntegerOrderWeakening { relation },
    ))
}

/// `a == b` to `b == a`.
fn flip(equality: ProofNode) -> Result<ProofNode, Unproven> {
    flip_arc(Arc::new(equality))
}

fn flip_arc(equality: Arc<ProofNode>) -> Result<ProofNode, Unproven> {
    let Proposition::Equal(left, right) = &equality.conclusion else {
        return Err("symmetry of a non-equality");
    };
    let conclusion = Proposition::Equal(right.clone(), left.clone());
    Ok(node(conclusion, ProofRule::EqualitySymmetry { equality }))
}

/// `goal` from `absurd`, a proved proposition whose denotation is
/// `Falsehood` (a closed false relation, or `true == false`): `Falsehood and
/// goal` has that same denotation, so it holds, and so does `goal`
/// (`wiki/spec/proofs/classicality.md`, contradiction elimination). The
/// kernel recomputes both denotations and refuses when `absurd`'s is not
/// `Falsehood`.
fn ex_falso(absurd: ProofNode, goal: &Proposition) -> ProofNode {
    let both = node(
        Proposition::Conjunction(vec![Proposition::Falsehood, goal.clone()]),
        ProofRule::PredicateDenotation {
            premise: Arc::new(absurd),
        },
    );
    node(
        goal.clone(),
        ProofRule::ConjunctionElimination {
            conjunction: both.into(),
            conjunct: 1,
        },
    )
}

/// Maximum steps and case combinations for a speculative `literal_bounds`
/// probe during join-argument inference. Genuine disjunction-guarded bounds
/// close via unit propagation well within this budget; capping speculative
/// probes prevents unprovable join arguments from burning seconds or
/// exhausting the enclosing machine's obligation step allowance.
const SPECULATIVE_BOUND_STEP_BUDGET: usize = 4_096;
const SPECULATIVE_BOUND_CASE_COMBINATIONS: usize = 16;
const COMPACT_ARRIVAL_STEP_BUDGET: usize = 512;
const COMPACT_ARRIVAL_CASE_COMBINATIONS: usize = 2;

/// Goal IDs identify structure only. Each premise scope owns its own eight
/// mode columns. The common miss costs one index and no tree hash. Clearing
/// only the inserted entries keeps a large machine from penalizing its tail.
#[derive(Default)]
struct FailedGoals {
    positions: Vec<[u32; 8]>,
    entries: Vec<(PropId, u8, Unproven, u128)>,
}

impl FailedGoals {
    fn get(&self, key: PropId, mode: usize) -> Option<(Unproven, u128)> {
        let position = self.positions.get(key.offset())?[mode];
        let &(_, _, reason, dependencies) = self.entries.get(position as usize)?;
        Some((reason, dependencies))
    }

    fn insert(&mut self, key: PropId, mode: u8, reason: Unproven, dependencies: u128) {
        if self.positions.len() <= key.offset() {
            self.positions.resize(key.offset() + 1, [u32::MAX; 8]);
        }
        let position = &mut self.positions[key.offset()][usize::from(mode)];
        if let Some(entry) = self.entries.get_mut(*position as usize) {
            entry.2 = reason;
            entry.3 = dependencies;
        } else {
            *position = u32::try_from(self.entries.len()).expect("bounded proof search");
            self.entries.push((key, mode, reason, dependencies));
        }
    }

    fn remove(&mut self, key: PropId, mode: u8) {
        self.positions[key.offset()][usize::from(mode)] = u32::MAX;
    }

    fn clear(&mut self) {
        for (key, mode, _, _) in self.entries.drain(..) {
            self.positions[key.offset()][usize::from(mode)] = u32::MAX;
        }
    }
}

/// The ordinary bound table follows the same compact fact family as
/// definitions. Outside-family writes append one row, even in a huge machine.
#[derive(Default)]
struct BoundTable {
    family: crate::known::ValueFamily,
    rows: Vec<[Slot; 2]>,
    extra: CandidateMap<ValueId, usize>,
}

impl BoundTable {
    fn get(&self, value: ValueId) -> Option<&[Slot; 2]> {
        let index = self
            .family
            .index(value)
            .or_else(|| self.extra.get(&value).copied())?;
        self.rows.get(index)
    }

    fn set(&mut self, value: ValueId, direction: Direction, slot: Slot) {
        let index = self
            .family
            .index(value)
            .or_else(|| self.extra.get(&value).copied())
            .unwrap_or_else(|| {
                let index = self.rows.len();
                self.extra.insert(value, index);
                self.rows.push([Slot::Unknown, Slot::Unknown]);
                index
            });
        self.rows[index][direction.index()] = slot;
    }
}

#[derive(Clone)]
pub(in crate::proofs::prove) struct ArithmeticImageEntry {
    pub(in crate::proofs::prove) best: Result<ProofNode, Unproven>,
    pub(in crate::proofs::prove) complete: bool,
}

#[derive(Default)]
pub(crate) struct ProverScratchPool {
    exact_facts: ExactFacts,
    pub(in crate::proofs::prove) scoped_bounds: CandidateMap<(ValueId, u8, u32), Slot>,
    pub(in crate::proofs::prove) facts_bounding:
        [CandidateMap<IntegerMathTerm, Option<Arc<[usize]>>>; 2],
    pub(in crate::proofs::prove) arithmetic_image_table:
        [CandidateMap<IntegerMathTerm, ArithmeticImageEntry>; 2],
    pub(in crate::proofs::prove) failed_goals: FailedGoals,
    pub(in crate::proofs::prove) active_cuts: Vec<ActiveCut>,
    pub(in crate::proofs::prove) active_goals: Vec<PropId>,
    pub(in crate::proofs::prove) unit_disjunction_state: Vec<u8>,
    pub(in crate::proofs::prove) scoped_failed_head: Vec<u32>,
    pub(in crate::proofs::prove) scoped_failed_nodes: Vec<(u8, PropId, u32)>,
}

pub(crate) const MAX_PROVER_SCRATCH_POOL_SLOTS: usize = 2;
const MAX_RETAINED_PROVER_MAP_SLOTS: usize = 512;
const MAX_RETAINED_PROVER_VEC_CAPACITY: usize = 1024;

// Legacy unit fixtures reuse the borrowed activity after the prover’s
// last use in the same scope. They exercise explicit recycling instead.
#[cfg(not(test))]
impl Drop for Prover<'_> {
    fn drop(&mut self) {
        self.return_buffers();
    }
}

impl ProverScratchPool {
    pub(crate) fn clear_for_reuse(&mut self) {
        if self.exact_facts.positions.capacity() > 16384 {
            self.exact_facts = ExactFacts::default();
        } else {
            self.exact_facts.clear();
        }
        if self.scoped_bounds.slots.len() > MAX_RETAINED_PROVER_MAP_SLOTS {
            self.scoped_bounds = CandidateMap::default();
        } else {
            self.scoped_bounds.clear();
        }
        for map in &mut self.facts_bounding {
            if map.slots.len() > MAX_RETAINED_PROVER_MAP_SLOTS {
                *map = CandidateMap::default();
            } else {
                map.clear();
            }
        }
        for map in &mut self.arithmetic_image_table {
            if map.slots.len() > MAX_RETAINED_PROVER_MAP_SLOTS {
                *map = CandidateMap::default();
            } else {
                map.clear();
            }
        }
        if self.failed_goals.positions.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY
            || self.failed_goals.entries.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY
        {
            self.failed_goals = FailedGoals::default();
        } else {
            self.failed_goals.clear();
        }
        if self.active_cuts.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY {
            self.active_cuts = Vec::new();
        } else {
            self.active_cuts.clear();
        }
        if self.active_goals.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY {
            self.active_goals = Vec::new();
        } else {
            self.active_goals.clear();
        }
        if self.unit_disjunction_state.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY {
            self.unit_disjunction_state = Vec::new();
        } else {
            self.unit_disjunction_state.clear();
        }
        if self.scoped_failed_head.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY {
            self.scoped_failed_head = Vec::new();
        } else {
            self.scoped_failed_head.clear();
        }
        if self.scoped_failed_nodes.capacity() > MAX_RETAINED_PROVER_VEC_CAPACITY {
            self.scoped_failed_nodes = Vec::new();
        } else {
            self.scoped_failed_nodes.clear();
        }
    }
}

impl<'a> Prover<'a> {
    #[inline]
    pub(in crate::proofs::prove) fn has_settled_bound(
        &self,
        id: ValueId,
        direction: Direction,
    ) -> bool {
        if self.assumptions.scoped_depth > 0 {
            u32::try_from(self.assumptions.scoped_depth).is_ok_and(|depth| {
                matches!(
                    self.scoped_bounds
                        .get(&(id, direction.index() as u8, depth)),
                    Some(Slot::Done(_))
                )
            })
        } else {
            self.bounds
                .as_ref()
                .and_then(|table| table.get(id))
                .is_some_and(|pair| matches!(pair[direction.index()], Slot::Done(_)))
        }
    }

    // Explicit release must end the borrow before callers edit their premises.
    #[cfg(not(test))]
    pub(crate) fn recycle_scratch(self) {
        drop(self);
    }

    #[cfg(test)]
    pub(crate) fn recycle_scratch(&mut self) {
        self.return_buffers();
    }

    fn return_buffers(&mut self) {
        if self.scratch_recycled {
            return;
        }
        self.scratch_recycled = true;
        if let Some(mut table) = self
            .bound_facts
            .take()
            .or_else(|| self.spare_bound_facts.take())
        {
            table.clear();
            self.activity.scratch.worker().spare_bound_facts = Some(table);
        }
        self.activity.scratch.worker().known.recycle(
            std::mem::take(&mut self.facts),
            std::mem::take(&mut self.equations),
            std::mem::take(&mut self.arrival_equations),
            std::mem::take(&mut self.definitions),
            std::mem::take(&mut self.transport),
        );
        if let Some(mut bounds) = self.bounds.take() {
            bounds.rows.clear();
            bounds.extra.clear();
            bounds.family = Default::default();
            self.activity.scratch.worker().spare_bounds = Some(bounds);
        }
        let scratch = ProverScratchPool {
            exact_facts: std::mem::take(&mut self.exact_facts),
            scoped_bounds: std::mem::take(&mut self.scoped_bounds),
            facts_bounding: std::mem::take(&mut self.facts_bounding),
            arithmetic_image_table: std::mem::take(&mut self.arithmetic_image_table),
            failed_goals: std::mem::take(&mut self.failed_goals),
            active_cuts: std::mem::take(&mut self.active_cuts),
            active_goals: std::mem::take(&mut self.active_goals),
            unit_disjunction_state: std::mem::take(&mut self.unit_disjunction_state),
            scoped_failed_head: std::mem::take(&mut self.scoped_failed_head),
            scoped_failed_nodes: std::mem::take(&mut self.scoped_failed_nodes),
        };
        self.activity.scratch.release_prover(scratch);
    }
    pub(in crate::proofs::prove) fn contiguous_axioms(&self) -> &[Proposition] {
        match self.axioms {
            PropositionSlice::Contiguous(slice) => slice,
            PropositionSlice::Borrowed(_) | PropositionSlice::BorrowedPlus(_, _) => self
                .contiguous_axioms
                .get_or_init(|| self.axioms.to_vec())
                .as_slice(),
        }
    }

    pub(crate) fn new(
        context: &'a PropositionContext,
        assumptions: &'a [Proposition],
        axioms: &'a [Proposition],
        values: impl Into<ProofValues<'a>>,
        activity: &'a mut ProofSearchActivity,
    ) -> Self {
        Self::from_slice(
            context,
            PropositionSlice::Contiguous(assumptions),
            PropositionSlice::Contiguous(axioms),
            values,
            activity,
        )
    }

    pub(crate) fn new_borrowed(
        context: &'a PropositionContext,
        assumptions: &'a [&'a Proposition],
        axioms: PropositionSlice<'a>,
        values: impl Into<ProofValues<'a>>,
        activity: &'a mut ProofSearchActivity,
    ) -> Self {
        Self::from_slice(
            context,
            PropositionSlice::Borrowed(assumptions),
            axioms,
            values,
            activity,
        )
    }

    pub(crate) fn from_slice(
        context: &'a PropositionContext,
        original: PropositionSlice<'a>,
        axioms: PropositionSlice<'a>,
        values: impl Into<ProofValues<'a>>,
        activity: &'a mut ProofSearchActivity,
    ) -> Self {
        Self::prepare(
            context,
            Assumptions {
                original,
                local: Vec::new(),
                scoped_depth: 0,
            },
            axioms,
            values.into(),
            activity,
            None,
        )
    }

    fn prepare(
        context: &'a PropositionContext,
        assumptions: Assumptions<'a>,
        axioms: PropositionSlice<'a>,
        values: ProofValues<'a>,
        activity: &'a mut ProofSearchActivity,
        parent: Option<(
            &[Fact],
            &crate::known::NormalizedPremises,
            &crate::known::ValueFamily,
        )>,
    ) -> Self {
        let is_branch = parent.is_some();
        let mut branch = crate::known::BranchPreparation::new(parent);
        activity.started = activity.started.saturating_add(1);
        let crate::known::Known {
            #[cfg(test)]
            normalization_checks,
            facts,
            equations,
            definitions,
            arrival_equations,
            arrival_definitions,
            transport,
        } = crate::known::Known::prepare_with_scratch(
            context,
            assumptions.iter_source(),
            axioms.iter(),
            values,
            Some(&mut branch),
            &mut activity.scratch.worker().known,
        );
        let mut scratch = activity.scratch.acquire_prover();
        scratch.exact_facts.prepare(&facts);
        let exact_facts = scratch.exact_facts;
        #[cfg(test)]
        {
            activity.normalization_checks += normalization_checks;
            activity.exact_fact_work.prepared_facts = activity
                .exact_fact_work
                .prepared_facts
                .saturating_add(facts.len());
            activity.exact_fact_work.prepared_fallback_facts = activity
                .exact_fact_work
                .prepared_fallback_facts
                .saturating_add(exact_facts.broad_count);
        }
        let has_application_equations = equations.iter().any(|&fact_idx| {
            matches!(
                facts[fact_idx].proposition(),
                Proposition::Equal(ScalarTerm::Application { .. }, _)
            )
        });
        let has_implications = facts
            .iter()
            .any(|fact| matches!(fact.proposition(), Proposition::Implication { .. }));
        let mode = activity.mode();
        let spare_bound_facts = activity.scratch.worker().spare_bound_facts.take().into();
        Self {
            mode,
            activity,
            context,
            assumptions,
            normalized_premises: branch.prepared,
            axioms,
            contiguous_axioms: std::cell::OnceCell::new(),
            values,
            facts,
            exact_facts,
            width_binders: std::cell::OnceCell::new(),
            implications: std::cell::OnceCell::new(),
            float_integer_equalities: std::cell::OnceCell::new(),
            literal_landings: std::cell::OnceCell::new(),
            float_meaning_index: std::cell::OnceCell::new(),
            equations,
            definitions,
            fact_users: None,
            arrival_equations,
            arrival_definitions,
            transport,
            bounds: None,
            scoped_bounds: scratch.scoped_bounds,
            bound_facts: std::cell::OnceCell::new(),
            spare_bound_facts,
            bound_search_depth: 0,
            bound_hit_in_progress: false,
            prewarming_bounds: false,
            scratch_recycled: false,
            order_contradiction: std::cell::OnceCell::new(),
            fact_relations: std::cell::OnceCell::new(),
            integer_relation_facts: std::cell::OnceCell::new(),
            math_equality_diffs: std::cell::OnceCell::new(),
            math_composed_orders: std::cell::OnceCell::new(),
            active_equal_term_limits: [None; 16],
            active_equal_term_limit_len: 0,
            facts_bounding: scratch.facts_bounding,
            arithmetic_image_table: scratch.arithmetic_image_table,
            order_graph: std::cell::OnceCell::new(),
            contradiction_result: None,
            linear_system: Default::default(),
            translated_order_facts: None,
            linear_only_system: std::cell::OnceCell::new(),
            linear_only_equalities: std::cell::OnceCell::new(),
            linear_order_premises: std::cell::OnceCell::new(),
            case_split: true,
            remaining_case_combinations: CASE_COMBINATION_BUDGET - 1,
            case_combinations_exhausted: false,
            in_transport_at: None,
            in_landed_transport: false,
            in_landed_denotation: false,
            conjunction_spent_combinations: false,
            found_scalar_counterexample: false,
            skip_call_counterexample: false,
            #[cfg(test)]
            call_model_attempted: std::cell::Cell::new(false),
            child_counterexample_for_goal: false,
            subgoal_case_exhausted: false,
            active_cuts: scratch.active_cuts,
            initial_active_cuts: 0,
            active_goals: scratch.active_goals,
            active_goal_hit_mask: 0,
            active_goal_hit_overflow: false,
            failed_goals: scratch.failed_goals,
            unit_disjunction_state: scratch.unit_disjunction_state,
            scoped_failed_head: scratch.scoped_failed_head,
            scoped_failed_nodes: scratch.scoped_failed_nodes,
            scoped_failed_live: 0,
            in_disjunct_arm_split: false,
            refuting: false,
            slack_search: false,
            interior_sum_search: false,
            in_linear_order_premise: false,
            landing_depth: 0,
            subgoal_landing_truncated: false,
            remaining_steps: PROOF_STEP_BUDGET,
            steps_exhausted: false,
            branch: is_branch,
            proof_cells_shared: false,
            has_application_equations,
            has_implications,
            step_limit: PROOF_STEP_BUDGET,
            advisory_seed_subjects: None,
            speculative_step_limit: None,
            speculative_no_contradiction: false,
            data_subjects: &[],
        }
    }

    pub(crate) fn over_data(mut self, data_subjects: &'a [proof_admission::DataSubject]) -> Self {
        self.data_subjects = data_subjects;
        self
    }

    /// Cap search effort for a speculative weakenable join arrival that falls
    /// back to weakening on failure. Declared invariants and mandatory
    /// obligations always run with the full budget.
    #[inline]
    pub(in crate::proofs::prove) fn implications(&self) -> &ImplicationConclusions {
        self.implications
            .get_or_init(|| ImplicationConclusions::new(&self.facts))
    }

    #[inline]
    pub(in crate::proofs::prove) fn bound_facts(&self) -> &BoundFacts {
        self.bound_facts.get_or_init(|| {
            BoundFacts::prepare(
                self.spare_bound_facts.take().unwrap_or_default(),
                &self.facts,
                &self.definitions,
            )
        })
    }

    pub(crate) fn with_speculative_join_budget(mut self) -> Self {
        self.speculative_step_limit = Some(SPECULATIVE_BOUND_STEP_BUDGET);
        self.remaining_case_combinations = self
            .remaining_case_combinations
            .min(SPECULATIVE_BOUND_CASE_COMBINATIONS);
        self
    }

    pub(crate) fn with_compact_arrival_budget(mut self, goal: &Proposition) -> Self {
        let step_budget = if let Proposition::Conjunction(parts) = goal
            && parts.len() > 256
        {
            parts.len().saturating_add(256).clamp(512, 4096)
        } else {
            COMPACT_ARRIVAL_STEP_BUDGET
        };
        self.speculative_step_limit = Some(step_budget);
        self.remaining_case_combinations = self
            .remaining_case_combinations
            .min(COMPACT_ARRIVAL_CASE_COMBINATIONS);
        self
    }

    pub(crate) const fn floor_only(&self) -> bool {
        matches!(self.mode, crate::AutomaticDischargeMode::FloorOnly)
    }

    fn recorded_literal(&self, value: ValueId, direction: Direction) -> Option<IntegerValue> {
        let slot = if self.assumptions.scoped_depth == 0 {
            &self.bounds.as_ref()?.get(value)?[direction.index()]
        } else {
            self.scoped_bounds.get(&(
                value,
                direction.index() as u8,
                self.assumptions.scoped_depth as u32,
            ))?
        };
        match slot {
            Slot::Done(bound) | Slot::InProgress(bound) => bound.as_ref()?.literal.compact(),
            Slot::Unknown => None,
        }
    }

    fn projected_endpoint(
        &mut self,
        term: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<IntegerValue> {
        if term.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        if let Some((_, literal)) = term.integer_value() {
            return Some(literal);
        }
        if let ScalarTerm::Value { id, .. } = term {
            return self
                .bound_literal(*id, direction)
                .or_else(|| match direction {
                    Direction::Lower => integer.minimum_value(),
                    Direction::Upper => integer.maximum_value(),
                });
        }
        let literal = |term: &ScalarTerm| match term.integer_value()?.1 {
            IntegerValue::Signed(value) => Some(value),
            IntegerValue::Unsigned(value) => i128::try_from(value).ok(),
        };
        let (base, delta) = if let ScalarTerm::ExactIntegerAdd { left, right, .. } = term {
            if let Some(offset) = literal(right) {
                (left, offset.checked_neg()?)
            } else {
                (right, literal(left)?.checked_neg()?)
            }
        } else if let ScalarTerm::ExactIntegerSubtract { left, right, .. } = term {
            (left, literal(right)?)
        } else {
            return None;
        };
        shift_integer_value(
            integer,
            self.projected_endpoint(base, integer, direction)?,
            delta,
        )
    }

    fn project_arm(
        &mut self,
        arm: &Proposition,
        subject: &ScalarTerm,
        integer: IntegerType,
        limits: &mut [Option<IntegerValue>; 2],
    ) {
        if let Proposition::Conjunction(parts) = arm {
            for part in parts {
                self.project_arm(part, subject, integer, limits);
            }
            return;
        }
        let (Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right)) = arm
        else {
            return;
        };
        let equal = matches!(arm, Proposition::Equal(..));
        let strict = matches!(arm, Proposition::LessThan(..));
        for (target, other, side) in [
            (left, right, Direction::Upper),
            (right, left, Direction::Lower),
        ] {
            if target != subject || other == subject {
                continue;
            }
            for (index, direction, better) in [
                (0, Direction::Lower, Ordering::Greater),
                (1, Direction::Upper, Ordering::Less),
            ] {
                if !equal && side != direction {
                    continue;
                }
                let Some(mut candidate) = self.projected_endpoint(other, integer, direction) else {
                    continue;
                };
                if strict {
                    let Some(next) =
                        step(candidate, index == 0).filter(|&value| integer.admits(value))
                    else {
                        continue;
                    };
                    candidate = next;
                }
                if limits[index].is_none()
                    || limits[index]
                        .is_some_and(|old| integer.compare(candidate, old) == Some(better))
                {
                    limits[index] = Some(candidate);
                }
            }
        }
    }

    fn disjunction_arm_bound_candidates(
        &mut self,
        value: ValueId,
        subject: &ScalarTerm,
        integer: IntegerType,
    ) -> [Vec<IntegerValue>; 2] {
        let mut candidates = [Vec::new(), Vec::new()];
        if self.bound_facts().all_disjunctions().is_empty() {
            return candidates;
        }
        // The unanimous index covers literals and direct values. The existing
        // value-user adjacency also includes exact offsets and arms removed
        // by a known tag. Never probe disjunctions unrelated to this value.
        let users = self.fact_users.get_or_insert_with(|| {
            crate::known::Known::build_fact_users(&self.facts, &self.definitions)
        });
        let mut indices = users.disjunctions_for(value, &self.facts);
        for ordinal in 0..self.bound_facts().disjunction_count(value) {
            let index = self.bound_facts().disjunction_at(value, ordinal);
            if self.facts[index].axiom.is_some() {
                indices.push(index);
            }
        }
        type Limits = [Option<IntegerValue>; 2];
        let intersect = |mut limits: Limits, other: Limits| {
            for (side, tighter) in [(0, Ordering::Greater), (1, Ordering::Less)] {
                if let Some(next) = other[side]
                    && !limits[side].is_some_and(|old| integer.compare(next, old) != Some(tighter))
                {
                    limits[side] = Some(next);
                }
            }
            limits
        };
        let include = |hull: &mut Option<Limits>, mut limits: Limits| {
            if let Some(previous) = *hull {
                for (side, wider) in [(0, Ordering::Less), (1, Ordering::Greater)] {
                    limits[side] = limits[side].zip(previous[side]).map(|(next, old)| {
                        if integer.compare(next, old) == Some(wider) {
                            next
                        } else {
                            old
                        }
                    });
                }
            }
            *hull = Some(limits);
        };
        // Intersect unconditional envelopes and matching Boolean alternatives
        // before taking the final hull. This keeps correlated choices linear:
        // e.g. (1 or 9) and (2 or 9) leave only 9, without a cross product.
        let mut global = [None, None];
        let mut by_tag = CandidateMap::<(ValueId, bool), Limits>::default();
        let mut projected = Vec::new();
        for index in indices {
            let predicate = self.facts[index].retained_predicate();
            let Proposition::Disjunction(arms) = predicate.as_ref() else {
                continue;
            };
            let tags = if let [left, right] = arms.as_slice()
                && let Some((id, scalar_type, first)) = boolean_tests(left).next()
                && boolean_tests(right).any(|test| test == (id, scalar_type, !first))
            {
                Some((id, first))
            } else {
                None
            };
            let mut hull = None;
            let start = projected.len();
            for (arm_index, arm) in arms.iter().enumerate() {
                if self.is_trivially_contradicted_arm(arm) {
                    continue;
                }
                let mut limits = [None, None];
                self.project_arm(arm, subject, integer, &mut limits);
                let tag = tags.map(|(id, first)| (id, first == (arm_index == 0)));
                if let Some(key) = tag {
                    let previous = by_tag.get(&key).copied().unwrap_or([None, None]);
                    by_tag.insert(key, intersect(previous, limits));
                }
                include(&mut hull, limits);
                projected.push((start, limits, tag));
            }
            if let Some(limits) = hull {
                global = intersect(global, limits);
            }
        }
        for group in projected.chunk_by(|left, right| left.0 == right.0) {
            let mut hull = None;
            for &(_, limits, tag) in group {
                let mut limits = intersect(limits, global);
                if let Some(&other) = tag.and_then(|key| by_tag.get(&key)) {
                    limits = intersect(limits, other);
                }
                if let [Some(low), Some(high)] = limits
                    && integer.compare(low, high) == Some(Ordering::Greater)
                {
                    continue;
                }
                include(&mut hull, limits);
            }
            if let Some(limits) = hull {
                for (side, carrier, better) in [
                    (0, integer.minimum_value(), Ordering::Greater),
                    (1, integer.maximum_value(), Ordering::Less),
                ] {
                    if let (Some(candidate), Some(endpoint)) = (limits[side], carrier)
                        && integer.compare(candidate, endpoint) == Some(better)
                        && candidates[side].len() < INTERVAL_CANDIDATES
                        && !candidates[side].contains(&candidate)
                    {
                        candidates[side].push(candidate);
                    }
                }
            }
        }
        for side in &mut candidates {
            side.sort_unstable_by(|left, right| {
                integer.compare(*left, *right).unwrap_or(Ordering::Equal)
            });
        }
        candidates
    }
    /// The tightest literal bounds this prover can prove on an integer
    /// `value`, lower then upper, leaving out a bound that is only its
    /// carrier's. Each is found with the proof that a goal stating it would
    /// get, so a caller may state either as a goal here and have it proved.
    pub(crate) fn literal_bounds(
        &mut self,
        value: ValueId,
    ) -> (Option<IntegerValue>, Option<IntegerValue>) {
        let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value) else {
            return (None, None);
        };
        // A rigid width has no concrete endpoint. Reporting bounds here
        // must not turn an unknown carrier into a literal interval.
        let (Some(minimum), Some(maximum)) = (integer.minimum_value(), integer.maximum_value())
        else {
            return (None, None);
        };
        let narrower = |literal: Option<IntegerValue>, carrier: IntegerValue| {
            literal.filter(|literal| integer.compare(*literal, carrier) != Some(Ordering::Equal))
        };
        let mut lower = narrower(self.bound_literal(value, Direction::Lower), minimum);
        let mut upper = narrower(self.bound_literal(value, Direction::Upper), maximum);
        if integer.compare(lower.unwrap_or(minimum), upper.unwrap_or(maximum))
            == Some(Ordering::Equal)
        {
            return (lower, upper);
        }
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        let [lowers, uppers] = self.disjunction_arm_bound_candidates(value, &subject, integer);
        let (try_lower, try_upper) = (!lowers.is_empty(), !uppers.is_empty());
        if !try_lower && !try_upper {
            return (lower, upper);
        }
        let mut candidates = lowers.clone();
        candidates.extend_from_slice(&uppers);
        candidates.sort_unstable_by(|left, right| {
            integer.compare(*left, *right).unwrap_or(Ordering::Equal)
        });
        candidates.dedup();
        let effective_low = lower.unwrap_or(minimum);
        let effective_high = upper.unwrap_or(maximum);
        let weakest_lower = try_lower
            .then(|| {
                lowers.iter().copied().find(|&candidate| {
                    integer.compare(candidate, effective_low) == Some(Ordering::Greater)
                        && integer.compare(candidate, effective_high) != Some(Ordering::Greater)
                })
            })
            .flatten();
        let weakest_upper = try_upper
            .then(|| {
                uppers.iter().rev().copied().find(|&candidate| {
                    integer.compare(candidate, effective_high) == Some(Ordering::Less)
                        && integer.compare(candidate, effective_low) != Some(Ordering::Less)
                })
            })
            .flatten();
        let models = if (weakest_lower.is_none() && weakest_upper.is_none())
            || !self.assumptions.local.is_empty()
        {
            [None, None]
        } else {
            self.validated_endpoint_values_for_targets(
                value,
                &subject,
                integer,
                (minimum, maximum),
                &candidates,
                [weakest_lower, weakest_upper],
            )
        };

        // `c <= subject` is monotone in `c`: if the weakest (smallest) candidate
        // cannot be proved, no stronger candidate can either; otherwise binary
        // search finds the tightest provable lower bound in O(log K) probes.
        if try_lower {
            let lower_candidates: Vec<IntegerValue> = lowers
                .iter()
                .copied()
                .filter(|&candidate| {
                    integer.compare(candidate, minimum) != Some(Ordering::Equal)
                        && !lower.is_some_and(|current| {
                            integer.compare(candidate, current) != Some(Ordering::Greater)
                        })
                        && !models.iter().flatten().any(|model_value| {
                            integer.compare(*model_value, candidate) == Some(Ordering::Less)
                        })
                })
                .collect();
            let mut prove_lower = |candidate: IntegerValue| -> bool {
                ScalarTerm::integer(integer, candidate).is_ok_and(|literal| {
                    self.prove_speculative_bound(&Proposition::LessOrEqual(
                        literal,
                        subject.clone(),
                    ))
                })
            };
            if let Some(&weakest) = lower_candidates.first()
                && prove_lower(weakest)
            {
                let mut low_index = 0usize;
                let mut high_index = lower_candidates.len();
                while low_index + 1 < high_index {
                    let mid = low_index + (high_index - low_index) / 2;
                    if prove_lower(lower_candidates[mid]) {
                        low_index = mid;
                    } else {
                        high_index = mid;
                    }
                }
                lower = Some(lower_candidates[low_index]);
            }
        }

        // `subject <= c` is monotone in `c`: test the weakest (largest) candidate
        // first, then binary search for the tightest provable upper bound.
        if try_upper {
            let upper_candidates: Vec<IntegerValue> = uppers
                .iter()
                .copied()
                .filter(|&candidate| {
                    integer.compare(candidate, maximum) != Some(Ordering::Equal)
                        && !upper.is_some_and(|current| {
                            integer.compare(candidate, current) != Some(Ordering::Less)
                        })
                        && !models.iter().flatten().any(|model_value| {
                            integer.compare(*model_value, candidate) == Some(Ordering::Greater)
                        })
                })
                .collect();
            let mut prove_upper = |candidate: IntegerValue| -> bool {
                ScalarTerm::integer(integer, candidate).is_ok_and(|literal| {
                    self.prove_speculative_bound(&Proposition::LessOrEqual(
                        subject.clone(),
                        literal,
                    ))
                })
            };
            if let Some(&weakest) = upper_candidates.last()
                && prove_upper(weakest)
            {
                let mut low_index = 0usize;
                let mut high_index = upper_candidates.len() - 1;
                while low_index < high_index {
                    let mid = low_index + (high_index - low_index) / 2;
                    if prove_upper(upper_candidates[mid]) {
                        high_index = mid;
                    } else {
                        low_index = mid + 1;
                    }
                }
                upper = Some(upper_candidates[high_index]);
            }
        }
        (lower, upper)
    }

    fn prove_speculative_bound(&mut self, goal: &Proposition) -> bool {
        let saved_exhausted = self.activity.exhausted_steps;
        let saved_remaining_steps = self.remaining_steps;
        let saved_steps_exhausted = self.steps_exhausted;
        let saved_step_limit = self.step_limit;
        let saved_case_budget = self.remaining_case_combinations;
        let saved_case_exhausted = self.case_combinations_exhausted;
        let saved_subgoal_case_exhausted = self.subgoal_case_exhausted;
        let saved_speculative_limit = self.speculative_step_limit;
        self.speculative_step_limit = Some(SPECULATIVE_BOUND_STEP_BUDGET);
        self.remaining_case_combinations = self
            .remaining_case_combinations
            .min(SPECULATIVE_BOUND_CASE_COMBINATIONS);
        self.case_combinations_exhausted = false;
        self.subgoal_case_exhausted = false;
        let ok = self
            .with_search_stack(|prover| prover.prove_entered(goal, false))
            .is_ok();
        self.speculative_step_limit = saved_speculative_limit;
        self.activity.exhausted_steps = saved_exhausted;
        self.remaining_steps = saved_remaining_steps;
        self.steps_exhausted = saved_steps_exhausted;
        self.step_limit = saved_step_limit;
        self.remaining_case_combinations = saved_case_budget;
        self.case_combinations_exhausted = saved_case_exhausted;
        self.subgoal_case_exhausted = saved_subgoal_case_exhausted;
        ok
    }

    /// Returns a constant `k < extent` when `value` is pinned to `k` by its
    /// tightest literal bounds or by the cached linear equation system.
    pub(crate) fn proved_constant_u64(&mut self, value: ValueId, extent: u64) -> Option<u64> {
        if extent == 0 {
            return None;
        }
        let ScalarType::Integer(integer) = self.values.scalar_type(value)? else {
            return None;
        };
        let (Some(minimum), Some(maximum)) = (integer.minimum_value(), integer.maximum_value())
        else {
            return None;
        };
        let narrower = |literal: Option<IntegerValue>, carrier: IntegerValue| {
            literal.filter(|literal| integer.compare(*literal, carrier) != Some(Ordering::Equal))
        };
        let lower = narrower(self.bound_literal(value, Direction::Lower), minimum);
        let upper = narrower(self.bound_literal(value, Direction::Upper), maximum);
        let effective_low = lower.unwrap_or(minimum);
        let effective_high = upper.unwrap_or(maximum);
        let to_bounded_u64 = |literal: IntegerValue| -> Option<u64> {
            let as_u64 = match literal {
                IntegerValue::Unsigned(unsigned_value) => u64::try_from(unsigned_value).ok(),
                IntegerValue::Signed(signed_value) => u64::try_from(signed_value).ok(),
            };
            as_u64.filter(|&constant_value| constant_value < extent)
        };
        if integer.compare(effective_low, effective_high) == Some(Ordering::Equal)
            && let Some(constant_value) = to_bounded_u64(effective_low)
        {
            return Some(constant_value);
        }
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        if let Some(constant_value) = self.linear_constant_u64(&subject, extent) {
            return Some(constant_value);
        }
        if self.bound_facts().all_disjunctions().is_empty() {
            return None;
        }
        let has_disjunction_bounds = self.bound_facts().has_disjunctions_for(value);
        if !has_disjunction_bounds && lower.is_some() && upper.is_some() {
            return None;
        }
        let mut compared = Vec::new();

        for ordinal in 0..self.bound_facts().disjunction_count(value) {
            let fact_index = self.bound_facts().disjunction_at(value, ordinal);
            compared_literals(
                self.facts[fact_index].proposition(),
                &subject,
                &mut compared,
            );
        }
        if compared.is_empty() {
            return None;
        }
        let (case_lower, case_upper) = self.literal_bounds(value);
        let case_lo = case_lower.unwrap_or(minimum);
        let case_hi = case_upper.unwrap_or(maximum);
        if integer.compare(case_lo, case_hi) == Some(Ordering::Equal) {
            return to_bounded_u64(case_lo);
        }
        None
    }

    /// Whether the last goal's search ran out of its step budget, so its
    /// failure is a resource limit and says nothing about the goal.
    pub(crate) fn steps_exhausted(&self) -> bool {
        self.steps_exhausted
    }

    pub(crate) fn budget_exhausted(&self) -> bool {
        self.steps_exhausted || self.case_combinations_exhausted
    }

    pub(crate) fn found_scalar_counterexample(&self) -> bool {
        self.found_scalar_counterexample
    }

    /// The step budget the last goal's search was given: the full budget,
    /// or the smaller one once its scope has spent a full budget on goals
    /// that ran out.
    pub(crate) fn step_limit(&self) -> u32 {
        u32::try_from(self.step_limit).unwrap_or(u32::MAX)
    }

    /// Run a recursive proof-search step, continuing on a fresh 8 MiB scoped
    /// thread whenever `activity.stack_depth` reaches the current stack segment's
    /// frame allowance.
    pub(in crate::proofs::prove) fn with_search_stack<T: Send>(
        &mut self,
        search: impl FnOnce(&mut Self) -> T + Send,
    ) -> T {
        let prev_depth = self.activity.stack_depth;
        let prev_fresh = self.activity.on_fresh_stack;
        let limit = if prev_fresh {
            STACK_LIMIT_CONTINUATION
        } else if worker_budget::on_budget_worker() {
            STACK_LIMIT_WORKER
        } else {
            STACK_LIMIT_CALLER
        };
        if prev_depth >= limit {
            self.activity.stack_depth = 1;
            self.activity.on_fresh_stack = true;
            let result = std::thread::scope(|scope| {
                let handle = std::thread::Builder::new()
                    .name("omega-proof-stack".to_owned())
                    .stack_size(worker_budget::WORKER_STACK_BYTES)
                    .spawn_scoped(scope, || search(self))
                    .expect("spawn proof search stack continuation");
                handle.join()
            });
            self.activity.stack_depth = prev_depth;
            self.activity.on_fresh_stack = prev_fresh;
            return match result {
                Ok(value) => value,
                Err(payload) => std::panic::resume_unwind(payload),
            };
        }

        self.activity.stack_depth = prev_depth.saturating_add(1);
        let value = search(self);
        self.activity.stack_depth = prev_depth;
        value
    }

    /// A proof evidence record whose conclusion is exactly `goal`: directly, or by a
    /// case split over a disjunctive fact.
    pub(crate) fn prove(&mut self, goal: &Proposition) -> Result<ProofNode, Unproven> {
        self.prove_with_diagnosis(goal, true)
    }

    /// A probe that discards refusal details has no use for the separate
    /// search proving the opposite order after failure. The proof search
    /// itself has the same budget and case rules in both modes.
    pub(crate) fn prove_with_diagnosis(
        &mut self,
        goal: &Proposition,
        diagnose: bool,
    ) -> Result<ProofNode, Unproven> {
        self.with_search_stack(|prover| prover.prove_entered(goal, diagnose))
    }

    /// Advisory refutation probe for unreachable-branch warnings.
    ///
    /// Runs direct checks and concrete scalar counterexample search before
    /// seed-scoped disjunction splitting and contradiction search, bounding
    /// search effort so reachable branches never exhaust the full obligation
    /// budget.
    pub(crate) fn prove_advisory_falsehood(
        &mut self,
        seed_assumption_indices: &[usize],
    ) -> Result<ProofNode, Unproven> {
        const ADVISORY_STEP_BUDGET: usize = 512;
        const ADVISORY_CASE_COMBINATIONS: usize = 5;
        self.speculative_step_limit = Some(ADVISORY_STEP_BUDGET);
        self.remaining_case_combinations = self
            .remaining_case_combinations
            .min(ADVISORY_CASE_COMBINATIONS);
        let mut seed_direct = Vec::new();
        for &seed_index in seed_assumption_indices {
            if let Some(proposition) = self.assumptions.original.get(seed_index) {
                for subject in proposition_subjects(proposition) {
                    if !seed_direct.contains(&subject) {
                        seed_direct.push(subject);
                    }
                }
            }
        }
        self.with_search_stack(|prover| {
            prover.prove_advisory_falsehood_entered(Arc::from(seed_direct))
        })
    }

    fn prove_advisory_falsehood_entered(
        &mut self,
        seed_direct: Arc<[ScalarTerm]>,
    ) -> Result<ProofNode, Unproven> {
        let goal = &Proposition::Falsehood;
        let budget = self.speculative_step_limit.unwrap_or(PROOF_STEP_BUDGET);
        self.remaining_steps = budget;
        self.steps_exhausted = false;
        self.step_limit = budget;
        if let Some(index) = self.exact_fact(goal) {
            return Ok(self.facts[index].proof(&self.facts));
        }
        if let Some(index) = self.exact_facts.falsehood_fact() {
            return Ok(ex_falso(self.facts[index].proof(&self.facts), goal));
        }
        if let Some(proof) = self.direct_leaf_proof(goal) {
            return Ok(proof);
        }
        // A verified concrete scalar assignment satisfying all hypotheses
        // mathematically proves `Falsehood` is unprovable under any sound
        // derivation; check it before `prove_direct`, case splitting, and
        // contradiction search so reachable advisory branches exit immediately.
        let has_disjunctions = !self.bound_facts().all_disjunctions().is_empty();
        let has_ce = if has_disjunctions {
            self.has_scalar_counterexample(goal)
        } else {
            self.has_fast_scalar_counterexample(goal)
        };
        if has_ce {
            self.found_scalar_counterexample = true;
            return Err("scalar counterexample");
        }
        self.active_goals
            .push(self.activity.scratch.intern_goal(goal));
        let direct = self.prove_direct(goal);
        if let Ok(proof) = direct {
            self.active_goals.pop();
            return Ok(proof);
        }
        if self.case_split && has_disjunctions {
            let saved_seed = self.advisory_seed_subjects.take();
            if !seed_direct.is_empty() {
                self.advisory_seed_subjects = Some(seed_direct);
            }
            let saved_child_ce = std::mem::replace(&mut self.child_counterexample_for_goal, false);
            let split_res = self.split(goal);
            self.advisory_seed_subjects = saved_seed;
            let child_found_ce =
                std::mem::replace(&mut self.child_counterexample_for_goal, saved_child_ce);
            if let Some(proof) = split_res {
                self.active_goals.pop();
                return Ok(proof);
            }
            if child_found_ce {
                self.found_scalar_counterexample = true;
                self.active_goals.pop();
                return direct;
            }
            if self.steps_exhausted || self.remaining_steps == 0 {
                self.active_goals.pop();
                return direct;
            }
        }
        let unreach = self.unreachable(goal);
        self.active_goals.pop();
        unreach.ok_or_else(|| direct.err().unwrap_or("no proof"))
    }

    fn prove_entered(
        &mut self,
        goal: &Proposition,
        classify_false_order: bool,
    ) -> Result<ProofNode, Unproven> {
        let top_level = !self.branch && self.active_goals.is_empty();
        let default_budget = if self.activity.exhausted_steps < EXHAUSTED_SCOPE_ALLOWANCE {
            PROOF_STEP_BUDGET
        } else {
            EXHAUSTED_SCOPE_STEP_BUDGET
        };
        let budget = self.speculative_step_limit.unwrap_or(default_budget);
        if top_level {
            self.remaining_steps = budget;
            self.steps_exhausted = false;
            self.step_limit = budget;
        }
        let depth = self.active_goals.len();
        // A leaf never enters the recursive search or the interner. Charge
        // exactly one step, as for any other successfully entered goal.
        if self.remaining_steps != 0 {
            let direct = if let Some(index) = self.exact_fact(goal) {
                Some(self.facts[index].proof(&self.facts))
            } else if let Some(index) = self.exact_facts.falsehood_fact() {
                Some(ex_falso(self.facts[index].proof(&self.facts), goal))
            } else {
                self.direct_leaf_proof(goal)
            };
            if let Some(proof) = direct {
                self.remaining_steps -= 1;
                if depth == 0 {
                    self.found_scalar_counterexample = false;
                }
                return Ok(proof);
            }
        }
        let key = self.activity.scratch.intern_goal(goal);
        if let Some(index) = self.active_goals.iter().position(|&active| active == key) {
            if index < 128 {
                self.active_goal_hit_mask |= 1u128 << index;
            } else {
                self.active_goal_hit_overflow = true;
            }
            return Err("recursive goal under unchanged premises");
        }
        let failed_bucket = (usize::from(self.case_split) << 2)
            | (usize::from(self.refuting) << 1)
            | usize::from(self.interior_sum_search);
        // Direct subgoals that never invoke `split_candidate` (nor spawn a
        // local-premise `Falsehood` branch) do not depend on `active_cuts`,
        // so failed refutation/transport subgoals share `failed_goals` even
        // while `split_with_scope` holds a temporary cut.
        let cuts_unchanged_or_unused = self.active_cuts.len() == self.initial_active_cuts
            || (!self.case_split
                && !matches!(
                    goal,
                    Proposition::Falsehood | Proposition::Implication { .. }
                ));
        if !top_level
            && cuts_unchanged_or_unused
            && let Some((reason, dep_mask)) = self.failed_goals.get(key, failed_bucket)
        {
            self.active_goal_hit_mask |= dep_mask;
            return Err(reason);
        }
        let Some(remaining) = self.remaining_steps.checked_sub(1) else {
            self.steps_exhausted = true;
            return Err(STEPS_EXHAUSTED);
        };
        self.remaining_steps = remaining;
        let saved_hit_mask = std::mem::replace(&mut self.active_goal_hit_mask, 0);
        let saved_hit_overflow = std::mem::replace(&mut self.active_goal_hit_overflow, false);
        let saved_case_exhausted = std::mem::replace(&mut self.subgoal_case_exhausted, false);
        let saved_landing_truncated = std::mem::replace(&mut self.subgoal_landing_truncated, false);
        let saved_found_ce = std::mem::replace(&mut self.found_scalar_counterexample, false);
        self.active_goals.push(key);
        let result = self.prove_goal(goal);
        self.active_goals.pop();
        if depth > 0 {
            self.found_scalar_counterexample = saved_found_ce;
        } else if result.is_ok() {
            self.found_scalar_counterexample = false;
        }
        if let Some(head) = self.scoped_failed_head.get_mut(depth) {
            let mut cursor = std::mem::replace(head, u32::MAX);
            while cursor != u32::MAX {
                let (slot, ref key, next) = self.scoped_failed_nodes[cursor as usize];
                self.failed_goals.remove(*key, slot);
                self.scoped_failed_live -= 1;
                cursor = next;
            }
            if self.scoped_failed_live == 0 {
                self.scoped_failed_nodes.clear();
            }
        }
        let inner_hit_mask = self.active_goal_hit_mask;
        let inner_hit_overflow = self.active_goal_hit_overflow;
        let inner_case_exhausted = self.subgoal_case_exhausted;
        let inner_landing_truncated = self.subgoal_landing_truncated;
        let dep_mask = if depth < 128 {
            inner_hit_mask & ((1u128 << depth) - 1)
        } else {
            inner_hit_mask
        };
        self.active_goal_hit_mask = saved_hit_mask | dep_mask;
        self.active_goal_hit_overflow = saved_hit_overflow || inner_hit_overflow;
        self.subgoal_case_exhausted = saved_case_exhausted || inner_case_exhausted;
        self.subgoal_landing_truncated = saved_landing_truncated || inner_landing_truncated;
        if let Err(reason) = result
            && cuts_unchanged_or_unused
            && !self.steps_exhausted
            && !inner_case_exhausted
            && !inner_landing_truncated
            && !inner_hit_overflow
            && depth < 128
        {
            let slot = (u8::from(self.case_split) << 2)
                | (u8::from(self.refuting) << 1)
                | u8::from(self.interior_sum_search);
            if dep_mask != 0 {
                let owner_depth = 127 - dep_mask.leading_zeros() as usize;
                if self.scoped_failed_head.len() <= owner_depth {
                    self.scoped_failed_head.resize(owner_depth + 1, u32::MAX);
                }
                let node_id = u32::try_from(self.scoped_failed_nodes.len())
                    .expect("scoped failed goal count fits in u32");
                assert!(node_id != u32::MAX, "scoped failed goal sentinel overflow");
                let prev_head = self.scoped_failed_head[owner_depth];
                self.scoped_failed_nodes.push((slot, key, prev_head));
                self.scoped_failed_head[owner_depth] = node_id;
                self.scoped_failed_live += 1;
            }
            self.failed_goals.insert(key, slot, reason, dep_mask);
        }
        if top_level && self.steps_exhausted {
            self.activity.exhausted_steps = self.activity.exhausted_steps.saturating_add(budget);
        }
        if top_level
            && classify_false_order
            && result.is_err()
            && !self.steps_exhausted
            && !self.case_combinations_exhausted
            && self.has_structurally_false_order(goal)
        {
            return Err("the instantiated fact is structurally false");
        }
        result
    }

    /// Call actuals and data fields can name SSA values whose checked
    /// definitions fix them to literals. Only a proof of the opposite
    /// justifies falsehood, and only top-level failed goals report this detail.
    fn has_structurally_false_order(&mut self, goal: &Proposition) -> bool {
        match goal {
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
                let opposite = if matches!(goal, Proposition::LessThan(..)) {
                    Proposition::LessOrEqual(right.clone(), left.clone())
                } else {
                    Proposition::LessThan(right.clone(), left.clone())
                };
                self.closed_ref(&opposite)
                    .or_else(|| self.landed_transport(&opposite, true))
                    .is_some()
            }
            Proposition::Equal(left, right)
                if left.scalar_type() == right.scalar_type()
                    && left.scalar_type().as_integer().is_some() =>
            {
                [
                    Proposition::LessThan(left.clone(), right.clone()),
                    Proposition::LessThan(right.clone(), left.clone()),
                ]
                .into_iter()
                .any(|opposite| {
                    self.closed_ref(&opposite)
                        .or_else(|| self.landed_transport(&opposite, true))
                        .is_some()
                })
            }
            Proposition::Conjunction(parts) => parts
                .iter()
                .any(|part| self.has_structurally_false_order(part)),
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
            | Proposition::ModelSpecificWritten { .. } => false,
        }
    }

    pub(in crate::proofs::prove) fn prove_direct_subgoal(
        &mut self,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        let case_split = std::mem::replace(&mut self.case_split, false);
        let result = self.with_search_stack(|prover| prover.prove_entered(goal, false));
        self.case_split = case_split;
        result
    }

    pub(crate) fn prove_direct_only(&mut self, goal: &Proposition) -> bool {
        self.prove_direct_subgoal(goal).is_ok()
    }

    pub(crate) fn with_skip_call_counterexample(mut self) -> Self {
        self.skip_call_counterexample = true;
        self
    }

    pub(crate) fn has_reachable_scalar_model(&self) -> bool {
        self.has_scalar_counterexample(&Proposition::Falsehood)
    }

    pub(crate) fn has_speculative_scalar_counterexample(&mut self, goal: &Proposition) -> bool {
        let saved = self.speculative_step_limit;
        if saved.is_none() {
            self.speculative_step_limit = Some(SPECULATIVE_BOUND_STEP_BUDGET);
        }
        let refuted = self.has_scalar_counterexample(goal);
        self.speculative_step_limit = saved;
        refuted
    }

    fn prove_goal(&mut self, goal: &Proposition) -> Result<ProofNode, Unproven> {
        let direct = self.prove_direct(goal);
        // A disjunct can contain a negation. Proving it introduces a premise
        // whose alternatives may each contradict the facts on this path.
        let refutes_local_premise = matches!(goal, Proposition::Falsehood)
            && !self.assumptions.local.is_empty()
            && !self.refuting;
        let share_conjunction_split = matches!(goal, Proposition::Conjunction(_))
            && self.case_combinations_exhausted
            && self.conjunction_spent_combinations;
        if direct.is_ok()
            || (!self.case_split && !refutes_local_premise)
            || (!share_conjunction_split
                && !matches!(
                    goal,
                    // A split may establish an integer relation even when direct
                    // arithmetic cannot decide it over the two open operands.
                    Proposition::LessOrEqual(..)
                        | Proposition::LessThan(..)
                        | Proposition::Equal(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathEqual(..)
                        // `n == 1 or n == 2` proves `n == 1 or n == 2 or
                        // n == 3`, although no one alternative holds alone.
                        | Proposition::Disjunction(_)
                        // A premise may establish an identity in one arm and
                        // contradict the available facts in every other arm.
                        | Proposition::DeclarationIdentity(_)
                        // Owed where nothing may happen: a crash site whose
                        // machine publishes no route for its cause. It holds
                        // only where what is known is contradictory.
                        | Proposition::Falsehood
                )
                && !covered(goal, &|_| false, &|_| false))
        {
            return direct;
        }
        if share_conjunction_split {
            self.case_combinations_exhausted = false;
        }
        if !self.case_split {
            if self.refuting {
                return direct;
            }
            if let Some(proof) = self.unreachable_with_scope(goal, true) {
                return Ok(proof);
            }
            if (!self.branch || self.remaining_case_combinations > 0)
                && !self.bound_facts().all_disjunctions().is_empty()
                && self.has_scalar_counterexample(goal)
            {
                self.found_scalar_counterexample = true;
                return direct;
            }
            return self
                .split_with_scope(goal, true)
                .ok_or(if self.case_combinations_exhausted {
                    "the bounded disjunction search was exhausted"
                } else if self.steps_exhausted {
                    STEPS_EXHAUSTED
                } else {
                    direct.err().unwrap_or("no proof")
                });
        }
        let mut ran_counterexample = false;
        let mut ran_fast_counterexample = false;
        if !self.branch || self.remaining_case_combinations > 0 {
            let refuted_by_model = if !self.bound_facts().all_disjunctions().is_empty()
                || (matches!(goal, Proposition::Falsehood)
                    && self.active_cuts.is_empty()
                    && self.facts.len() >= 6)
            {
                ran_counterexample = true;
                self.has_scalar_counterexample(goal)
            } else if !matches!(goal, Proposition::Falsehood)
                && self.assumptions.local.is_empty()
                && self.active_cuts.is_empty()
            {
                // When no local branch assumption or active cut is in scope, a
                // concrete assignment verified against every original assumption
                // and axiom mathematically rules out any derivation of `goal`
                // (including `unreachable` and boolean/integer case splits).
                ran_fast_counterexample = true;
                self.has_fast_scalar_counterexample(goal)
            } else {
                false
            };
            if refuted_by_model {
                self.found_scalar_counterexample = true;
                return direct;
            }
        }
        let saved_child_ce = std::mem::replace(&mut self.child_counterexample_for_goal, false);
        if let Some(split) = self.split(goal) {
            self.child_counterexample_for_goal = saved_child_ce;
            return Ok(split);
        }
        let child_found_ce =
            std::mem::replace(&mut self.child_counterexample_for_goal, saved_child_ce);
        if child_found_ce {
            self.found_scalar_counterexample = true;
            return direct;
        }
        if !ran_counterexample
            && !ran_fast_counterexample
            && (!matches!(goal, Proposition::Falsehood) || self.facts.len() >= 6)
            && (!self.branch || self.remaining_case_combinations > 0)
            && self.has_fast_scalar_counterexample(goal)
        {
            self.found_scalar_counterexample = true;
            return direct;
        }
        let fallback = self
            .unreachable(goal)
            .or_else(|| self.split_boolean_alternatives(goal))
            .or_else(|| self.split_integer_bound(goal));
        if fallback.is_none() && share_conjunction_split {
            self.case_combinations_exhausted = true;
            self.subgoal_case_exhausted = true;
        }
        fallback.ok_or(if self.case_combinations_exhausted {
            "the bounded disjunction search was exhausted"
        } else if self.steps_exhausted {
            STEPS_EXHAUSTED
        } else {
            direct.err().unwrap_or("no proof")
        })
    }
}

/// Use the same checked mapping and evidence layout for flat and recursive bounds.
fn affine_image(
    context: &PropositionContext,
    axioms: &[Proposition],
    root: ScalarTerm,
    target: ScalarTerm,
    parts: Vec<ProofNode>,
) -> Result<ProofNode, Unproven> {
    let evidence =
        Proposition::Conjunction(parts.iter().map(|part| part.conclusion.clone()).collect());
    let witness = IntegerAffineWitness {
        root,
        target,
        definition_axioms: Vec::new(),
        literal_axioms: Vec::new(),
    };
    let form = check_integer_affine_witness(context, axioms, &witness)
        .map_err(|_| "the kernel refuses the operation's witness")?;
    let image = map_integer_affine_bound(&form, &evidence)
        .map_err(|_| "the kernel maps no bound through the operation")?;
    Ok(node(
        image,
        ProofRule::IntegerAffineBound {
            root_bound: Arc::new(node(
                evidence,
                ProofRule::ConjunctionIntroduction(parts.into_iter().map(Arc::new).collect()),
            )),
            witness: std::sync::Arc::new(witness),
        },
    ))
}

/// Reconstruct an executable arithmetic term only when its operands share the
/// existing scalar signature. Unbounded sums use mathematical bounds directly.
fn arithmetic_target(
    operation: Arithmetic,
    first: &IntegerMathTerm,
    second: &IntegerMathTerm,
) -> Result<ScalarTerm, Unproven> {
    let integer = [first, second]
        .into_iter()
        .find_map(|leaf| match leaf {
            IntegerMathTerm::MathValue { source_type, .. } => Some(*source_type),
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        })
        .ok_or("arithmetic goal with no value operand")?;
    let leaf = |leaf: &IntegerMathTerm| -> Result<ScalarTerm, Unproven> {
        match leaf {
            IntegerMathTerm::MathValue { source_type, value } if *source_type == integer => {
                Ok(ScalarTerm::value(*value, ScalarType::Integer(integer)))
            }
            IntegerMathTerm::IntegerLiteral(literal) => literal
                .as_integer_value(integer)
                .and_then(|value| ScalarTerm::integer(integer, value).ok())
                .ok_or("literal operand outside the carrier"),
            IntegerMathTerm::Embed(term)
                if matches!(
                    term.as_ref(),
                    semantic_vocabulary::scalar_integer_literal!()
                ) && term.scalar_type().as_integer() == Some(integer) =>
            {
                Ok(term.as_ref().clone())
            }
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {
                Err("operand is not a value or literal of the operation's type")
            }
        }
    };
    let (first, second) = (leaf(first)?, leaf(second)?);
    match operation {
        Arithmetic::Add => ScalarTerm::exact_integer_add(integer, first.clone(), second.clone()),
        Arithmetic::Subtract => {
            ScalarTerm::exact_integer_subtract(integer, first.clone(), second.clone())
        }
        Arithmetic::Multiply => {
            ScalarTerm::exact_integer_multiply(integer, first.clone(), second.clone())
        }
    }
    .map_err(|_| "operation term")
}

#[cfg(test)]
mod search_budget_tests {
    use super::*;

    #[test]
    fn each_machine_gets_its_own_search_allowance_and_the_products_policy() {
        use crate::obligations::machine_batch;
        use arena::IdTable;
        use terminal_check_tables::MachineTables;
        use worker_budget::ExecutionBudget;

        let goal = Proposition::Conjunction(vec![Proposition::Truth; EXHAUSTED_SCOPE_STEP_BUDGET]);
        let mode = crate::AutomaticDischargeMode::FloorOnly;
        let results = [1, 3].map(|workers| {
            ExecutionBudget::with_workers(workers).unwrap().run(|| {
                let mut tables = IdTable::default();
                let first = tables.push(MachineTables::default());
                let second = tables.push(MachineTables::default());
                let mut activity = ProofSearchActivity::with_mode(mode);
                activity.set_index_expansion_terms(7);
                let context = PropositionContext::default();
                let verdicts =
                    machine_batch::check(&mut tables, &mut activity, |id, tables, local| {
                        if id == first {
                            // An earlier machine used up its allowance for difficult goals.
                            local.exhausted_steps = EXHAUSTED_SCOPE_ALLOWANCE;
                            return Ok(None);
                        }
                        let mut prover = Prover::new(&context, &[], &[], &tables.values, local);
                        let proved = prover.prove(&goal).is_ok();
                        let rejects_falsehood = prover.prove(&Proposition::Falsehood).is_err();
                        Ok(Some((
                            proved,
                            rejects_falsehood,
                            local.mode(),
                            local.index_expansion_terms(),
                        )))
                    })
                    .unwrap();
                verdicts.get(second).copied().flatten().unwrap()
            })
        });
        assert_eq!(results, [(true, true, mode, 7); 2]);
    }

    #[test]
    fn reduced_search_budget_stays_constant_across_continuations() {
        let mut activity = ProofSearchActivity::default();
        assert!(activity.has_constant_search_budget());

        // First exhausted goal transitions from full budget to reduced budget.
        activity.set_index_expansion_terms(7);
        let mut first = activity.continuation();
        assert_eq!(first.index_expansion_terms(), 7);
        first.exhausted_steps = EXHAUSTED_SCOPE_ALLOWANCE;
        assert!(activity.finish_continuation(first));
        assert!(activity.has_constant_search_budget());

        // Further exhausted goals keep the same reduced per-goal budget, so
        // parallel batches do not need to re-run their tail.
        let mut second = activity.continuation();
        second.exhausted_steps = second
            .exhausted_steps
            .saturating_add(EXHAUSTED_SCOPE_STEP_BUDGET);
        assert!(!activity.finish_continuation(second));
        assert!(activity.has_constant_search_budget());
    }
}

#[cfg(test)]
mod candidate_map_dirty_reset_tests {
    use super::*;

    #[test]
    fn candidate_map_clear_resets_dirty_slots_and_preserves_capacity() {
        let mut map: CandidateMap<u32, u32> = CandidateMap::default();
        for key in 0..80u32 {
            assert_eq!(map.insert(key, key * 10), None);
        }
        // Replacing existing keys must not duplicate dirty positions.
        for key in (0..40u32).step_by(2) {
            assert_eq!(map.insert(key, key * 20), Some(key * 10));
        }
        assert_eq!(map.dirty_slots.len(), 80);
        let warm_slot_len = map.slots.len();
        assert!(warm_slot_len >= 128);

        map.clear();
        assert!(map.is_empty());
        assert_eq!(map.len, 0);
        assert!(map.dirty_slots.is_empty());
        assert_eq!(map.slots.len(), warm_slot_len);
        assert!(
            map.slots
                .iter()
                .all(|slot| matches!(slot, CandidateSlot::Empty))
        );
        for key in 0..80u32 {
            assert_eq!(map.get(&key), None);
        }

        // Reusing the warm map touches only 1 dirty slot and clears cleanly.
        assert_eq!(map.insert(7, 70), None);
        assert_eq!(map.get(&7), Some(&70));
        assert_eq!(map.dirty_slots.len(), 1);
        map.clear();
        assert_eq!(map.get(&7), None);
        assert!(
            map.slots
                .iter()
                .all(|slot| matches!(slot, CandidateSlot::Empty))
        );
    }
}

#[cfg(test)]
#[test]
fn dense_failure_removal_and_reset_are_mode_and_scope_local() {
    let mut keys = terminal_check_tables::MachinePropositions::default();
    let first = keys.intern_ref(&Proposition::Truth);
    let second = keys.intern_ref(&Proposition::Falsehood);
    let mut table = FailedGoals::default();
    for mode in 0..8 {
        table.insert(first, mode, "cycle", 1 << mode);
        table.insert(second, mode, "other premise", 0);
    }
    let capacity = table.positions.capacity();
    for mode in 0..8 {
        table.remove(first, mode);
        assert_eq!(table.get(first, usize::from(mode)), None);
        assert_eq!(
            table.get(second, usize::from(mode)),
            Some(("other premise", 0))
        );
        table.insert(first, mode, "scoped", 2);
        assert_eq!(table.get(first, usize::from(mode)), Some(("scoped", 2)));
    }
    table.clear();
    assert_eq!(table.positions.capacity(), capacity);
    for mode in 0..8 {
        assert_eq!(table.get(first, mode), None);
        assert_eq!(table.get(second, mode), None);
    }
}

#[test]
fn recycled_sibling_provers_isolate_facts_and_bounds() {
    let mut activity = ProofSearchActivity::default();
    let values: &[ScalarType] = &[];
    let context = PropositionContext::from_value_types([]).unwrap();
    let first = [Proposition::Falsehood, Proposition::Truth];
    let second = [Proposition::Truth];
    let (facts, slots, bounds) = {
        let mut prover = Prover::new(&context, &first, &[], values, &mut activity);
        assert_eq!(prover.exact_facts.falsehood_fact(), Some(0));
        let pointers = (
            prover.facts.as_ptr().cast::<()>(),
            prover.exact_facts.positions.as_ptr(),
            prover.bound_facts().non_axiom_facts().as_ptr(),
        );
        prover.recycle_scratch();
        pointers
    };
    let prover = Prover::new(&context, &second, &[], values, &mut activity);
    assert_eq!(prover.facts.as_ptr().cast::<()>(), facts);
    assert_eq!(prover.exact_facts.positions.as_ptr(), slots);
    assert_eq!(prover.bound_facts().non_axiom_facts().as_ptr(), bounds);
    assert_eq!(prover.bound_facts().non_axiom_facts(), &[0]);
    assert_eq!(prover.exact_facts.falsehood_fact(), None);
    assert!(
        !prover
            .exact_facts
            .contains_without_accounting(&prover.facts, &Proposition::Falsehood)
    );
}
