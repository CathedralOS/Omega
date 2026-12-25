// Equality transport and premise normalization at one program point, shared by
// proof search and private-input description. A taken Boolean comparison can
// expose another Boolean's value, including a join parameter: `(b == true) ==
// true` establishes `b == true` before a predicate about `b` crosses a call.
//
// `Known::prepare` flattens assumptions and semantic axioms in postorder,
// discharges implications whose premises are already known or hold by
// reflexivity or closed constant evaluation, and builds an acyclic `definitions`
// table (at most one definition per value, with operation definitions taking
// precedence over branch literals) so equality transport always terminates. A
// worklist (`normalize`) then applies `check_value_equality_denotation` and
// uses sparse per-value user lists (`ValueRows`) to revisit only affected
// predicates whenever a derived literal or integer alias appears. Every `Fact`
// keeps its `Origin` and caches its materialized `Arc<ProofNode>` in a
// `ProofCell` (inline for ordinary contexts, promoted to a shared `Arc` slab on
// branch splits) so proof reconstruction stays linear even across diamond
// transport chains.
//
// Submodules split the supporting storage: `value_rows` bounds per-context
// tables to the active `ValueFamily`, and `normalization` caches parent-branch
// simplified premises so child case splits reuse unchanged derivations.

// Scope boundary: this module computes no new domain, authority, or assumption.
// Every derived fact carries its exact transport or elimination recipe, and
// final obligation discharge still verifies the reconstructed proof with the
// proof kernel.

mod normalization;
mod value_rows;
pub(crate) use normalization::{BranchPreparation, NormalizedPremises};
use std::collections::VecDeque;
use std::sync::{Arc, OnceLock};
pub(crate) use value_rows::{ValueFamily, ValueRows};

use arena::IdTable;
use proof_admission::{ProofNode, ProofRule, check_value_equality_denotation};
use semantic_vocabulary::{
    IntegerMathTerm, Proposition, PropositionContext, ScalarApplicationId, ScalarTerm, ScalarType,
    ValueId,
};
use terminal_check_tables::values::{ValueOrigin, ValueRow};
use terminal_psi::PrimitiveJudgment;

/// Declaration terms have logical inputs even when they have no executable
/// producer. The prover borrows their types from the owner supplying them.
#[derive(Clone, Copy)]
pub(crate) enum ProofValues<'a> {
    Machine(&'a terminal_check_tables::MachineValues),
    Rows(&'a IdTable<ValueId, ValueRow>),
    ScalarTypes(&'a [ScalarType]),
    #[cfg(test)]
    Range {
        start: u64,
        count: usize,
    },
}

impl ProofValues<'_> {
    #[inline]
    pub(crate) fn count(self) -> usize {
        match self {
            Self::Machine(values) => values.len(),
            Self::Rows(values) => values.len(),
            Self::ScalarTypes(types) => types.len(),
            #[cfg(test)]
            Self::Range { count, .. } => count,
        }
    }

    #[inline]
    pub(crate) fn identity(self, position: usize) -> Option<ValueId> {
        match self {
            Self::Machine(values) => values.identity_at(position),
            Self::Rows(values) => values.identity_at(position),
            Self::ScalarTypes(types) => {
                types.get(position)?;
                ValueId::new(position as u64 + 1)
            }
            #[cfg(test)]
            Self::Range { start, count } => (position < count)
                .then(|| ValueId::new(start + position as u64))
                .flatten(),
        }
    }

    #[inline]
    pub(crate) fn scalar_type(self, value: ValueId) -> Option<ScalarType> {
        match self {
            Self::Machine(values) => values.get(value).map(|row| row.scalar_type),
            Self::Rows(values) => values.get(value).map(|row| row.scalar_type),
            Self::ScalarTypes(types) => usize::try_from(value.get().checked_sub(1)?)
                .ok()
                .and_then(|index| types.get(index))
                .copied(),
            #[cfg(test)]
            Self::Range { .. } => None,
        }
    }

    #[inline]
    pub(crate) fn is_scalar_input(self, value: ValueId) -> bool {
        let row = match self {
            Self::Machine(values) => values.get(value),
            Self::Rows(values) => values.get(value),
            Self::ScalarTypes(_) => return false,
            #[cfg(test)]
            Self::Range { .. } => return false,
        };
        row.is_some_and(|row| {
            row.rigid.is_none() && matches!(row.origin, ValueOrigin::MachineParameter { .. })
        })
    }

    // Declaration-only values have no storage origin.
    #[inline]
    pub(crate) fn is_storage_content(self, value: ValueId) -> bool {
        let row = match self {
            Self::Machine(values) => values.get(value),
            Self::Rows(values) => values.get(value),
            Self::ScalarTypes(_) => return false,
            #[cfg(test)]
            Self::Range { .. } => return false,
        };
        row.is_some_and(|row| row.origin.is_storage_observation())
    }

    #[inline]
    pub(crate) fn is_block_parameter(self, value: ValueId) -> bool {
        let row = match self {
            Self::Machine(values) => values.get(value),
            Self::Rows(values) => values.get(value),
            Self::ScalarTypes(_) => return false,
            #[cfg(test)]
            Self::Range { .. } => return false,
        };
        row.is_some_and(|row| matches!(row.origin, ValueOrigin::BlockParameter { .. }))
    }

    // Declaration-only values have no incoming storage.
    #[inline]
    pub(crate) fn is_entry_storage_content(self, value: ValueId) -> bool {
        let row = match self {
            Self::Machine(values) => values.get(value),
            Self::Rows(values) => values.get(value),
            Self::ScalarTypes(_) => return false,
            #[cfg(test)]
            Self::Range { .. } => return false,
        };
        row.is_some_and(|row| {
            matches!(
                row.origin,
                ValueOrigin::StorageContent { after: None, .. }
                    | ValueOrigin::StorageCase { after: None, .. }
            )
        })
    }
}

impl<'a> From<&'a terminal_check_tables::MachineValues> for ProofValues<'a> {
    #[inline]
    fn from(values: &'a terminal_check_tables::MachineValues) -> Self {
        Self::Machine(values)
    }
}

impl<'a> From<&'a IdTable<ValueId, ValueRow>> for ProofValues<'a> {
    #[inline]
    fn from(values: &'a IdTable<ValueId, ValueRow>) -> Self {
        Self::Rows(values)
    }
}

impl<'a> From<&'a [ScalarType]> for ProofValues<'a> {
    #[inline]
    fn from(types: &'a [ScalarType]) -> Self {
        Self::ScalarTypes(types)
    }
}

#[cfg(test)]
mod tests;

/// A recipe for an ordinary proof evidence, owned by this preparation only.
/// Equations and derived facts cite fact positions instead of copying trees.
#[derive(Clone, Debug)]
enum Origin {
    Assumption(usize),
    SemanticAxiom(usize),
    PendingConjunct,
    Conjunction {
        parent: usize,
        conjunct: usize,
    },
    IntegerEquality {
        premise: usize,
    },
    TypedIntegerIdentity {
        premise: usize,
    },
    EqualitySymmetry {
        premise: usize,
    },
    ImplicationElimination {
        implication: usize,
        premise: usize,
    },
    /// Equalities of a term with itself, which hold by reflexivity alone.
    Reflexivity,
    /// A closed constant premise proved directly by primitive kernel rules.
    Closed(Arc<ProofNode>),
    Transport {
        premise: usize,
        equalities: Vec<usize>,
    },
}

/// Proof-node cell for a `Fact`: stays inline for ordinary non-splitting
/// provers (zero heap allocation) and promotes in one shared slab when a
/// prover forks split branches so sibling arms share identical `Arc<ProofNode>`
/// pointers.
#[derive(Debug)]
pub(super) enum ProofCell {
    Inline(OnceLock<Arc<ProofNode>>),
    Shared {
        table: Arc<[OnceLock<Arc<ProofNode>>]>,
        slot: usize,
    },
}

impl ProofCell {
    pub(super) fn new() -> Self {
        Self::Inline(OnceLock::new())
    }

    fn lock(&self) -> &OnceLock<Arc<ProofNode>> {
        match self {
            Self::Inline(cell) => cell,
            Self::Shared { table, slot } => &table[*slot],
        }
    }

    fn clone_shared(&self) -> Option<Self> {
        match self {
            Self::Inline(_) => None,
            Self::Shared { table, slot } => Some(Self::Shared {
                table: Arc::clone(table),
                slot: *slot,
            }),
        }
    }

    fn shares_with(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Shared {
                    table: left,
                    slot: left_slot,
                },
                Self::Shared {
                    table: right,
                    slot: right_slot,
                },
            ) => left_slot == right_slot && Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

/// One hypothesis or conjunct, with enough origin to reconstruct its proof.
/// Borrowed input proposition or reference-counted derived proposition.
/// Keeping derived propositions behind `Arc` shrinks `Fact` and lets child
/// case-split branches inherit normalized disjunctions without deep cloning.
#[derive(Clone, Debug)]
enum FactProp<'source> {
    Borrowed(&'source Proposition),
    Shared(Arc<Proposition>),
}

impl FactProp<'_> {
    #[inline]
    fn as_ref(&self) -> &Proposition {
        match self {
            Self::Borrowed(proposition) => proposition,
            Self::Shared(proposition) => proposition,
        }
    }
}

#[derive(Debug)]
pub(crate) struct Fact<'source> {
    proposition: FactProp<'source>,
    origin: Origin,
    /// Conjuncts, derived transport chains, and inherited branch facts share
    /// one `OnceLock<Arc<ProofNode>>` slot so proof materialization stays linear.
    proof_cell: ProofCell,
    /// The index of a whole semantic axiom, cited by definition-bound rules.
    pub(crate) axiom: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DisjunctionOrigin {
    Assumption { index: usize, conjuncts: Vec<usize> },
    SemanticAxiom { index: usize, conjuncts: Vec<usize> },
}

/// Work owned by one fact-tree construction, never shared implicitly.
#[derive(Debug, Default)]
pub(crate) struct FactProofWork {
    #[cfg(test)]
    pub(crate) nodes: usize,
}

impl FactProofWork {
    fn record_node(&mut self) {
        #[cfg(test)]
        {
            self.nodes = self.nodes.saturating_add(1);
        }
    }
}

impl Fact<'_> {
    #[inline]
    pub(crate) fn proposition(&self) -> &Proposition {
        self.proposition.as_ref()
    }

    pub(super) fn shared_proposition(&self) -> Arc<Proposition> {
        match &self.proposition {
            FactProp::Shared(proposition) => Arc::clone(proposition),
            FactProp::Borrowed(proposition) => Arc::new((*proposition).clone()),
        }
    }

    pub(crate) fn share_proof_cells(facts: &mut [Fact<'_>]) {
        let inline_count = facts
            .iter()
            .filter(|fact| matches!(fact.proof_cell, ProofCell::Inline(_)))
            .count();
        if inline_count == 0 {
            return;
        }
        let mut cells: Vec<OnceLock<Arc<ProofNode>>> = Vec::with_capacity(inline_count);
        for fact in facts.iter() {
            if let ProofCell::Inline(existing) = &fact.proof_cell {
                let next = OnceLock::new();
                if let Some(proof) = existing.get() {
                    let _ = next.set(Arc::clone(proof));
                }
                cells.push(next);
            }
        }
        let table: Arc<[OnceLock<Arc<ProofNode>>]> = Arc::from(cells);
        let mut slot = 0usize;
        for fact in facts.iter_mut() {
            if matches!(fact.proof_cell, ProofCell::Inline(_)) {
                fact.proof_cell = ProofCell::Shared {
                    table: Arc::clone(&table),
                    slot,
                };
                slot += 1;
            }
        }
    }

    pub(super) fn share_proof_cell_with(&mut self, parent: &Fact<'_>) {
        if let Some(shared) = parent.proof_cell.clone_shared() {
            self.proof_cell = shared;
        }
    }

    pub(super) fn shares_proof_cell_with(&self, parent: &Fact<'_>) -> bool {
        self.proof_cell.shares_with(&parent.proof_cell)
    }

    /// The same premise can have several transported disjunctions. A branch
    /// already selects one alternative of that premise, regardless of its
    /// current value names. Authored sibling conjuncts remain separate cuts.
    pub(crate) fn disjunction_origin(&self, facts: &[Fact]) -> Option<DisjunctionOrigin> {
        let mut selected = self;
        let mut conjuncts = Vec::new();
        let mut crossed_conjunction = false;
        for _ in 0..=facts.len() {
            match &selected.origin {
                Origin::Assumption(index) => {
                    conjuncts.reverse();
                    return Some(DisjunctionOrigin::Assumption {
                        index: *index,
                        conjuncts,
                    });
                }
                Origin::SemanticAxiom(index) => {
                    conjuncts.reverse();
                    return Some(DisjunctionOrigin::SemanticAxiom {
                        index: *index,
                        conjuncts,
                    });
                }
                Origin::Conjunction { parent, conjunct } => {
                    conjuncts.push(*conjunct);
                    crossed_conjunction = true;
                    selected = facts.get(*parent)?;
                }
                Origin::Transport { premise, .. } => {
                    let original = facts.get(*premise)?;
                    // Denotation sorts and flattens conjunctions. A child of
                    // the transformed conjunction has no authored ordinal.
                    if crossed_conjunction
                        || !matches!(selected.proposition(), Proposition::Disjunction(_))
                        || !matches!(original.proposition(), Proposition::Disjunction(_))
                    {
                        return None;
                    }
                    selected = original;
                }
                Origin::PendingConjunct
                | Origin::IntegerEquality { .. }
                | Origin::TypedIntegerIdentity { .. }
                | Origin::EqualitySymmetry { .. }
                | Origin::ImplicationElimination { .. }
                | Origin::Reflexivity
                | Origin::Closed(_) => return None,
            }
        }
        None
    }

    /// Whether this fact originates from an assumption at or after `start`
    /// (for example, a local premise introduced after `assumptions.original`).
    pub(crate) fn derives_from_assumption_at_or_after(&self, facts: &[Fact], start: usize) -> bool {
        let mut selected = self;
        for _ in 0..=facts.len() {
            match &selected.origin {
                Origin::Assumption(index) => return *index >= start,
                Origin::Conjunction { parent, .. } => {
                    let Some(parent) = facts.get(*parent) else {
                        return false;
                    };
                    selected = parent;
                }
                Origin::IntegerEquality { premise }
                | Origin::TypedIntegerIdentity { premise }
                | Origin::EqualitySymmetry { premise }
                | Origin::Transport { premise, .. } => {
                    let Some(parent) = facts.get(*premise) else {
                        return false;
                    };
                    selected = parent;
                }
                Origin::ImplicationElimination {
                    implication,
                    premise,
                } => {
                    return facts.get(*implication).is_some_and(|parent| {
                        parent.derives_from_assumption_at_or_after(facts, start)
                    }) || facts.get(*premise).is_some_and(|parent| {
                        parent.derives_from_assumption_at_or_after(facts, start)
                    });
                }
                Origin::SemanticAxiom(_)
                | Origin::PendingConjunct
                | Origin::Reflexivity
                | Origin::Closed(_) => {
                    return false;
                }
            }
        }
        false
    }

    /// Expand a selected derivation. Shared conjunction and transport origins
    /// reuse one cached `Arc<ProofNode>` per fact so chains stay linear.
    pub(crate) fn proof(&self, facts: &[Fact]) -> ProofNode {
        self.proof_arc(facts).as_ref().clone()
    }

    pub(crate) fn proof_arc(&self, facts: &[Fact]) -> Arc<ProofNode> {
        self.proof_arc_with_work(facts, &mut FactProofWork::default())
    }

    pub(crate) fn proof_arc_with_work(
        &self,
        facts: &[Fact],
        work: &mut FactProofWork,
    ) -> Arc<ProofNode> {
        self.proof_cell
            .lock()
            .get_or_init(|| Arc::new(self.proof_with_work(facts, work)))
            .clone()
    }

    pub(crate) fn proof_with_work(&self, facts: &[Fact], work: &mut FactProofWork) -> ProofNode {
        let rule = match &self.origin {
            Origin::Assumption(index) => ProofRule::Assumption { index: *index },
            Origin::SemanticAxiom(index) => ProofRule::SemanticAxiom { index: *index },
            Origin::PendingConjunct => {
                unreachable!("conjunction construction is complete before proof selection")
            }
            Origin::Conjunction { parent, conjunct } => ProofRule::ConjunctionElimination {
                conjunction: facts[*parent].proof_arc_with_work(facts, work),
                conjunct: *conjunct,
            },
            Origin::TypedIntegerIdentity { premise } => {
                let identity = &facts[*premise];
                let Proposition::DeclarationIdentity(clause) = identity.proposition() else {
                    unreachable!("the derived equality cites its typed identity");
                };
                let comparison = clause
                    .true_integer_comparison()
                    .expect("checked integer identity");
                work.record_node();
                ProofRule::PredicateDenotation {
                    premise: Arc::new(ProofNode {
                        conclusion: comparison,
                        rule: ProofRule::PredicateDenotation {
                            premise: identity.proof_arc_with_work(facts, work),
                        },
                    }),
                }
            }
            Origin::IntegerEquality { premise } => {
                let Proposition::Equal(_, right) = facts[*premise].proposition() else {
                    unreachable!("integer equality originates in a scalar equality");
                };
                work.record_node();
                ProofRule::EqualityTransitivity {
                    left_equals_middle: facts[*premise].proof_arc_with_work(facts, work),
                    middle_equals_right: Arc::new(ProofNode {
                        conclusion: Proposition::Equal(right.clone(), right.clone()),
                        rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                    }),
                }
            }
            Origin::EqualitySymmetry { premise } => ProofRule::EqualitySymmetry {
                equality: facts[*premise].proof_arc_with_work(facts, work),
            },
            Origin::Reflexivity => {
                let reflexive = ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality);
                match self.proposition() {
                    Proposition::Conjunction(parts) => ProofRule::ConjunctionIntroduction(
                        parts
                            .iter()
                            .map(|part| {
                                work.record_node();
                                Arc::new(ProofNode {
                                    conclusion: part.clone(),
                                    rule: reflexive.clone(),
                                })
                            })
                            .collect(),
                    ),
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
                    | Proposition::ModelSpecificWritten { .. } => reflexive,
                }
            }
            Origin::Closed(proof) => {
                work.record_node();
                return proof.as_ref().clone();
            }
            Origin::ImplicationElimination {
                implication,
                premise,
            } => ProofRule::ImplicationElimination {
                implication: facts[*implication].proof_arc_with_work(facts, work),
                premise: facts[*premise].proof_arc_with_work(facts, work),
            },
            Origin::Transport {
                premise,
                equalities,
            } => ProofRule::ValueEqualityTransport {
                premise: facts[*premise].proof_arc_with_work(facts, work),
                equalities: equalities
                    .iter()
                    .map(|&index| facts[index].proof_arc_with_work(facts, work))
                    .collect(),
            },
        };
        work.record_node();
        ProofNode {
            conclusion: self.proposition().clone(),
            rule,
        }
    }
}

#[derive(Debug)]
pub(crate) struct Known<'source> {
    #[cfg(test)]
    pub(crate) normalization_checks: usize,
    pub(crate) facts: Vec<Fact<'source>>,
    /// Fact positions, in the original selected equation order.
    pub(crate) equations: Vec<usize>,
    /// The first checked definition of each value, retained from normalization
    /// so proof transport selects the same reachable equation family.
    pub(crate) definitions: ValueRows<Option<usize>>,
    /// `equations` followed by each compound integer equality an arrival
    /// supplied for a value nothing above defines, with `definitions`
    /// extended to cite them. Normalization never substitutes these: they
    /// stay premises for bound search. A goal the definitions alone cannot
    /// transport may still cite one, as `length == count - 0` from a match
    /// arm that read its window's length. Empty when there is none.
    pub(crate) arrival_equations: Vec<usize>,
    pub(crate) arrival_definitions: ValueRows<Option<usize>>,
    /// Keep the equation index built by normalization for this same proof context.
    pub(crate) transport: TransportInputs,
}

/// One context's reusable equation traversal. Queries clear only the preceding
/// reachable family, rather than allocating and zeroing the full roster again.
#[derive(Debug, Default)]
pub(crate) struct TransportInputs {
    used: Vec<bool>, // Per-equation visited flags; only indices drained from `selected` are reset between queries.
    pub(crate) selected: Vec<usize>, // Sorted indices into `equations` transitively referenced by the current proposition.
    pub(crate) matched: bool, // False when no equation matched and index `0` was pushed only to satisfy the transport rule.
    pending: Vec<usize>, // DFS worklist of equation indices whose RHS terms still need scanning.
    applications: Vec<(ScalarApplicationId, ScalarType, usize)>, // Sorted `(app, type) -> equation index` cache.
    indexed_equations: usize, // High-water prefix of `equations` already scanned into `applications`.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DefinitionSubject {
    Value(ValueId),
    Application(ScalarApplicationId, ScalarType),
}

impl DefinitionSubject {
    fn of(term: &ScalarTerm) -> Option<Self> {
        match *term {
            ScalarTerm::Value { id, .. } => Some(Self::Value(id)),
            ScalarTerm::Application {
                application,
                scalar_type,
            } => Some(Self::Application(application, scalar_type)),
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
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
}

impl TransportInputs {
    pub(crate) fn new(equations: usize) -> Self {
        Self {
            used: vec![false; equations],
            selected: Vec::new(),
            matched: false,
            pending: Vec::new(),
            applications: Vec::new(),
            indexed_equations: 0,
        }
    }
}

fn needs_closed_normalization(proposition: &Proposition) -> bool {
    let is_int_lit =
        |term: &ScalarTerm| matches!(term, semantic_vocabulary::scalar_integer_literal!());
    match proposition {
        Proposition::Equal(left, right) => {
            left.scalar_type() == ScalarType::Boolean
                || left > right
                || (is_int_lit(left) && is_int_lit(right))
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            is_int_lit(left) && is_int_lit(right)
        }
        Proposition::DeclarationIdentity(_) => true,
        Proposition::Conjunction(children) => {
            children.len() < 2
                || children.iter().any(|child| {
                    matches!(
                        child,
                        Proposition::Truth | Proposition::Falsehood | Proposition::Conjunction(_)
                    ) || needs_closed_normalization(child)
                })
                || children.windows(2).any(|pair| pair[0] >= pair[1])
        }
        Proposition::Disjunction(children) => {
            children.len() < 2
                || children.iter().any(|child| {
                    matches!(
                        child,
                        Proposition::Truth | Proposition::Falsehood | Proposition::Disjunction(_)
                    ) || needs_closed_normalization(child)
                })
                || children.windows(2).any(|pair| pair[0] >= pair[1])
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            (matches!(**conclusion, Proposition::Falsehood)
                && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. }))
                || needs_closed_normalization(premise)
                || needs_closed_normalization(conclusion)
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
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

/// Whether `proposition` equates each term with itself and states nothing
/// else, so the kernel's reflexivity judgment proves it with no premise.
fn holds_by_reflexivity(proposition: &Proposition) -> bool {
    let reflexive = |proposition: &Proposition| match proposition {
        Proposition::Equal(left, right) => left == right,
        Proposition::IntegerMathEqual(left, right) => left == right,
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => false,
    };
    match proposition {
        Proposition::Conjunction(parts) => !parts.is_empty() && parts.iter().all(reflexive),
        proposition @ Proposition::Truth
        | proposition @ Proposition::Falsehood
        | proposition @ Proposition::Atom(_)
        | proposition @ Proposition::CpuSupports(_)
        | proposition @ Proposition::Equal(..)
        | proposition @ Proposition::LessThan(..)
        | proposition @ Proposition::LessOrEqual(..)
        | proposition @ Proposition::IntegerMathEqual(..)
        | proposition @ Proposition::IntegerMathLessThan(..)
        | proposition @ Proposition::IntegerMathLessOrEqual(..)
        | proposition @ Proposition::IeeeFloatComparison { .. }
        | proposition @ Proposition::ScalarIeeeFloatComparison { .. }
        | proposition @ Proposition::StructuralCaseMembership { .. }
        | proposition @ Proposition::Disjunction(_)
        | proposition @ Proposition::Implication { .. }
        | proposition @ Proposition::ContentConservation(_)
        | proposition @ Proposition::FloatIntegerConversion(_)
        | proposition @ Proposition::IeeeFloatIntegerExact { .. }
        | proposition @ Proposition::IntegerIeeeFloatExact { .. }
        | proposition @ Proposition::DeclarationIdentity(_)
        | proposition @ Proposition::IsMere(_)
        | proposition @ Proposition::Squash(_)
        | proposition @ Proposition::Boxed(_)
        | proposition @ Proposition::Universal { .. }
        | proposition @ Proposition::PortWritten { .. }
        | proposition @ Proposition::ModelSpecificWritten { .. } => reflexive(proposition),
    }
}

/// Proves a closed constant premise (such as `10u32 < 25u32` or `25u32 < 0u32 || 0u32 < 25u32`
/// after `ValueEqualityTransport` substitutes a call argument) directly with kernel-checked
/// primitive rules so guarded postconditions flatten into usable equations and bounds.
fn prove_closed_premise(
    context: &PropositionContext,
    proposition: &Proposition,
) -> Option<ProofNode> {
    match proposition {
        Proposition::Truth => Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        }),
        Proposition::Conjunction(parts) => {
            let mut proofs = Vec::with_capacity(parts.len());
            for part in parts {
                proofs.push(Arc::new(prove_closed_premise(context, part)?));
            }
            Some(ProofNode {
                conclusion: proposition.clone(),
                rule: ProofRule::ConjunctionIntroduction(proofs),
            })
        }
        Proposition::Disjunction(parts) => {
            for (index, part) in parts.iter().enumerate() {
                if let Some(proof) = prove_closed_premise(context, part) {
                    return Some(ProofNode {
                        conclusion: proposition.clone(),
                        rule: ProofRule::DisjunctionIntroduction {
                            disjunct: Arc::new(proof),
                            index,
                        },
                    });
                }
            }
            None
        }
        Proposition::Equal(left, right) if left == right => Some(ProofNode {
            conclusion: proposition.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
        }),
        Proposition::IntegerMathEqual(left, right) if left == right => Some(ProofNode {
            conclusion: proposition.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
        }),
        Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::Implication { .. } => {
            let mut has_free_value = false;
            proposition.visit_value_ids(|_| has_free_value = true);
            if has_free_value {
                return None;
            }
            proof_admission::decide_primitive(
                context,
                proposition,
                PrimitiveJudgment::ClosedIntegerRelation,
            )
            .ok()
            .map(|()| ProofNode {
                conclusion: proposition.clone(),
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            })
        }
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

/// Premise rows borrow the input tree. A transport result has a shorter lifetime
/// and supplies owned propositions for its new derivation.
fn flatten<'input, 'source>(
    proposition: &'input Proposition,
    retain: impl Fn(&'input Proposition) -> FactProp<'source> + Copy,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    let first = conjuncts.len();
    if let Proposition::Conjunction(parts) = proposition {
        for part in parts {
            let child = flatten(
                part,
                retain,
                Origin::PendingConjunct,
                None,
                facts,
                conjuncts,
            );
            conjuncts.push(child);
        }
    }
    let parent = facts.len();
    facts.push(Fact {
        proof_cell: ProofCell::new(),
        proposition: retain(proposition),
        origin,
        axiom,
    });
    // Keep the original children-before-parent search order. Parent references
    // point forward until this batch completes; no consumer sees pending
    // origins. One scratch stack serves all conjunctions, including nesting.
    for (conjunct, child) in conjuncts.drain(first..).enumerate() {
        facts[child].origin = Origin::Conjunction { parent, conjunct };
    }
    parent
}

/// Move an already-owned proposition into `facts` without deep-cloning
/// non-conjunction results (such as normalized disjunctions or implications).
fn flatten_owned<'source>(
    proposition: Proposition,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    flatten_shared(Arc::new(proposition), origin, axiom, facts, conjuncts)
}

/// Push a shared derived proposition into `facts` without deep-cloning
/// non-conjunction results (such as inherited normalized disjunctions).
fn flatten_shared<'source>(
    proposition: Arc<Proposition>,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    if !matches!(proposition.as_ref(), Proposition::Conjunction(_)) {
        let parent = facts.len();
        facts.push(Fact {
            proof_cell: ProofCell::new(),
            proposition: FactProp::Shared(proposition),
            origin,
            axiom,
        });
        return parent;
    }
    let first = conjuncts.len();
    if let Proposition::Conjunction(parts) = proposition.as_ref() {
        for part in parts {
            let child = flatten(
                part,
                |derived| FactProp::Shared(Arc::new(derived.clone())),
                Origin::PendingConjunct,
                None,
                facts,
                conjuncts,
            );
            conjuncts.push(child);
        }
    }
    let parent = facts.len();
    facts.push(Fact {
        proof_cell: ProofCell::new(),
        proposition: FactProp::Shared(proposition),
        origin,
        axiom,
    });
    for (conjunct, child) in conjuncts.drain(first..).enumerate() {
        facts[child].origin = Origin::Conjunction { parent, conjunct };
    }
    parent
}

/// Integer equality and equality of its embeddings have the same meaning.
/// Reuse the kernel's existing equality composition/normalization rule rather
/// than treating a callee's value equality as a new definition or assumption.
fn integer_equality(proposition: &Proposition) -> Option<Proposition> {
    let Proposition::Equal(left, right) = proposition else {
        return None;
    };
    for operand in [left, right] {
        let integer = operand.scalar_type().as_integer()?;
        if !integer.is_computational() {
            return None;
        }
    }
    let mut first = IntegerMathTerm::embed(left.clone())?;
    let mut second = IntegerMathTerm::embed(right.clone())?;
    if first > second {
        std::mem::swap(&mut first, &mut second);
    }
    Some(Proposition::IntegerMathEqual(first, second))
}

pub(crate) fn is_branch_fact(proposition: &Proposition) -> bool {
    matches!(
        proposition,
        Proposition::Equal(
            ScalarTerm::Value {
                scalar_type: ScalarType::Boolean,
                ..
            },
            ScalarTerm::Boolean(_),
        )
    )
}

const EMPTY_FACT_INDEX: u32 = u32::MAX;
const MAX_KNOWN_SCRATCH_CAPACITY: usize = 4096;

#[derive(Clone, Copy)]
struct FactHashSlot {
    hash: u64,
    index: u32,
}

const EMPTY_FACT_SLOT: FactHashSlot = FactHashSlot {
    hash: 0,
    index: EMPTY_FACT_INDEX,
};
const _: () = assert!(std::mem::size_of::<FactHashSlot>() == 16);

#[derive(Default)]
struct KnownScratch {
    conjuncts: Vec<usize>,
    pending_implications: Vec<usize>,
    discharged_implications: Vec<bool>,
    next_pending: Vec<usize>,
    new_implications: Vec<usize>,
    fact_hash_slots: Vec<FactHashSlot>,
    fact_hash_dirty: Vec<u32>,
    queued: Vec<bool>,
    pending_queue: VecDeque<usize>,
    user_nodes: Vec<(u32, u32)>,
    user_drain: Vec<usize>,
    undefined_ids: Vec<ValueId>,
    deferred_storage_aliases: Vec<usize>,
    application_equations: Vec<usize>,
    selected_applications: Vec<(DefinitionSubject, usize)>,
    bool_states: Vec<(ValueId, u8)>,
    inactive_implications: Vec<bool>,
    fast_eq_map: Vec<Option<usize>>,
    fast_child_equations: Vec<usize>,
}

impl KnownScratch {
    fn acquire() -> Self {
        KNOWN_SCRATCH.with(|cell| {
            cell.try_borrow_mut()
                .map(|mut slot| std::mem::take(&mut *slot))
                .unwrap_or_default()
        })
    }

    fn release(mut self) {
        if self.conjuncts.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.conjuncts = Vec::new();
        } else {
            self.conjuncts.clear();
        }
        if self.pending_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.pending_implications = Vec::new();
        } else {
            self.pending_implications.clear();
        }
        if self.discharged_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.discharged_implications = Vec::new();
        } else {
            self.discharged_implications.clear();
        }
        if self.next_pending.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.next_pending = Vec::new();
        } else {
            self.next_pending.clear();
        }
        if self.new_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.new_implications = Vec::new();
        } else {
            self.new_implications.clear();
        }
        if self.fact_hash_slots.len() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fact_hash_slots = Vec::new();
            self.fact_hash_dirty = Vec::new();
        } else {
            for bucket in self.fact_hash_dirty.drain(..) {
                self.fact_hash_slots[bucket as usize] = EMPTY_FACT_SLOT;
            }
        }
        if self.queued.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.queued = Vec::new();
        } else {
            self.queued.clear();
        }
        if self.pending_queue.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.pending_queue = VecDeque::new();
        } else {
            self.pending_queue.clear();
        }
        if self.user_nodes.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.user_nodes = Vec::new();
        } else {
            self.user_nodes.clear();
        }
        if self.user_drain.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.user_drain = Vec::new();
        } else {
            self.user_drain.clear();
        }
        if self.undefined_ids.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.undefined_ids = Vec::new();
        } else {
            self.undefined_ids.clear();
        }
        if self.deferred_storage_aliases.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.deferred_storage_aliases = Vec::new();
        } else {
            self.deferred_storage_aliases.clear();
        }
        if self.application_equations.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.application_equations = Vec::new();
        } else {
            self.application_equations.clear();
        }
        if self.selected_applications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.selected_applications = Vec::new();
        } else {
            self.selected_applications.clear();
        }
        if self.bool_states.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.bool_states = Vec::new();
        } else {
            self.bool_states.clear();
        }
        if self.inactive_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.inactive_implications = Vec::new();
        } else {
            self.inactive_implications.clear();
        }
        if self.fast_eq_map.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fast_eq_map = Vec::new();
        } else {
            self.fast_eq_map.clear();
        }
        if self.fast_child_equations.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fast_child_equations = Vec::new();
        } else {
            self.fast_child_equations.clear();
        }
        KNOWN_SCRATCH.with(|cell| {
            if let Ok(mut slot) = cell.try_borrow_mut() {
                *slot = self;
            }
        });
    }
}

thread_local! {
    static KNOWN_SCRATCH: std::cell::RefCell<KnownScratch> =
        std::cell::RefCell::new(KnownScratch::default());
}

struct FactHashIndex<'scratch> {
    slots: &'scratch mut Vec<FactHashSlot>,
    dirty: &'scratch mut Vec<u32>,
    len: usize,
}

impl<'scratch> FactHashIndex<'scratch> {
    fn reset_for(
        slots: &'scratch mut Vec<FactHashSlot>,
        dirty: &'scratch mut Vec<u32>,
        count: usize,
    ) -> Self {
        for bucket in dirty.drain(..) {
            slots[bucket as usize] = EMPTY_FACT_SLOT;
        }
        let needed = count.saturating_mul(2).next_power_of_two().max(16);
        if slots.len() < needed {
            slots.resize(needed, EMPTY_FACT_SLOT);
        }
        Self {
            slots,
            dirty,
            len: 0,
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let old = std::mem::replace(self.slots, vec![EMPTY_FACT_SLOT; new_cap]);
        self.dirty.clear();
        let mask = new_cap - 1;
        for entry in old {
            if entry.index == EMPTY_FACT_INDEX {
                continue;
            }
            let mut slot = entry.hash as usize & mask;
            while self.slots[slot].index != EMPTY_FACT_INDEX {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = entry;
            self.dirty.push(slot as u32);
        }
    }

    fn insert_if_absent(&mut self, hash: u64, value: usize) {
        let index = u32::try_from(value).expect("fact table exceeds u32::MAX entries");
        assert_ne!(index, EMPTY_FACT_INDEX, "fact index collided with sentinel");
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        while self.slots[slot].index != EMPTY_FACT_INDEX {
            if self.slots[slot].hash == hash {
                return;
            }
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = FactHashSlot { hash, index };
        self.dirty.push(slot as u32);
        self.len += 1;
    }

    fn get(&self, hash: u64) -> Option<usize> {
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let entry = self.slots[slot];
            if entry.index == EMPTY_FACT_INDEX {
                return None;
            }
            if entry.hash == hash {
                return Some(entry.index as usize);
            }
            slot = (slot + 1) & mask;
        }
    }
}

impl<'source> Known<'source> {
    #[cfg(test)]
    pub(crate) fn new<'v>(
        context: &PropositionContext,
        assumptions: impl IntoIterator<Item = &'source Proposition>,
        axioms: impl IntoIterator<Item = &'source Proposition>,
        values: impl Into<ProofValues<'v>>,
    ) -> Self {
        Self::prepare(context, assumptions.into_iter(), axioms, values, None)
    }

    /// Flattens `premises` onto the tail of `facts` with `Origin::Assumption`
    /// indices starting at `base_assumption_index`.
    pub(crate) fn append_branch_premises(
        premises: &[&Proposition],
        base_assumption_index: usize,
        facts: &mut Vec<Fact<'source>>,
    ) {
        let start = facts.len();
        let mut scratch = KnownScratch::acquire();
        scratch.conjuncts.clear();
        for (offset, &premise) in premises.iter().enumerate() {
            flatten(
                premise,
                |part| FactProp::Shared(Arc::new(part.clone())),
                Origin::Assumption(base_assumption_index + offset),
                None,
                facts,
                &mut scratch.conjuncts,
            );
        }
        let end = facts.len();
        for index in start..end {
            if let Some(proposition) = integer_equality(facts[index].proposition()) {
                facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(proposition)),
                    origin: Origin::IntegerEquality { premise: index },
                    axiom: None,
                });
            }
        }
        scratch.release();
    }

    pub(crate) fn premise_needs_closed_normalization(proposition: &Proposition) -> bool {
        needs_closed_normalization(proposition)
    }

    pub(crate) fn prepare<'v>(
        context: &PropositionContext,
        assumptions: impl Iterator<Item = &'source Proposition>,
        axioms: impl IntoIterator<Item = &'source Proposition>,
        values: impl Into<ProofValues<'v>>,
        branch: Option<&mut BranchPreparation<'_>>,
    ) -> Self {
        let values = values.into();
        let initial_capacity = branch
            .as_ref()
            .map_or(0, |scope| scope.parent_fact_count().saturating_add(8));
        let mut facts = Vec::with_capacity(initial_capacity);
        let mut scratch = KnownScratch::acquire();
        scratch.conjuncts.clear();
        for (index, assumption) in assumptions.enumerate() {
            flatten(
                assumption,
                FactProp::Borrowed,
                Origin::Assumption(index),
                None,
                &mut facts,
                &mut scratch.conjuncts,
            );
        }
        let assumption_count = facts.len();
        for (index, axiom) in axioms.into_iter().enumerate() {
            flatten(
                axiom,
                FactProp::Borrowed,
                Origin::SemanticAxiom(index),
                Some(index),
                &mut facts,
                &mut scratch.conjuncts,
            );
        }
        let built = Self::finish(
            context,
            facts,
            assumption_count,
            &mut scratch,
            values,
            branch,
        );
        scratch.release();
        built
    }

    fn finish(
        context: &PropositionContext,
        mut facts: Vec<Fact<'source>>,
        assumption_count: usize,
        scratch: &mut KnownScratch,
        values: ProofValues<'_>,
        mut branch: Option<&mut BranchPreparation<'_>>,
    ) -> Self {
        let conjuncts = &mut scratch.conjuncts;
        // Discharge implications whose premises are already directly known
        // (such as case-guarded postconditions after a sum dispatch) so their
        // conclusions flatten into equations, bounds, and order premises.
        let pending_implications = &mut scratch.pending_implications;
        pending_implications.clear();
        for (index, fact) in facts.iter().enumerate() {
            if matches!(fact.proposition(), Proposition::Implication { .. }) {
                pending_implications.push(index);
            }
        }
        let discharged_implications = &mut scratch.discharged_implications;
        discharged_implications.clear();
        if !pending_implications.is_empty() {
            use std::hash::BuildHasher;
            let hash_builder = arena::BuildIndexHasher;
            let mut has_disjunction_premise = pending_implications.iter().any(|&index| {
                matches!(
                    facts[index].proposition(),
                    Proposition::Implication { premise, .. }
                        if matches!(premise.as_ref(), Proposition::Disjunction(_))
                )
            });
            let mut has_implication_premise = pending_implications.iter().any(|&index| {
                matches!(
                    facts[index].proposition(),
                    Proposition::Implication { premise, .. }
                        if matches!(premise.as_ref(), Proposition::Implication { .. })
                )
            });
            let mut fact_hashes = FactHashIndex::reset_for(
                &mut scratch.fact_hash_slots,
                &mut scratch.fact_hash_dirty,
                facts.len(),
            );
            for (index, fact) in facts.iter().enumerate() {
                if (!has_disjunction_premise
                    && matches!(fact.proposition(), Proposition::Disjunction(_)))
                    || (!has_implication_premise
                        && matches!(fact.proposition(), Proposition::Implication { .. }))
                {
                    continue;
                }
                fact_hashes.insert_if_absent(hash_builder.hash_one(fact.proposition()), index);
            }
            let next_pending = &mut scratch.next_pending;
            let new_implications = &mut scratch.new_implications;
            loop {
                let mut added = false;
                new_implications.clear();
                next_pending.clear();
                for &implication in pending_implications.iter() {
                    let Proposition::Implication { premise, .. } = facts[implication].proposition()
                    else {
                        continue;
                    };
                    let premise_hash = hash_builder.hash_one(premise.as_ref());
                    let premise_index = match fact_hashes.get(premise_hash) {
                        Some(index) if facts[index].proposition() == premise.as_ref() => {
                            Some(index)
                        }
                        Some(_) => facts
                            .iter()
                            .position(|candidate| candidate.proposition() == premise.as_ref()),
                        None => None,
                    };
                    let premise_index = match premise_index {
                        Some(index) => index,
                        // A clause that calls a helper machine arrives as
                        // `argument == argument => result`, so that formation
                        // visits each argument. That premise holds by
                        // reflexivity; without it the result never becomes an
                        // equation, and a fact about a field is lost as soon
                        // as a second such clause relates it to a new value.
                        None if holds_by_reflexivity(premise) => {
                            let index = facts.len();
                            fact_hashes.insert_if_absent(premise_hash, index);
                            let proposition = FactProp::Shared(Arc::new(premise.as_ref().clone()));
                            facts.push(Fact {
                                proposition,
                                origin: Origin::Reflexivity,
                                proof_cell: ProofCell::new(),
                                axiom: None,
                            });
                            index
                        }
                        None => {
                            if let Some(proof) = prove_closed_premise(context, premise) {
                                let index = facts.len();
                                fact_hashes.insert_if_absent(premise_hash, index);
                                let proposition =
                                    FactProp::Shared(Arc::new(premise.as_ref().clone()));
                                facts.push(Fact {
                                    proposition,
                                    origin: Origin::Closed(Arc::new(proof)),
                                    proof_cell: ProofCell::new(),
                                    axiom: None,
                                });
                                index
                            } else {
                                next_pending.push(implication);
                                continue;
                            }
                        }
                    };
                    let conclusion = match &facts[implication].proposition {
                        FactProp::Borrowed(Proposition::Implication { conclusion, .. }) => {
                            FactProp::Borrowed(conclusion.as_ref())
                        }
                        FactProp::Shared(shared) => {
                            let Proposition::Implication { conclusion, .. } = shared.as_ref()
                            else {
                                unreachable!("pending implication remained an implication")
                            };
                            FactProp::Shared(Arc::new(conclusion.as_ref().clone()))
                        }
                        FactProp::Borrowed(_) => {
                            unreachable!("pending implication remained an implication")
                        }
                    };
                    if discharged_implications.len() <= implication {
                        discharged_implications.resize(implication + 1, false);
                    }
                    discharged_implications[implication] = true;
                    let before = facts.len();
                    match conclusion {
                        FactProp::Borrowed(borrowed) => {
                            flatten(
                                borrowed,
                                FactProp::Borrowed,
                                Origin::ImplicationElimination {
                                    implication,
                                    premise: premise_index,
                                },
                                None,
                                &mut facts,
                                conjuncts,
                            );
                        }
                        FactProp::Shared(shared) => {
                            flatten_shared(
                                shared,
                                Origin::ImplicationElimination {
                                    implication,
                                    premise: premise_index,
                                },
                                None,
                                &mut facts,
                                conjuncts,
                            );
                        }
                    }
                    for (index, fact) in facts.iter().enumerate().skip(before) {
                        let skip_disjunction = !has_disjunction_premise
                            && matches!(fact.proposition(), Proposition::Disjunction(_));
                        let skip_implication = !has_implication_premise
                            && matches!(fact.proposition(), Proposition::Implication { .. });
                        if !skip_disjunction && !skip_implication {
                            fact_hashes
                                .insert_if_absent(hash_builder.hash_one(fact.proposition()), index);
                        }
                        if let Proposition::Implication { premise, .. } = fact.proposition() {
                            if !has_disjunction_premise
                                && matches!(premise.as_ref(), Proposition::Disjunction(_))
                            {
                                has_disjunction_premise = true;
                                for (i, existing) in facts[..before].iter().enumerate() {
                                    if matches!(existing.proposition(), Proposition::Disjunction(_))
                                    {
                                        fact_hashes.insert_if_absent(
                                            hash_builder.hash_one(existing.proposition()),
                                            i,
                                        );
                                    }
                                }
                            }
                            if !has_implication_premise
                                && matches!(premise.as_ref(), Proposition::Implication { .. })
                            {
                                has_implication_premise = true;
                                for (i, existing) in facts[..before].iter().enumerate() {
                                    if matches!(
                                        existing.proposition(),
                                        Proposition::Implication { .. }
                                    ) {
                                        fact_hashes.insert_if_absent(
                                            hash_builder.hash_one(existing.proposition()),
                                            i,
                                        );
                                    }
                                }
                            }
                            new_implications.push(index);
                        }
                    }
                    added = true;
                }
                next_pending.extend_from_slice(new_implications);
                std::mem::swap(pending_implications, next_pending);
                if !added || pending_implications.is_empty() {
                    break;
                }
            }
        }
        let declared_count = facts.len();
        // Only the exact integer subjects of an identity compare equal.
        // Keep the original fact so reconstructing this arithmetic premise
        // must cite the scoped identity proof.
        for index in 0..declared_count {
            if let Proposition::DeclarationIdentity(identity) = facts[index].proposition()
                && let Some((_, left, right)) = identity.integer_subjects()
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                facts.push(Fact {
                    proposition: FactProp::Shared(Arc::new(equality)),
                    origin: Origin::TypedIntegerIdentity { premise: index },
                    proof_cell: ProofCell::new(),
                    axiom: None,
                });
            }
        }
        // A supplied equality can name the application on either side.
        // Orient its proved symmetry for substitution; operation equations
        // keep their original read-to-application direction.
        for index in 0..facts.len() {
            let fact = &facts[index];
            let Proposition::Equal(left, right @ ScalarTerm::Application { .. }) =
                fact.proposition()
            else {
                continue;
            };
            if fact.axiom.is_some() || matches!(left, ScalarTerm::Application { .. }) {
                continue;
            }
            facts.push(Fact {
                proof_cell: ProofCell::new(),
                proposition: FactProp::Shared(Arc::new(Proposition::Equal(
                    right.clone(),
                    left.clone(),
                ))),
                origin: Origin::EqualitySymmetry { premise: index },
                axiom: None,
            });
        }
        scratch.deferred_storage_aliases.clear();
        let mut equations = Vec::with_capacity(facts.len() / 2);
        // An application's equation is selected only after the value
        // definitions are known, so it cannot close a cycle through them.
        scratch.application_equations.clear();
        for (index, fact) in facts.iter().enumerate() {
            match fact.proposition() {
                Proposition::Equal(subject @ ScalarTerm::Value { .. }, definition) => {
                    let keep = match definition {
                        ScalarTerm::Boolean(_) => fact.axiom.is_some(),
                        semantic_vocabulary::scalar_integer_literal!()
                        | ScalarTerm::IeeeFloatLiteral(_) => true,
                        // An exact scalar copy retains its carrier and value,
                        // including float bits. This is stored-value equality,
                        // not an IEEE comparison or a numeric conversion. The
                        // checked equation already names the immutable read;
                        // join scope is checked against the owning root.
                        ScalarTerm::Value { id: right, .. } => {
                            let ScalarTerm::Value { id: left, .. } = subject else {
                                unreachable!("equation subject matched ScalarTerm::Value");
                            };
                            if fact.axiom.is_none()
                                && left != right
                                && values.is_storage_content(*left)
                                && !values.is_storage_content(*right)
                            {
                                scratch.deferred_storage_aliases.push(index);
                                false
                            } else {
                                true
                            }
                        }
                        // Exact operation definitions retain their selected
                        // integer meaning. A compound scalar equality learned
                        // from an arrival remains a proof premise for bounds.
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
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
                        | ScalarTerm::IeeeFloatBits { .. } => {
                            subject.scalar_type() == ScalarType::Boolean
                                || (fact.axiom.is_some()
                                    && matches!(subject.scalar_type(), ScalarType::Integer(_)))
                        }
                    };
                    if keep {
                        equations.push(index);
                    }
                }
                Proposition::Equal(subject @ ScalarTerm::Application { .. }, definition)
                    if subject != definition =>
                {
                    scratch.application_equations.push(index);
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
        let mut result = Self {
            #[cfg(test)]
            normalization_checks: 0,
            facts,
            equations,
            definitions: ValueRows::default(),
            arrival_equations: Vec::new(),
            arrival_definitions: ValueRows::default(),
            transport: TransportInputs::default(),
        };
        // Identify implications that are already discharged (their conclusions
        // are already flattened into `result.facts`) or whose simple boolean
        // premise is directly contradicted by an unambiguous boolean literal
        // fact (so normalizing them would only yield a tautology). Skipping
        // them avoids O(N^2) traversal and substitution over large sum-case
        // exclusion tables while leaving the original facts intact in `facts`.
        scratch.inactive_implications.clear();
        if result
            .facts
            .iter()
            .any(|fact| matches!(fact.proposition(), Proposition::Implication { .. }))
        {
            scratch.bool_states.clear();
            for fact in &result.facts {
                if let Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Boolean,
                    },
                    ScalarTerm::Boolean(value),
                ) = fact.proposition()
                {
                    scratch
                        .bool_states
                        .push((*id, if *value { 1u8 } else { 2u8 }));
                }
            }
            if scratch.bool_states.len() > 1 {
                scratch.bool_states.sort_unstable_by_key(|(id, _)| *id);
                let mut write = 0usize;
                for read in 0..scratch.bool_states.len() {
                    let (id, mask) = scratch.bool_states[read];
                    if write > 0 && scratch.bool_states[write - 1].0 == id {
                        scratch.bool_states[write - 1].1 |= mask;
                    } else {
                        scratch.bool_states[write] = (id, mask);
                        write += 1;
                    }
                }
                scratch.bool_states.truncate(write);
            }
            let bool_states = &scratch.bool_states;
            let discharged = &scratch.discharged_implications;
            scratch
                .inactive_implications
                .extend(result.facts.iter().enumerate().map(|(index, fact)| {
                    if discharged.get(index).copied().unwrap_or(false) {
                        return true;
                    }
                    if let Proposition::Implication { premise, .. } = fact.proposition()
                        && let Proposition::Equal(
                            ScalarTerm::Value {
                                id,
                                scalar_type: ScalarType::Boolean,
                            },
                            ScalarTerm::Boolean(expected),
                        ) = premise.as_ref()
                        && let Ok(position) = bool_states.binary_search_by_key(id, |(vid, _)| *vid)
                    {
                        let opposite_only = if *expected { 2u8 } else { 1u8 };
                        return bool_states[position].1 == opposite_only;
                    }
                    false
                }));
        }
        let inactive_implications = std::mem::take(&mut scratch.inactive_implications);
        // Rows for the values these facts name; every other value of the
        // namespace reads as undefined (`ValueRows`). A branch reuses its
        // parent's Arc-backed family directly (any newly introduced value falls
        // through to `ValueRows::overflow`).
        let mut defined = branch
            .as_deref()
            .and_then(BranchPreparation::parent_family)
            .cloned()
            .unwrap_or_else(|| {
                ValueFamily::of(
                    values,
                    result
                        .facts
                        .iter()
                        .enumerate()
                        .filter(|&(index, _)| {
                            !inactive_implications.get(index).copied().unwrap_or(false)
                        })
                        .map(|(_, fact)| fact.proposition()),
                )
            })
            .rows(None::<usize>);
        for (index, &fact) in result.equations.iter().enumerate() {
            let fact = &result.facts[fact];
            let Proposition::Equal(ScalarTerm::Value { id, .. }, rhs) = fact.proposition() else {
                continue;
            };
            let Some(&existing) = defined.get(*id) else {
                continue;
            };
            let should_set = if let Some(previous) = existing {
                let previous = &result.facts[result.equations[previous]];
                fact.axiom.is_some()
                    && previous.axiom.is_none()
                    && fact.proposition() != previous.proposition()
            } else {
                true
            };
            // Symmetric or mutual value equalities (e.g. `a == b` from a loop
            // entry and `b == a` from a later join) would cycle `defined` and
            // make `check_value_equality_substitution` reject every fact that
            // mentions `a` or `b`. Keep `defined` acyclic; the skipped equality
            // remains in `facts` and both values still normalize to the same root.
            if should_set
                && !would_create_cycle(&result.facts, &result.equations, &defined, *id, rhs)
                && let Some(definition) = defined.get_mut(*id)
            {
                *definition = Some(index);
            }
        }
        for index in 0..result.facts.len() {
            let _ = result.add_literal(index, &mut defined);
        }
        // Keep exact stored contents as the root when a join or contract
        // equates a storage snapshot to an undefined scalar value, while still
        // unfolding the snapshot when the scalar value has its own definition.
        for &index in &scratch.deferred_storage_aliases {
            let Proposition::Equal(
                left @ ScalarTerm::Value { id: left_id, .. },
                right @ ScalarTerm::Value { id: right_id, .. },
            ) = result.facts[index].proposition()
            else {
                continue;
            };
            let left = left.clone();
            let right = right.clone();
            let left_id = *left_id;
            let right_id = *right_id;
            if defined.get(right_id) == Some(&None)
                && !would_create_cycle(&result.facts, &result.equations, &defined, right_id, &left)
            {
                let symmetric = result.facts.len();
                result.facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(Proposition::Equal(right, left))),
                    origin: Origin::EqualitySymmetry { premise: index },
                    axiom: None,
                });
                let equation = result.equations.len();
                result.equations.push(symmetric);
                if let Some(slot) = defined.get_mut(right_id) {
                    *slot = Some(equation);
                }
            } else if defined.get(left_id) == Some(&None)
                && !would_create_cycle(&result.facts, &result.equations, &defined, left_id, &right)
            {
                let equation = result.equations.len();
                result.equations.push(index);
                if let Some(slot) = defined.get_mut(left_id) {
                    *slot = Some(equation);
                }
            }
        }
        // A supplied `v == application` is oriented `application == v` for
        // substitution. When `v` already unfolds to that application, as a
        // read the operation itself defines does, the pair would substitute
        // into each other and no fact naming either could be transported.
        scratch.selected_applications.clear();
        for &index in &scratch.application_equations {
            let Proposition::Equal(subject, definition) = result.facts[index].proposition() else {
                continue;
            };
            let Some(subject) = DefinitionSubject::of(subject) else {
                continue;
            };
            if scratch
                .selected_applications
                .iter()
                .all(|(selected, _)| *selected != subject)
            {
                if application_would_create_cycle(
                    &result.facts,
                    &result.equations,
                    &defined,
                    &scratch.selected_applications,
                    subject,
                    definition,
                ) {
                    continue;
                }
                scratch.selected_applications.push((subject, index));
            }
            result.equations.push(index);
        }
        result.integer_equalities(0, &defined);
        if let Some(scope) = branch.as_deref_mut() {
            scope.begin(assumption_count, declared_count);
            scope.inherit_declared_proofs(&mut result.facts[..declared_count]);
        }
        result.transport = result.normalize(
            context,
            &mut defined,
            scratch,
            values,
            branch,
            &inactive_implications,
        );
        scratch.inactive_implications = inactive_implications;
        result.arrival_definitions(&defined);
        result.definitions = defined;
        result
    }

    /// Prepare `arrival_equations`: a checked premise `v == t`, `t` compound
    /// and not naming `v`, for an integer `v` with no definition. Each value
    /// keeps at most one definition, so transport through them terminates
    /// as it does through `equations`.
    fn arrival_definitions(&mut self, defined: &ValueRows<Option<usize>>) {
        let mut extended: Option<ValueRows<Option<usize>>> = None;
        for (index, fact) in self.facts.iter().enumerate() {
            let Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(_),
                },
                definition,
            ) = fact.proposition()
            else {
                continue;
            };
            if fact.axiom.is_some()
                || matches!(
                    definition,
                    ScalarTerm::Value { .. }
                        | semantic_vocabulary::scalar_integer_literal!()
                        | ScalarTerm::Boolean(_)
                )
                || defined.get(*id) != Some(&None)
            {
                continue;
            }
            let (current_equations, current_defined) = match &extended {
                Some(table) => (self.arrival_equations.as_slice(), table),
                None => (self.equations.as_slice(), defined),
            };
            if would_create_cycle(
                &self.facts,
                current_equations,
                current_defined,
                *id,
                definition,
            ) {
                continue;
            }
            let table = extended.get_or_insert_with(|| {
                self.arrival_equations.clone_from(&self.equations);
                defined.clone()
            });
            if let Some(slot) = table.get_mut(*id)
                && slot.is_none()
            {
                *slot = Some(self.arrival_equations.len());
                self.arrival_equations.push(index);
            }
        }
        if let Some(table) = extended {
            self.arrival_definitions = table;
        }
    }
}

/// Returns true when assigning `subject -> definition` in `defined` would form
/// a directed cycle through existing definitions.
fn would_create_cycle(
    facts: &[Fact<'_>],
    equations: &[usize],
    defined: &ValueRows<Option<usize>>,
    subject: ValueId,
    definition: &ScalarTerm,
) -> bool {
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    definition.visit_value_ids(|value| {
        pending.push(value);
        true
    });
    while let Some(value) = pending.pop() {
        if value == subject {
            return true;
        }
        if visited.contains(&value) {
            continue;
        }
        visited.push(value);
        if let Some(Some(eq_index)) = defined.get(value)
            && let Proposition::Equal(_, rhs) = facts[equations[*eq_index]].proposition()
        {
            rhs.visit_value_ids(|next| {
                pending.push(next);
                true
            });
        }
    }
    false
}

/// Returns true when substituting `subject -> definition` would lead back to
/// `subject` through the value definitions and the application equations
/// already selected.
fn application_would_create_cycle(
    facts: &[Fact<'_>],
    equations: &[usize],
    defined: &ValueRows<Option<usize>>,
    selected: &[(DefinitionSubject, usize)],
    subject: DefinitionSubject,
    definition: &ScalarTerm,
) -> bool {
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    definition.visit_terms(|term| pending.extend(DefinitionSubject::of(term)));
    while let Some(next) = pending.pop() {
        if next == subject {
            return true;
        }
        if visited.contains(&next) {
            continue;
        }
        visited.push(next);
        let fact = match next {
            DefinitionSubject::Value(value) => defined
                .get(value)
                .copied()
                .flatten()
                .map(|equation| equations[equation]),
            DefinitionSubject::Application(..) => selected
                .iter()
                .find(|(application, _)| *application == next)
                .map(|(_, fact)| *fact),
        };
        if let Some(fact) = fact
            && let Proposition::Equal(_, rhs) = facts[fact].proposition()
        {
            rhs.visit_terms(|term| pending.extend(DefinitionSubject::of(term)));
        }
    }
    false
}

impl<'source> Known<'source> {
    /// Selected definitions already supply their equality through transport.
    /// Only other integer facts need an embedding view, including guarantees
    /// nested inside a conjunction or retained as an axiom. Definition lookup
    /// uses the prepared value index, not a scan or a proof-tree classification.
    fn integer_equalities(&mut self, first: usize, defined: &ValueRows<Option<usize>>) {
        let end = self.facts.len();
        for index in first..end {
            let fact = &self.facts[index];
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition()
                && let Some(Some(definition)) = defined.get(*id)
                && self.facts[self.equations[*definition]].proposition() == fact.proposition()
            {
                continue;
            }
            if let Some(proposition) = integer_equality(fact.proposition()) {
                self.facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(proposition)),
                    origin: Origin::IntegerEquality { premise: index },
                    axiom: None,
                });
            }
        }
    }

    fn add_literal(
        &mut self,
        index: usize,
        defined: &mut ValueRows<Option<usize>>,
    ) -> Option<ValueId> {
        let fact = &self.facts[index];
        if !is_branch_fact(fact.proposition()) {
            return None;
        }
        let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition() else {
            return None;
        };
        let definition = defined.get_mut(*id)?;
        if definition.is_some() {
            return None;
        }
        *definition = Some(self.equations.len());
        self.equations.push(index);
        Some(*id)
    }

    /// Connect the remaining operands of a transported integer equality.
    /// They have no definitions left to unfold. Keep exact stored contents
    /// as the root when a copied or returned value is equal to them.
    fn add_integer_alias(
        &mut self,
        index: usize,
        defined: &mut ValueRows<Option<usize>>,
        values: ProofValues<'_>,
    ) -> Option<ValueId> {
        let Proposition::Equal(
            left @ ScalarTerm::Value {
                id: left_id,
                scalar_type: ScalarType::Integer(_),
            },
            right @ ScalarTerm::Value {
                id: right_id,
                scalar_type: ScalarType::Integer(_),
            },
        ) = self.facts[index].proposition()
        else {
            return None;
        };
        if left_id == right_id
            || defined.get(*left_id) != Some(&None)
            || defined.get(*right_id) != Some(&None)
        {
            return None;
        }
        let order = |id| (!values.is_storage_content(id), id);
        let (id, fact) = if order(*right_id) < order(*left_id) {
            (*left_id, index)
        } else {
            let id = *right_id;
            let fact = self.facts.len();
            self.facts.push(Fact {
                proof_cell: ProofCell::new(),
                proposition: FactProp::Shared(Arc::new(Proposition::Equal(
                    right.clone(),
                    left.clone(),
                ))),
                origin: Origin::EqualitySymmetry { premise: index },
                axiom: None,
            });
            (id, fact)
        };
        *defined.get_mut(id)? = Some(self.equations.len());
        self.equations.push(fact);
        Some(id)
    }

    /// Cite the first definition of each value or application the predicate
    /// actually uses, following definitions transitively. Including every earlier derived
    /// equality would duplicate unrelated proof trees at every new step.
    pub(crate) fn transport_inputs(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        defined: &ValueRows<Option<usize>>,
        scratch: &mut TransportInputs,
    ) {
        Self::transport_inputs_with_undefined(
            facts,
            equations,
            proposition,
            defined,
            scratch,
            None,
        );
    }

    fn transport_inputs_with_undefined(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        defined: &ValueRows<Option<usize>>,
        scratch: &mut TransportInputs,
        mut undefined: Option<&mut Vec<ValueId>>,
    ) {
        let TransportInputs {
            used,
            selected: inputs,
            matched,
            pending,
            applications,
            indexed_equations,
        } = scratch;
        // Applications are immutable values with module-owned identities.
        // Index their checked equations once, including the carrier so a
        // different typed occurrence cannot borrow the same substitution.
        // Arrival equations extend the ordinary list. Reusing this lookup
        // for its shorter prefix must not expose an appended equation.
        let first_application = applications.len();
        for index in *indexed_equations..equations.len() {
            if let Proposition::Equal(
                ScalarTerm::Application {
                    application,
                    scalar_type,
                },
                _,
            ) = facts[equations[index]].proposition()
            {
                applications.push((*application, *scalar_type, index));
            }
        }
        *indexed_equations = (*indexed_equations).max(equations.len());
        if applications.len() != first_application {
            applications.sort_unstable();
            applications.dedup_by(|later, earlier| (later.0, later.1) == (earlier.0, earlier.1));
        }
        // Reset only the preceding traversal's selected definitions. New
        // equations append, so the invocation-owned marks only grow.
        for index in inputs.drain(..) {
            used[index] = false;
        }
        used.resize(equations.len(), false);
        pending.clear();
        let has_applications = !applications.is_empty();
        let eq_len = equations.len();
        if let Some(undefined) = undefined.as_deref_mut() {
            undefined.clear();
        }
        proposition.visit_scalar_terms(|term| match *term {
            ScalarTerm::Value { id, .. } => match defined.get(id) {
                Some(Some(index)) => {
                    if !std::mem::replace(&mut used[*index], true) {
                        inputs.push(*index);
                        pending.push(*index);
                    }
                }
                Some(None) | None => {
                    if let Some(undefined) = undefined.as_deref_mut() {
                        undefined.push(id);
                    }
                }
            },
            ScalarTerm::Application {
                application,
                scalar_type,
            } if has_applications => {
                if let Ok(position) = applications
                    .binary_search_by_key(&(application, scalar_type), |row| (row.0, row.1))
                {
                    let index = applications[position].2;
                    if index < eq_len && !std::mem::replace(&mut used[index], true) {
                        inputs.push(index);
                        pending.push(index);
                    }
                }
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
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
            | ScalarTerm::IeeeFloatBits { .. } => {}
        });
        while let Some(eq_index) = pending.pop() {
            if let Proposition::Equal(_, definition) = facts[equations[eq_index]].proposition() {
                definition.visit_terms(|term| match *term {
                    ScalarTerm::Value { id, .. } => match defined.get(id) {
                        Some(Some(index)) => {
                            if !std::mem::replace(&mut used[*index], true) {
                                inputs.push(*index);
                                pending.push(*index);
                            }
                        }
                        Some(None) | None => {
                            if let Some(undefined) = undefined.as_deref_mut() {
                                undefined.push(id);
                            }
                        }
                    },
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    } if has_applications => {
                        if let Ok(position) = applications
                            .binary_search_by_key(&(application, scalar_type), |row| (row.0, row.1))
                        {
                            let index = applications[position].2;
                            if index < eq_len && !std::mem::replace(&mut used[index], true) {
                                inputs.push(index);
                                pending.push(index);
                            }
                        }
                    }
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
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
                    | ScalarTerm::IeeeFloatBits { .. } => {}
                });
            }
        }
        if inputs.len() > 1 && !inputs.is_sorted() {
            inputs.sort_unstable();
        }
        *matched = !inputs.is_empty();
        // The transport rule requires an equality even for a closed premise.
        // Its first original equality suffices; it supplies no new fact.
        if inputs.is_empty() && !equations.is_empty() {
            used[0] = true;
            inputs.push(0);
        }
    }

    fn normalize(
        &mut self,
        context: &PropositionContext,
        defined: &mut ValueRows<Option<usize>>,
        scratch: &mut KnownScratch,
        values: ProofValues<'_>,
        mut branch: Option<&mut BranchPreparation<'_>>,
        inactive_implications: &[bool],
    ) -> TransportInputs {
        if self.equations.is_empty() {
            return TransportInputs::default();
        }
        let conjuncts = &mut scratch.conjuncts;
        let queued = &mut scratch.queued;
        queued.clear();
        queued.resize(self.facts.len(), false);
        let pending = &mut scratch.pending_queue;
        pending.clear();
        // Work items remain original premises. Derived facts retain evidence
        // but do not start a second traversal of the same predicate. Skip any
        // equation that is already the registered definition of its own left
        // side: under an acyclic definition table `v == rhs` can only denote
        // `Truth` or `t == t`.
        for (index, fact) in self.facts.iter().enumerate() {
            if fact.axiom.is_some() || inactive_implications.get(index).copied().unwrap_or(false) {
                continue;
            }
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition()
                && let Some(Some(eq_idx)) = defined.get(*id)
                && self.facts[self.equations[*eq_idx]].proposition() == fact.proposition()
            {
                continue;
            }
            queued[index] = true;
            pending.push_back(index);
        }
        if pending.is_empty() {
            return TransportInputs::default();
        }
        const EMPTY_USER_NODE: u32 = u32::MAX;
        let mut user_heads = defined.like(EMPTY_USER_NODE);
        let user_nodes = &mut scratch.user_nodes;
        user_nodes.clear();
        let user_drain_scratch = &mut scratch.user_drain;
        user_drain_scratch.clear();
        let push_user = |user_heads: &mut ValueRows<u32>,
                         user_nodes: &mut Vec<(u32, u32)>,
                         value_id: ValueId,
                         fact_index: usize| {
            if let Some(head) = user_heads.get_mut(value_id) {
                let fact_u32 = fact_index as u32;
                if *head == EMPTY_USER_NODE || user_nodes[*head as usize].0 != fact_u32 {
                    let next = *head;
                    *head = user_nodes.len() as u32;
                    user_nodes.push((fact_u32, next));
                }
            }
        };
        let has_app_equations = self.equations.iter().any(|&eq_fact| {
            matches!(
                self.facts[eq_fact].proposition(),
                Proposition::Equal(ScalarTerm::Application { .. }, _)
            )
        });
        if let Some(scope) = branch.as_deref_mut() {
            scope.record_initial_definitions(
                &self.facts,
                defined,
                &self.equations,
                has_app_equations,
            );
        }
        let mut has_fast_eq_map = branch.as_ref().is_some_and(|scope| {
            scope.build_fast_equation_map_into(
                &self.facts,
                &self.equations,
                defined,
                has_app_equations,
                &mut scratch.fast_eq_map,
            )
        });
        let fast_eq_map = &scratch.fast_eq_map;
        let fast_child_equations = &mut scratch.fast_child_equations;
        let mut transport = TransportInputs::new(self.equations.len());
        let undefined_ids = &mut scratch.undefined_ids;
        undefined_ids.clear();
        while let Some(index) = pending.pop_front() {
            queued[index] = false;
            if has_fast_eq_map
                && let Some(scope) = branch.as_deref_mut()
                && let Some(fast) = scope.try_fast_inherit(
                    index,
                    &self.facts,
                    &self.equations,
                    defined,
                    fast_eq_map,
                    fast_child_equations,
                )
            {
                for &id in fast.undefined {
                    push_user(&mut user_heads, user_nodes, id, index);
                }
                match fast.outcome {
                    normalization::Inherited::Unchanged => {
                        scope.record(
                            index,
                            index,
                            &self.equations,
                            fast_child_equations,
                            fast.undefined,
                        );
                        continue;
                    }
                    normalization::Inherited::Derived {
                        proposition,
                        shared_parent,
                    } => {
                        let origin = Origin::Transport {
                            premise: index,
                            equalities: fast_child_equations
                                .iter()
                                .map(|&eq_idx| self.equations[eq_idx])
                                .collect(),
                        };
                        let first = self.facts.len();
                        let result =
                            flatten_shared(proposition, origin, None, &mut self.facts, conjuncts);
                        if let Some((parent_facts, parent_result)) = shared_parent {
                            let count = result + 1 - first;
                            if parent_result + 1 >= count {
                                let parent_first = parent_result + 1 - count;
                                for offset in 0..count {
                                    let parent_fact = &parent_facts[parent_first + offset];
                                    let child_fact = &mut self.facts[first + offset];
                                    if std::ptr::eq(
                                        child_fact.proposition(),
                                        parent_fact.proposition(),
                                    ) || child_fact.proposition() == parent_fact.proposition()
                                    {
                                        child_fact.share_proof_cell_with(parent_fact);
                                    }
                                }
                            }
                        }
                        scope.record(
                            index,
                            result,
                            &self.equations,
                            fast_child_equations,
                            fast.undefined,
                        );
                        self.integer_equalities(first, defined);
                        let mut cursor = first;
                        while cursor < self.facts.len() {
                            let derived = cursor;
                            cursor += 1;
                            if let Proposition::Implication {
                                premise,
                                conclusion,
                            } = self.facts[derived].proposition()
                                && let Some(proof) = prove_closed_premise(context, premise)
                            {
                                let premise_prop = premise.as_ref().clone();
                                let conclusion = conclusion.as_ref().clone();
                                let premise_index = self.facts.len();
                                self.facts.push(Fact {
                                    proposition: FactProp::Shared(Arc::new(premise_prop)),
                                    origin: Origin::Closed(Arc::new(proof)),
                                    proof_cell: ProofCell::new(),
                                    axiom: None,
                                });
                                let emitted = self.facts.len();
                                flatten_owned(
                                    conclusion,
                                    Origin::ImplicationElimination {
                                        implication: derived,
                                        premise: premise_index,
                                    },
                                    None,
                                    &mut self.facts,
                                    conjuncts,
                                );
                                self.integer_equalities(emitted, defined);
                                continue;
                            }
                            if let Proposition::Equal(
                                ScalarTerm::Application {
                                    application,
                                    scalar_type,
                                },
                                rhs,
                            ) = self.facts[derived].proposition()
                                && matches!(
                                    rhs,
                                    semantic_vocabulary::scalar_integer_literal!()
                                        | ScalarTerm::Boolean(_)
                                        | ScalarTerm::IeeeFloatLiteral(_)
                                )
                                && !self.equations.iter().any(|&eq_idx| {
                                    matches!(
                                        self.facts[eq_idx].proposition(),
                                        Proposition::Equal(
                                            ScalarTerm::Application {
                                                application: existing,
                                                scalar_type: existing_type,
                                            },
                                            _,
                                        ) if existing == application && existing_type == scalar_type
                                    )
                                })
                            {
                                self.equations.push(derived);
                                has_fast_eq_map = false;
                                scope.mark_application_equations();
                                continue;
                            }
                            if let Some(value) = self
                                .add_literal(derived, defined)
                                .or_else(|| self.add_integer_alias(derived, defined, values))
                                && let Some(head) = user_heads.get_mut(value)
                            {
                                user_drain_scratch.clear();
                                let mut node = std::mem::replace(head, EMPTY_USER_NODE);
                                while node != EMPTY_USER_NODE {
                                    let (fact_u32, next) = user_nodes[node as usize];
                                    user_drain_scratch.push(fact_u32 as usize);
                                    node = next;
                                }
                                for user in user_drain_scratch.drain(..).rev() {
                                    if !std::mem::replace(&mut queued[user], true) {
                                        pending.push_back(user);
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
            }
            let fact = &self.facts[index];
            Self::transport_inputs_with_undefined(
                &self.facts,
                &self.equations,
                fact.proposition(),
                defined,
                &mut transport,
                Some(undefined_ids),
            );
            if undefined_ids.len() > 1 {
                if !undefined_ids.is_sorted() {
                    undefined_ids.sort_unstable();
                }
                undefined_ids.dedup();
            }
            let inherited = branch.as_ref().and_then(|scope| {
                scope.inherited(index, &self.facts, &self.equations, &transport.selected)
            });
            if inherited.is_none()
                && !transport.matched
                && !needs_closed_normalization(fact.proposition())
            {
                for &id in &*undefined_ids {
                    push_user(&mut user_heads, user_nodes, id, index);
                }
                if let Some(scope) = branch.as_deref_mut() {
                    scope.record(
                        index,
                        index,
                        &self.equations,
                        &transport.selected,
                        undefined_ids,
                    );
                }
                continue;
            }
            enum TransportedProp {
                Owned(Proposition),
                Shared(Arc<Proposition>),
            }
            impl TransportedProp {
                fn as_ref(&self) -> &Proposition {
                    match self {
                        Self::Owned(proposition) => proposition,
                        Self::Shared(proposition) => proposition,
                    }
                }
            }
            let is_inherited_derived =
                matches!(inherited, Some(normalization::Inherited::Derived { .. }));
            let (transported, shared_parent) = match inherited {
                Some(normalization::Inherited::Unchanged) => {
                    for &id in &*undefined_ids {
                        push_user(&mut user_heads, user_nodes, id, index);
                    }
                    if let Some(scope) = branch.as_deref_mut() {
                        scope.record(
                            index,
                            index,
                            &self.equations,
                            &transport.selected,
                            undefined_ids,
                        );
                    }
                    continue;
                }
                Some(normalization::Inherited::Derived {
                    proposition,
                    shared_parent,
                }) => (TransportedProp::Shared(proposition), shared_parent),
                None => {
                    #[cfg(test)]
                    {
                        self.normalization_checks += 1;
                    }
                    let Ok(result) = check_value_equality_denotation(
                        context,
                        fact.proposition(),
                        transport
                            .selected
                            .iter()
                            .map(|&index| self.facts[self.equations[index]].proposition()),
                    ) else {
                        continue;
                    };
                    (TransportedProp::Owned(result), None)
                }
            };
            // Only values still undefined in `transported` can simplify it later;
            // keep `undefined_ids` comprehensive for fast child inheritance.
            transported.as_ref().visit_value_ids(|id| {
                if !matches!(defined.get(id), Some(Some(_))) {
                    push_user(&mut user_heads, user_nodes, id, index);
                    if !undefined_ids.contains(&id) {
                        undefined_ids.push(id);
                    }
                }
            });
            if !is_inherited_derived && transported.as_ref() == fact.proposition() {
                if let Some(scope) = branch.as_deref_mut() {
                    scope.record(
                        index,
                        index,
                        &self.equations,
                        &transport.selected,
                        undefined_ids,
                    );
                }
                continue;
            }
            // Capture only the equations available before this derivation.
            // Adding its consequence below cannot make it its own premise.
            let origin = Origin::Transport {
                premise: index,
                equalities: transport
                    .selected
                    .iter()
                    .map(|&index| self.equations[index])
                    .collect(),
            };
            let first = self.facts.len();
            let result = match transported {
                TransportedProp::Owned(owned) => {
                    flatten_owned(owned, origin, None, &mut self.facts, conjuncts)
                }
                TransportedProp::Shared(shared) => {
                    flatten_shared(shared, origin, None, &mut self.facts, conjuncts)
                }
            };
            if let Some((parent_facts, parent_result)) = shared_parent {
                let count = result + 1 - first;
                if parent_result + 1 >= count {
                    let parent_first = parent_result + 1 - count;
                    for offset in 0..count {
                        let parent_fact = &parent_facts[parent_first + offset];
                        let child_fact = &mut self.facts[first + offset];
                        if std::ptr::eq(child_fact.proposition(), parent_fact.proposition())
                            || child_fact.proposition() == parent_fact.proposition()
                        {
                            child_fact.share_proof_cell_with(parent_fact);
                        }
                    }
                }
            }
            if let Some(scope) = branch.as_deref_mut() {
                scope.record(
                    index,
                    result,
                    &self.equations,
                    &transport.selected,
                    undefined_ids,
                );
            }
            self.integer_equalities(first, defined);
            let mut cursor = first;
            while cursor < self.facts.len() {
                let derived = cursor;
                cursor += 1;
                if let Proposition::Implication {
                    premise,
                    conclusion,
                } = self.facts[derived].proposition()
                    && let Some(proof) = prove_closed_premise(context, premise)
                {
                    let premise_prop = premise.as_ref().clone();
                    let conclusion = conclusion.as_ref().clone();
                    let premise_index = self.facts.len();
                    self.facts.push(Fact {
                        proposition: FactProp::Shared(Arc::new(premise_prop)),
                        origin: Origin::Closed(Arc::new(proof)),
                        proof_cell: ProofCell::new(),
                        axiom: None,
                    });
                    let emitted = self.facts.len();
                    flatten_owned(
                        conclusion,
                        Origin::ImplicationElimination {
                            implication: derived,
                            premise: premise_index,
                        },
                        None,
                        &mut self.facts,
                        conjuncts,
                    );
                    self.integer_equalities(emitted, defined);
                    continue;
                }
                if let Proposition::Equal(
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    },
                    rhs,
                ) = self.facts[derived].proposition()
                    && matches!(
                        rhs,
                        semantic_vocabulary::scalar_integer_literal!()
                            | ScalarTerm::Boolean(_)
                            | ScalarTerm::IeeeFloatLiteral(_)
                    )
                    && !self.equations.iter().any(|&eq_idx| {
                        matches!(
                            self.facts[eq_idx].proposition(),
                            Proposition::Equal(
                                ScalarTerm::Application {
                                    application: existing_app,
                                    scalar_type: existing_ty,
                                },
                                _
                            ) if existing_app == application && existing_ty == scalar_type
                        )
                    })
                {
                    self.equations.push(derived);
                    has_fast_eq_map = false;
                    if let Some(scope) = branch.as_deref_mut() {
                        scope.mark_application_equations();
                    }
                }
                if let Some(value) = self
                    .add_literal(derived, defined)
                    .or_else(|| self.add_integer_alias(derived, defined, values))
                    && let Some(head) = user_heads.get_mut(value)
                {
                    let mut node_index = std::mem::replace(head, EMPTY_USER_NODE);
                    user_drain_scratch.clear();
                    while node_index != EMPTY_USER_NODE {
                        let (fact_u32, next) = user_nodes[node_index as usize];
                        user_drain_scratch.push(fact_u32 as usize);
                        node_index = next;
                    }
                    for &user in user_drain_scratch.iter().rev() {
                        if !std::mem::replace(&mut queued[user], true) {
                            pending.push_back(user);
                        }
                    }
                }
            }
        }
        transport
    }

    /// Flat linked-list index mapping each `ValueId` to the non-axiom facts in
    /// `facts[..base_len]` that mention it. Built lazily once per `Prover` on
    /// the first incremental `Value == Literal` case split.
    pub(crate) fn build_fact_users(
        facts: &[Fact<'_>],
        definitions: &ValueRows<Option<usize>>,
    ) -> FactUserIndex {
        const EMPTY_NODE: u32 = u32::MAX;
        let mut heads = definitions.like(EMPTY_NODE);
        let mut nodes: Vec<(u32, u32)> = Vec::with_capacity(facts.len() * 2);
        for (fact_idx, fact) in facts.iter().enumerate() {
            if fact.axiom.is_some() {
                continue;
            }
            let fact_u32 = fact_idx as u32;
            fact.proposition().visit_value_ids(|id| {
                if let Some(head) = heads.get_mut(id)
                    && (*head == EMPTY_NODE || nodes[*head as usize].0 != fact_u32)
                {
                    let next = *head;
                    *head = nodes.len() as u32;
                    nodes.push((fact_u32, next));
                }
            });
        }
        FactUserIndex {
            base_len: facts.len(),
            heads,
            nodes,
        }
    }

    /// Incrementally normalize only the facts mentioning `defined_undo` after
    /// appending `Value == Literal` branch definitions in place, propagating
    /// derived Boolean branch facts and integer aliases through a local
    /// worklist. Returns `false` (so the caller rewinds in O(1) and falls back
    /// to `Prover::prepare`) only if normalization triggers an application
    /// equation or implication discharge.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn normalize_incremental_branch(
        context: &PropositionContext,
        facts: &mut Vec<Fact<'_>>,
        equations: &mut Vec<usize>,
        definitions: &mut ValueRows<Option<usize>>,
        defined_undo: &mut Vec<ValueId>,
        values: ProofValues<'_>,
        transport: &mut TransportInputs,
        fact_users: &FactUserIndex,
        implication_indices: &[usize],
    ) -> bool {
        let scan_tail_end = facts.len();
        let mut worklist: VecDeque<usize> = VecDeque::with_capacity(16);
        let mut in_worklist: Vec<usize> = Vec::with_capacity(16);
        let enqueue_users = |id: ValueId,
                             facts: &[Fact<'_>],
                             fact_users: &FactUserIndex,
                             worklist: &mut VecDeque<usize>,
                             in_worklist: &mut Vec<usize>| {
            if let Some(&head) = fact_users.heads.get(id) {
                let mut cursor = head;
                while cursor != u32::MAX {
                    let (fact_u32, next) = fact_users.nodes[cursor as usize];
                    let fact_idx = fact_u32 as usize;
                    if !in_worklist.contains(&fact_idx) {
                        in_worklist.push(fact_idx);
                        worklist.push_back(fact_idx);
                    }
                    cursor = next;
                }
            }
            for (fact_idx, fact) in facts
                .iter()
                .enumerate()
                .take(scan_tail_end)
                .skip(fact_users.base_len)
            {
                if fact.axiom.is_some() {
                    continue;
                }
                if fact.proposition().any_value_id(|vid| vid == id)
                    && !in_worklist.contains(&fact_idx)
                {
                    in_worklist.push(fact_idx);
                    worklist.push_back(fact_idx);
                }
            }
        };
        for &id in defined_undo.iter() {
            enqueue_users(id, facts, fact_users, &mut worklist, &mut in_worklist);
        }
        let mut conjuncts: Vec<usize> = Vec::new();
        while let Some(idx) = worklist.pop_front() {
            if let Some(pos) = in_worklist.iter().position(|&queued| queued == idx) {
                in_worklist.swap_remove(pos);
            }
            if idx >= scan_tail_end || facts[idx].axiom.is_some() {
                continue;
            }
            let prop = facts[idx].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop
                && let Some(Some(eq_idx)) = definitions.get(*id)
                && facts[equations[*eq_idx]].proposition() == prop
            {
                continue;
            }
            Self::transport_inputs(facts, equations, prop, definitions, transport);
            if !transport.matched {
                continue;
            }
            let Ok(derived) = check_value_equality_denotation(
                context,
                prop,
                transport
                    .selected
                    .iter()
                    .map(|&eq_idx| facts[equations[eq_idx]].proposition()),
            ) else {
                continue;
            };
            if derived == *prop {
                continue;
            }
            let origin = Origin::Transport {
                premise: idx,
                equalities: transport
                    .selected
                    .iter()
                    .map(|&eq_idx| equations[eq_idx])
                    .collect(),
            };
            let first = facts.len();
            flatten_owned(derived, origin, None, facts, &mut conjuncts);
            let after_flatten = facts.len();
            for derived_idx in first..after_flatten {
                let derived_prop = facts[derived_idx].proposition();
                let matches_implication = implication_indices.iter().any(|&imp_idx| {
                    matches!(
                        facts[imp_idx].proposition(),
                        Proposition::Implication { premise, .. }
                            if premise.as_ref() == derived_prop
                    )
                });
                if matches_implication
                    || matches!(
                        derived_prop,
                        Proposition::Implication { .. }
                            | Proposition::Equal(
                                ScalarTerm::Application { .. },
                                semantic_vocabulary::scalar_integer_literal!()
                                    | ScalarTerm::Boolean(_)
                                    | ScalarTerm::IeeeFloatLiteral(_)
                            )
                    )
                {
                    return false;
                }
                if let Some(int_eq) = integer_equality(derived_prop) {
                    facts.push(Fact {
                        proof_cell: ProofCell::new(),
                        proposition: FactProp::Shared(Arc::new(int_eq)),
                        origin: Origin::IntegerEquality {
                            premise: derived_idx,
                        },
                        axiom: None,
                    });
                }
                // Propagate newly derived Boolean branch facts (`v == true/false`)
                // and integer aliases (`u == w`) in place instead of aborting.
                let new_defined = if is_branch_fact(facts[derived_idx].proposition()) {
                    if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) =
                        facts[derived_idx].proposition()
                    {
                        let id = *id;
                        if let Some(slot) = definitions.get_mut(id)
                            && slot.is_none()
                        {
                            let eq_idx = equations.len();
                            equations.push(derived_idx);
                            *slot = Some(eq_idx);
                            defined_undo.push(id);
                            Some(id)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else if let Proposition::Equal(
                    left @ ScalarTerm::Value {
                        id: left_id,
                        scalar_type: ScalarType::Integer(_),
                    },
                    right @ ScalarTerm::Value {
                        id: right_id,
                        scalar_type: ScalarType::Integer(_),
                    },
                ) = facts[derived_idx].proposition()
                {
                    let (left_id, right_id) = (*left_id, *right_id);
                    if left_id != right_id
                        && definitions.get(left_id) == Some(&None)
                        && definitions.get(right_id) == Some(&None)
                    {
                        let order = |id| (!values.is_storage_content(id), id);
                        let (id, eq_fact) = if order(right_id) < order(left_id) {
                            (left_id, derived_idx)
                        } else {
                            let sym = Proposition::Equal(right.clone(), left.clone());
                            let sym_idx = facts.len();
                            facts.push(Fact {
                                proof_cell: ProofCell::new(),
                                proposition: FactProp::Shared(Arc::new(sym)),
                                origin: Origin::EqualitySymmetry {
                                    premise: derived_idx,
                                },
                                axiom: None,
                            });
                            (right_id, sym_idx)
                        };
                        if let Some(slot) = definitions.get_mut(id) {
                            let eq_idx = equations.len();
                            equations.push(eq_fact);
                            *slot = Some(eq_idx);
                            defined_undo.push(id);
                            Some(id)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(new_id) = new_defined {
                    enqueue_users(new_id, facts, fact_users, &mut worklist, &mut in_worklist);
                }
            }
        }
        true
    }
}

pub(crate) struct FactUserIndex {
    pub(crate) base_len: usize,
    heads: ValueRows<u32>,
    nodes: Vec<(u32, u32)>,
}
