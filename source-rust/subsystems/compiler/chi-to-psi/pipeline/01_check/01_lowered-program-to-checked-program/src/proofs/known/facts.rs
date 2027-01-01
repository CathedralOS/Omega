use std::sync::{Arc, OnceLock};

use arena::IdTable;
use proof_admission::{ProofNode, ProofRule};
use semantic_vocabulary::{Proposition, ScalarType, ValueId};
use terminal_check_tables::values::{ValueOrigin, ValueRow};
use terminal_psi::PrimitiveJudgment;

use super::{DisjunctionOrigin, Fact, FactProofWork, FactProp, Origin, ProofCell, ProofValues};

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
            Self::Rows(values) => values.get(value).copied(),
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
            Self::Rows(values) => values.get(value).copied(),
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
            Self::Rows(values) => values.get(value).copied(),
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
            Self::Rows(values) => values.get(value).copied(),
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

impl ProofCell {
    pub(super) fn new() -> Self {
        Self::Inline(OnceLock::new())
    }

    pub(super) fn lock(&self) -> &OnceLock<Arc<ProofNode>> {
        match self {
            Self::Inline(cell) => cell,
            Self::Shared { table, slot } => &table[*slot],
        }
    }

    pub(super) fn clone_shared(&self) -> Option<Self> {
        match self {
            Self::Inline(_) => None,
            Self::Shared { table, slot } => Some(Self::Shared {
                table: Arc::clone(table),
                slot: *slot,
            }),
        }
    }

    pub(super) fn shares_with(&self, other: &Self) -> bool {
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

impl FactProp<'_> {
    #[inline]
    pub(super) fn as_ref(&self) -> &Proposition {
        match self {
            Self::Borrowed(proposition) => proposition,
            Self::Shared(proposition) => proposition,
        }
    }
}

impl FactProofWork {
    pub(super) fn record_node(&mut self) {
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
            } => {
                if equalities.is_empty() {
                    ProofRule::PredicateDenotation {
                        premise: facts[*premise].proof_arc_with_work(facts, work),
                    }
                } else {
                    ProofRule::ValueEqualityTransport {
                        premise: facts[*premise].proof_arc_with_work(facts, work),
                        equalities: equalities
                            .iter()
                            .map(|&index| facts[index].proof_arc_with_work(facts, work))
                            .collect(),
                    }
                }
            }
        };
        work.record_node();
        ProofNode {
            conclusion: self.proposition().clone(),
            rule,
        }
    }
}
