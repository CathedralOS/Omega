// Direct premise proof lookup, indexed conjunction proofs, and symmetric equality matching.

use super::*;

/// Direct proof fast path for obligations already satisfied by an assumption,
/// semantic axiom, conjunction elimination, symmetric equality, `Truth`, or
/// reflexive equality, avoiding `Prover`/`Known` setup and fact normalization
/// completely when no proof search is needed.
///
/// Wide conjunction goals build a one-pass `DirectPremiseIndex` so every
/// conjunct resolves in O(1) expected time and shares a single `Arc<ProofNode>`
/// for every enclosing `Conjunction` premise instead of re-scanning premises
/// and cloning parent conjunctions per conjunct.
pub(super) fn try_direct_proof(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    depth: u8,
) -> Option<ProofNode> {
    if depth == 0 && should_index_direct_premises(goal) {
        let mut index = DirectPremiseIndex::build(assumptions, axioms);
        let proof = try_direct_proof_indexed(context, goal, assumptions, axioms, &mut index, 0)?;
        drop(index);
        return Some(std::sync::Arc::try_unwrap(proof).unwrap_or_else(|shared| (*shared).clone()));
    }
    if let Some(proof) = find_direct_premise(goal, assumptions, true)
        .or_else(|| find_direct_premise(goal, PropositionSlice::Contiguous(axioms), false))
    {
        return Some(proof);
    }
    match goal {
        Proposition::Truth => Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        }),
        Proposition::Equal(left, right) => {
            if left == right
                && decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality).is_ok()
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                });
            }
            if let Some(equality) =
                find_symmetric_equality(left, right, assumptions, true).or_else(|| {
                    find_symmetric_equality(
                        left,
                        right,
                        PropositionSlice::Contiguous(axioms),
                        false,
                    )
                })
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::EqualitySymmetry {
                        equality: std::sync::Arc::new(equality),
                    },
                });
            }
            None
        }
        Proposition::IntegerMathEqual(left, right) if left == right => {
            decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality)
                .ok()
                .map(|()| ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                })
        }
        Proposition::Conjunction(parts) if depth < 8 && !parts.is_empty() => {
            let mut subproofs = Vec::with_capacity(parts.len());
            for part in parts {
                subproofs.push(std::sync::Arc::new(try_direct_proof(
                    context,
                    part,
                    assumptions,
                    axioms,
                    depth + 1,
                )?));
            }
            Some(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ConjunctionIntroduction(subproofs),
            })
        }
        Proposition::Disjunction(parts) if depth < 8 && !parts.is_empty() => {
            for (index, part) in parts.iter().enumerate() {
                if let Some(disjunct) =
                    try_direct_proof(context, part, assumptions, axioms, depth + 1)
                {
                    return Some(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::DisjunctionIntroduction {
                            disjunct: std::sync::Arc::new(disjunct),
                            index,
                        },
                    });
                }
            }
            None
        }
        Proposition::LessOrEqual(left, right) => {
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
            ) && decide_primitive(context, goal, PrimitiveJudgment::ClosedIntegerRelation)
                .is_ok()
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                });
            }
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                    | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
            ) && decide_primitive(context, goal, PrimitiveJudgment::IntegerCarrierBound).is_ok()
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
                });
            }
            if left == right
                && left
                    .scalar_type()
                    .as_integer()
                    .is_some_and(|integer| !integer.is_address())
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                if decide_primitive(context, &equality, PrimitiveJudgment::ReflexiveEquality)
                    .is_ok()
                {
                    return Some(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::IntegerOrderWeakening {
                            relation: std::sync::Arc::new(ProofNode {
                                conclusion: equality,
                                rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                            }),
                        },
                    });
                }
            }
            None
        }
        Proposition::LessThan(ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. }) => {
            decide_primitive(context, goal, PrimitiveJudgment::ClosedIntegerRelation)
                .ok()
                .map(|()| ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                })
        }
        Proposition::Falsehood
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

const DIRECT_PREMISE_EMPTY_SLOT: u32 = u32::MAX;
const DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH: u8 = 16;
const DIRECT_PREMISE_INDEX_MIN_LEAVES: usize = 16;

fn should_index_direct_premises(goal: &Proposition) -> bool {
    count_conjunction_leaves_bounded(goal, 0, DIRECT_PREMISE_INDEX_MIN_LEAVES)
        >= DIRECT_PREMISE_INDEX_MIN_LEAVES
}

fn count_conjunction_leaves_bounded(goal: &Proposition, depth: u8, limit: usize) -> usize {
    if limit == 0 {
        return 0;
    }
    let parts = match goal {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => parts,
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
        | Proposition::ModelSpecificWritten { .. } => return 1,
    };
    if depth >= 8 || parts.is_empty() {
        return 1;
    }
    let mut total = 0usize;
    for part in parts {
        total += count_conjunction_leaves_bounded(part, depth + 1, limit - total);
        if total >= limit {
            return limit;
        }
    }
    total
}

impl<'premise> DirectPremiseIndex<'premise> {
    pub(super) fn build(
        assumptions: PropositionSlice<'premise>,
        axioms: &'premise [Proposition],
    ) -> Self {
        let mut total_entries = 0usize;
        let mut total_leaf_entries = 0usize;
        let mut total_equalities = 0usize;
        for premise in assumptions.iter() {
            Self::count_entries(
                premise,
                0,
                &mut total_entries,
                &mut total_leaf_entries,
                &mut total_equalities,
            );
        }
        for premise in axioms {
            Self::count_entries(
                premise,
                0,
                &mut total_entries,
                &mut total_leaf_entries,
                &mut total_equalities,
            );
        }
        let proposition_capacity = if total_leaf_entries == 0 {
            0
        } else {
            total_leaf_entries
                .saturating_mul(2)
                .max(16)
                .next_power_of_two()
        };
        let symmetric_capacity = if total_equalities == 0 {
            0
        } else {
            total_equalities
                .saturating_mul(2)
                .max(16)
                .next_power_of_two()
        };
        let mut index = Self {
            entries: Vec::with_capacity(total_entries),
            proposition_slots: vec![DIRECT_PREMISE_EMPTY_SLOT; proposition_capacity],
            symmetric_equal_slots: vec![DIRECT_PREMISE_EMPTY_SLOT; symmetric_capacity],
        };
        for (premise_index, premise) in assumptions.iter().enumerate() {
            index.record_premise(
                premise,
                DIRECT_PREMISE_EMPTY_SLOT,
                premise_index as u32,
                0,
                true,
            );
        }
        for (premise_index, premise) in axioms.iter().enumerate() {
            index.record_premise(
                premise,
                DIRECT_PREMISE_EMPTY_SLOT,
                premise_index as u32,
                0,
                false,
            );
        }
        index
    }

    fn count_entries(
        proposition: &Proposition,
        depth: u8,
        total_entries: &mut usize,
        total_leaf_entries: &mut usize,
        total_equalities: &mut usize,
    ) {
        *total_entries += 1;
        if let Proposition::Conjunction(parts) = proposition {
            if depth < DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH {
                for part in parts {
                    Self::count_entries(
                        part,
                        depth + 1,
                        total_entries,
                        total_leaf_entries,
                        total_equalities,
                    );
                }
            }
            return;
        }
        *total_leaf_entries += 1;
        if matches!(proposition, Proposition::Equal(..)) {
            *total_equalities += 1;
        }
    }

    fn record_premise(
        &mut self,
        proposition: &'premise Proposition,
        parent: u32,
        index_or_conjunct: u32,
        depth: u8,
        is_assumption: bool,
    ) {
        // Conjunctions act purely as parent pointers for `ConjunctionElimination`;
        // skipping their outer hash keeps indexing strictly O(total leaves) even
        // on deeply nested conjunctions.
        if let Proposition::Conjunction(parts) = proposition {
            if depth < DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH && !parts.is_empty() {
                let entry_index = self.entries.len() as u32;
                self.entries.push(DirectPremiseEntry {
                    hash: 0,
                    proposition,
                    parent,
                    index_or_conjunct,
                    is_assumption,
                    built_node: None,
                });
                for (conjunct, part) in parts.iter().enumerate() {
                    self.record_premise(
                        part,
                        entry_index,
                        conjunct as u32,
                        depth + 1,
                        is_assumption,
                    );
                }
            }
            return;
        }

        if self.proposition_slots.is_empty() {
            return;
        }
        let hash = arena::BuildIndexHasher.hash_one(proposition);
        let mask = self.proposition_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.proposition_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                break;
            }
            let entry = &self.entries[slot_entry as usize];
            if entry.hash == hash && entry.proposition == proposition {
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }

        let entry_index = self.entries.len() as u32;
        self.entries.push(DirectPremiseEntry {
            hash,
            proposition,
            parent,
            index_or_conjunct,
            is_assumption,
            built_node: None,
        });
        self.proposition_slots[slot_index] = entry_index;

        if let Proposition::Equal(existing_left, existing_right) = proposition
            && !self.symmetric_equal_slots.is_empty()
        {
            let symmetric_hash = arena::BuildIndexHasher.hash_one((existing_right, existing_left));
            let symmetric_mask = self.symmetric_equal_slots.len() - 1;
            let mut symmetric_slot = (symmetric_hash as usize) & symmetric_mask;
            loop {
                let slot_entry = self.symmetric_equal_slots[symmetric_slot];
                if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                    self.symmetric_equal_slots[symmetric_slot] = entry_index;
                    break;
                }
                if let Proposition::Equal(recorded_left, recorded_right) =
                    self.entries[slot_entry as usize].proposition
                    && *recorded_left == *existing_left
                    && *recorded_right == *existing_right
                {
                    break;
                }
                symmetric_slot = (symmetric_slot + 1) & symmetric_mask;
            }
        }
    }

    pub(super) fn find_direct(&mut self, goal: &Proposition) -> Option<std::sync::Arc<ProofNode>> {
        if self.proposition_slots.is_empty() || matches!(goal, Proposition::Conjunction(_)) {
            return None;
        }
        let hash = arena::BuildIndexHasher.hash_one(goal);
        let mask = self.proposition_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.proposition_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                return None;
            }
            let entry = &self.entries[slot_entry as usize];
            if entry.hash == hash && entry.proposition == goal {
                return Some(self.materialize_shared(slot_entry as usize));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    pub(super) fn find_symmetric_equality(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<std::sync::Arc<ProofNode>> {
        if self.symmetric_equal_slots.is_empty() {
            return None;
        }
        let hash = arena::BuildIndexHasher.hash_one((left, right));
        let mask = self.symmetric_equal_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.symmetric_equal_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                return None;
            }
            if let Proposition::Equal(recorded_left, recorded_right) =
                self.entries[slot_entry as usize].proposition
                && *recorded_left == *right
                && *recorded_right == *left
            {
                return Some(self.materialize_shared(slot_entry as usize));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn materialize_shared(&mut self, entry_index: usize) -> std::sync::Arc<ProofNode> {
        if let Some(existing) = &self.entries[entry_index].built_node {
            return std::sync::Arc::clone(existing);
        }
        let parent = self.entries[entry_index].parent;
        let index_or_conjunct = self.entries[entry_index].index_or_conjunct as usize;
        let is_assumption = self.entries[entry_index].is_assumption;
        let conclusion = self.entries[entry_index].proposition.clone();
        let rule = if parent == DIRECT_PREMISE_EMPTY_SLOT {
            if is_assumption {
                ProofRule::Assumption {
                    index: index_or_conjunct,
                }
            } else {
                ProofRule::SemanticAxiom {
                    index: index_or_conjunct,
                }
            }
        } else {
            let conjunction = self.materialize_shared(parent as usize);
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct: index_or_conjunct,
            }
        };
        let built = std::sync::Arc::new(ProofNode { conclusion, rule });
        self.entries[entry_index].built_node = Some(std::sync::Arc::clone(&built));
        built
    }
}

pub(super) fn try_direct_proof_indexed(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    index: &mut DirectPremiseIndex<'_>,
    depth: u8,
) -> Option<std::sync::Arc<ProofNode>> {
    if let Some(proof) = index.find_direct(goal) {
        return Some(proof);
    }
    match goal {
        Proposition::Truth => Some(std::sync::Arc::new(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        })),
        Proposition::Equal(left, right) => {
            if left == right
                && decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality).is_ok()
            {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                }));
            }
            if let Some(equality) = index.find_symmetric_equality(left, right) {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::EqualitySymmetry { equality },
                }));
            }
            None
        }
        Proposition::IntegerMathEqual(left, right) if left == right => {
            decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality)
                .ok()
                .map(|()| {
                    std::sync::Arc::new(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                    })
                })
        }
        Proposition::Conjunction(parts) if depth < 8 && !parts.is_empty() => {
            let mut subproofs = Vec::with_capacity(parts.len());
            for part in parts {
                subproofs.push(try_direct_proof_indexed(
                    context,
                    part,
                    assumptions,
                    axioms,
                    index,
                    depth + 1,
                )?);
            }
            Some(std::sync::Arc::new(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ConjunctionIntroduction(subproofs),
            }))
        }
        Proposition::Conjunction(_) => find_direct_premise(goal, assumptions, true)
            .or_else(|| find_direct_premise(goal, PropositionSlice::Contiguous(axioms), false))
            .map(std::sync::Arc::new),
        Proposition::Disjunction(parts) if depth < 8 && !parts.is_empty() => {
            for (arm_index, part) in parts.iter().enumerate() {
                if let Some(disjunct) =
                    try_direct_proof_indexed(context, part, assumptions, axioms, index, depth + 1)
                {
                    return Some(std::sync::Arc::new(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::DisjunctionIntroduction {
                            disjunct,
                            index: arm_index,
                        },
                    }));
                }
            }
            None
        }
        Proposition::LessOrEqual(left, right) => {
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
            ) && decide_primitive(context, goal, PrimitiveJudgment::ClosedIntegerRelation)
                .is_ok()
            {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                }));
            }
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                    | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
            ) && decide_primitive(context, goal, PrimitiveJudgment::IntegerCarrierBound).is_ok()
            {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
                }));
            }
            if left == right
                && left
                    .scalar_type()
                    .as_integer()
                    .is_some_and(|integer| !integer.is_address())
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                if decide_primitive(context, &equality, PrimitiveJudgment::ReflexiveEquality)
                    .is_ok()
                {
                    return Some(std::sync::Arc::new(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::IntegerOrderWeakening {
                            relation: std::sync::Arc::new(ProofNode {
                                conclusion: equality,
                                rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                            }),
                        },
                    }));
                }
            }
            None
        }
        Proposition::LessThan(ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. }) => {
            decide_primitive(context, goal, PrimitiveJudgment::ClosedIntegerRelation)
                .ok()
                .map(|()| {
                    std::sync::Arc::new(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
                    })
                })
        }
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn find_direct_premise(
    goal: &Proposition,
    premises: PropositionSlice<'_>,
    is_assumption: bool,
) -> Option<ProofNode> {
    let mut path = Vec::new();
    for (index, premise) in premises.iter().enumerate() {
        let root_rule = if is_assumption {
            ProofRule::Assumption { index }
        } else {
            ProofRule::SemanticAxiom { index }
        };
        if premise == goal {
            return Some(ProofNode {
                conclusion: goal.clone(),
                rule: root_rule,
            });
        }
        if matches!(premise, Proposition::Conjunction(_)) {
            path.clear();
            if find_conjunction_path(premise, 0, &mut path, &|part| part == goal) {
                return Some(materialize_conjunction_path(
                    ProofNode {
                        conclusion: premise.clone(),
                        rule: root_rule,
                    },
                    &path,
                ));
            }
        }
    }
    None
}

fn find_conjunction_path<'a, F: Fn(&Proposition) -> bool>(
    current: &'a Proposition,
    depth: u8,
    path: &mut Vec<(usize, &'a Proposition)>,
    matches: &F,
) -> bool {
    if depth >= DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH {
        return false;
    }
    let Proposition::Conjunction(parts) = current else {
        return false;
    };
    for (conjunct, part) in parts.iter().enumerate() {
        path.push((conjunct, part));
        if matches(part)
            || (matches!(part, Proposition::Conjunction(_))
                && find_conjunction_path(part, depth + 1, path, matches))
        {
            return true;
        }
        path.pop();
    }
    false
}

fn materialize_conjunction_path(mut node: ProofNode, path: &[(usize, &Proposition)]) -> ProofNode {
    for &(conjunct, part) in path {
        node = ProofNode {
            conclusion: part.clone(),
            rule: ProofRule::ConjunctionElimination {
                conjunction: std::sync::Arc::new(node),
                conjunct,
            },
        };
    }
    node
}

pub(super) fn find_symmetric_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    premises: PropositionSlice<'_>,
    is_assumption: bool,
) -> Option<ProofNode> {
    let is_symmetric = |prop: &Proposition| {
        matches!(
            prop,
            Proposition::Equal(recorded_left, recorded_right)
                if recorded_left == right && recorded_right == left
        )
    };
    let mut path = Vec::new();
    for (index, premise) in premises.iter().enumerate() {
        let root_rule = if is_assumption {
            ProofRule::Assumption { index }
        } else {
            ProofRule::SemanticAxiom { index }
        };
        if is_symmetric(premise) {
            return Some(ProofNode {
                conclusion: premise.clone(),
                rule: root_rule,
            });
        }
        if matches!(premise, Proposition::Conjunction(_)) {
            path.clear();
            if find_conjunction_path(premise, 0, &mut path, &is_symmetric) {
                return Some(materialize_conjunction_path(
                    ProofNode {
                        conclusion: premise.clone(),
                        rule: root_rule,
                    },
                    &path,
                ));
            }
        }
    }
    None
}
