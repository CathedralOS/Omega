// Support for `search`: fixed-size leaf dispatch (`direct_leaf_proof`),
// direct-proof orchestration (`prove_direct`), and structural decomposition
// across every `Proposition` variant (`prove_structural`, `by_implication`).

use super::super::*;

impl<'a> Prover<'a> {
    /// Before allocating a search frame or building the premise graph, try
    /// only fixed-size leaves. Compound terms and wide literals can take work
    /// proportional to their size even to compare or clone.
    pub(in crate::proofs::prove) fn direct_leaf_proof(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        use ScalarTerm::{Integer, Value};
        match goal {
            Proposition::Truth => Some(primitive(Proposition::Truth, PrimitiveJudgment::Truth)),
            Proposition::LessOrEqual(Integer { .. }, Value { .. })
            | Proposition::LessOrEqual(Value { .. }, Integer { .. }) => {
                self.scalar_carrier_bound(goal)
            }
            Proposition::LessOrEqual(left @ Value { .. }, right @ Value { .. })
                if left == right
                    && left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(|integer| !integer.is_address()) =>
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                weaken(self.reflexive(equality)?).ok()
            }
            Proposition::Equal(Value { .. }, Value { .. })
            | Proposition::IntegerMathEqual(
                IntegerMathTerm::MathValue { .. },
                IntegerMathTerm::MathValue { .. },
            ) => self.reflexive_ref(goal),
            Proposition::Equal(Integer { .. }, Integer { .. })
            | Proposition::LessOrEqual(Integer { .. }, Integer { .. })
            | Proposition::LessThan(Integer { .. }, Integer { .. }) => self.closed_ref(goal),
            Proposition::Falsehood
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

    /// Zero-search O(1)-per-leaf proof check for a disjunction arm: matches
    /// exact facts, flipped equalities, reflexive/closed/carrier leaves, and
    /// conjunctions/disjunctions built from them without triggering linear
    /// arithmetic, transport, or contradiction search.
    fn direct_disjunct_proof(&mut self, part: &Proposition) -> Option<ProofNode> {
        if let Some(index) = self.exact_fact(part) {
            return Some(self.facts[index].proof(&self.facts));
        }
        if let Some(proof) = self.direct_leaf_proof(part) {
            return Some(proof);
        }
        match part {
            Proposition::Equal(left, right) => {
                if left == right {
                    return Some(primitive(
                        part.clone(),
                        PrimitiveJudgment::ReflexiveEquality,
                    ));
                }
                if let Some(index) =
                    self.exact_facts
                        .find_reversed_equal(&self.facts, left, right, self.activity)
                    && let Ok(flipped) = flip(self.facts[index].proof(&self.facts))
                {
                    return Some(flipped);
                }
                // Distinct SSA values can name the same literal (for example,
                // the starts of two adjacent ranges). Try the checked definitions
                // before searching other arms by integer antisymmetry.
                if let (ScalarTerm::Value { id: first, .. }, ScalarTerm::Value { id: second, .. }) =
                    (left, right)
                    && let Some(literal @ (ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_))) =
                        self.definition_rhs(*first)
                    && self.definition_rhs(*second) == Some(literal)
                {
                    self.select_denotation_inputs(part, false);
                    let target = self.selected_denotation_only(part, false)?;
                    let premise = self.direct_leaf_proof(&target)?;
                    return Some(self.transport_selected(part.clone(), Arc::new(premise), false));
                }
                None
            }
            Proposition::Conjunction(conjuncts) => {
                let mut proofs = Vec::with_capacity(conjuncts.len());
                for conjunct in conjuncts {
                    proofs.push(Arc::new(self.direct_disjunct_proof(conjunct)?));
                }
                Some(node(
                    part.clone(),
                    ProofRule::ConjunctionIntroduction(proofs),
                ))
            }
            Proposition::Disjunction(subparts) => {
                for (index, subpart) in subparts.iter().enumerate() {
                    if let Some(disjunct) = self.direct_disjunct_proof(subpart) {
                        return Some(node(
                            part.clone(),
                            ProofRule::DisjunctionIntroduction {
                                disjunct: Arc::new(disjunct),
                                index,
                            },
                        ));
                    }
                }
                None
            }
            Proposition::LessOrEqual(left, right) => self
                .exact_facts
                .find_less_than(&self.facts, left, right, self.activity)
                .and_then(|fact| weaken_arc(self.facts[fact].proof_arc(&self.facts)).ok()),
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

    fn is_trivially_contradicted_atom(&self, proposition: &Proposition) -> bool {
        if self.has_implications && self.exact_facts.has_negation(&self.facts, proposition) {
            return true;
        }
        if let Proposition::Implication {
            premise,
            conclusion,
        } = proposition
            && matches!(conclusion.as_ref(), Proposition::Falsehood)
            && self
                .exact_facts
                .contains_without_accounting(&self.facts, premise)
        {
            return true;
        }
        match proposition {
            Proposition::Falsehood => true,
            Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
                ScalarTerm::Boolean(expected),
            )
            | Proposition::Equal(
                ScalarTerm::Boolean(expected),
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
            ) => matches!(
                self.definition_rhs(*id),
                Some(ScalarTerm::Boolean(actual)) if *actual != *expected
            ),
            Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
                literal @ semantic_vocabulary::scalar_integer_literal!(),
            )
            | Proposition::Equal(
                literal @ semantic_vocabulary::scalar_integer_literal!(),
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
            ) => {
                let Some(rhs) = self.definition_rhs(*id) else {
                    return false;
                };
                match (literal.integer_value(), rhs.integer_value()) {
                    (Some((lit_ty, lit_val)), Some((def_ty, def_val)))
                        if lit_ty == *expected_type && def_ty == *expected_type =>
                    {
                        expected_type.compare(lit_val, def_val) != Some(Ordering::Equal)
                    }
                    _ => false,
                }
            }
            Proposition::LessThan(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
                literal @ semantic_vocabulary::scalar_integer_literal!(),
            ) => {
                let Some(rhs) = self.definition_rhs(*id) else {
                    return false;
                };
                match (rhs.integer_value(), literal.integer_value()) {
                    (Some((def_ty, def_val)), Some((lit_ty, lit_val)))
                        if def_ty == *expected_type && lit_ty == *expected_type =>
                    {
                        matches!(
                            expected_type.compare(def_val, lit_val),
                            Some(Ordering::Equal | Ordering::Greater)
                        )
                    }
                    _ => false,
                }
            }
            Proposition::LessThan(
                literal @ semantic_vocabulary::scalar_integer_literal!(),
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
            ) => {
                let Some(rhs) = self.definition_rhs(*id) else {
                    return false;
                };
                match (literal.integer_value(), rhs.integer_value()) {
                    (Some((lit_ty, lit_val)), Some((def_ty, def_val)))
                        if lit_ty == *expected_type && def_ty == *expected_type =>
                    {
                        matches!(
                            expected_type.compare(lit_val, def_val),
                            Some(Ordering::Equal | Ordering::Greater)
                        )
                    }
                    _ => false,
                }
            }
            Proposition::LessOrEqual(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
                literal @ semantic_vocabulary::scalar_integer_literal!(),
            ) => {
                let Some(rhs) = self.definition_rhs(*id) else {
                    return false;
                };
                match (rhs.integer_value(), literal.integer_value()) {
                    (Some((def_ty, def_val)), Some((lit_ty, lit_val)))
                        if def_ty == *expected_type && lit_ty == *expected_type =>
                    {
                        expected_type.compare(def_val, lit_val) == Some(Ordering::Greater)
                    }
                    _ => false,
                }
            }
            Proposition::LessOrEqual(
                literal @ semantic_vocabulary::scalar_integer_literal!(),
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(expected_type),
                },
            ) => {
                let Some(rhs) = self.definition_rhs(*id) else {
                    return false;
                };
                match (literal.integer_value(), rhs.integer_value()) {
                    (Some((lit_ty, lit_val)), Some((def_ty, def_val)))
                        if lit_ty == *expected_type && def_ty == *expected_type =>
                    {
                        expected_type.compare(lit_val, def_val) == Some(Ordering::Greater)
                    }
                    _ => false,
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } if matches!(conclusion.as_ref(), Proposition::Falsehood) => match premise.as_ref() {
                Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                    ScalarTerm::Boolean(expected),
                )
                | Proposition::Equal(
                    ScalarTerm::Boolean(expected),
                    ScalarTerm::Value {
                        id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                ) => matches!(
                    self.definition_rhs(*id),
                    Some(ScalarTerm::Boolean(actual)) if *actual == *expected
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
            },
            Proposition::Truth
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
            | Proposition::ModelSpecificWritten { .. } => false,
        }
    }

    pub(in crate::proofs::prove) fn is_trivially_contradicted_arm(
        &self,
        arm: &Proposition,
    ) -> bool {
        match arm {
            Proposition::Conjunction(conjuncts) => conjuncts
                .iter()
                .any(|conjunct| self.is_trivially_contradicted_atom(conjunct)),
            other @ Proposition::Truth
            | other @ Proposition::Falsehood
            | other @ Proposition::Atom(_)
            | other @ Proposition::CpuSupports(_)
            | other @ Proposition::Equal(..)
            | other @ Proposition::LessThan(..)
            | other @ Proposition::LessOrEqual(..)
            | other @ Proposition::IntegerMathEqual(..)
            | other @ Proposition::IntegerMathLessThan(..)
            | other @ Proposition::IntegerMathLessOrEqual(..)
            | other @ Proposition::IeeeFloatComparison { .. }
            | other @ Proposition::ScalarIeeeFloatComparison { .. }
            | other @ Proposition::StructuralCaseMembership { .. }
            | other @ Proposition::Disjunction(_)
            | other @ Proposition::Implication { .. }
            | other @ Proposition::ContentConservation(_)
            | other @ Proposition::FloatIntegerConversion(_)
            | other @ Proposition::IeeeFloatIntegerExact { .. }
            | other @ Proposition::IntegerIeeeFloatExact { .. }
            | other @ Proposition::DeclarationIdentity(_)
            | other @ Proposition::IsMere(_)
            | other @ Proposition::Squash(_)
            | other @ Proposition::Boxed(_)
            | other @ Proposition::Universal { .. }
            | other @ Proposition::PortWritten { .. }
            | other @ Proposition::ModelSpecificWritten { .. } => {
                self.is_trivially_contradicted_atom(other)
            }
        }
    }

    pub(in crate::proofs::prove) fn scalar_carrier_bound(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !may_be_integer_carrier_bound(goal) {
            return None;
        }
        let judgment = PrimitiveJudgment::IntegerCarrierBound;
        decide_primitive(self.context, goal, judgment).ok()?;
        Some(primitive(goal.clone(), judgment))
    }

    pub(in crate::proofs::prove) fn prove_direct(
        &mut self,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        // Proving Falsehood already asks whether these premises contradict.
        // An implication's antecedent cannot usefully restart that same search;
        // the outer goal still tries its ordinary cases and contradiction pass.
        let refuting = self.refuting;
        self.refuting |= matches!(goal, Proposition::Falsehood);
        let result = self.prove_structural(goal).or_else(|detail| {
            self.by_normalized_integer_fact(goal)
                .or_else(|| self.order_with_carrier_bounds(goal))
                .or_else(|| self.equivalent_integer_equality(goal))
                .or_else(|| self.by_implication(goal))
                // `prove_structural` already tried `by_transport` for
                // mathematical integer relations and non-address integer
                // equalities before returning `Err`.
                .or_else(|| {
                    let already_tried = match goal {
                        Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..) => true,
                        Proposition::Equal(left, right) => {
                            left.scalar_type() == right.scalar_type()
                                && left
                                    .scalar_type()
                                    .as_integer()
                                    .is_some_and(|integer| !integer.is_address())
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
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
                        | Proposition::ModelSpecificWritten { .. } => false,
                    };
                    if already_tried {
                        return None;
                    }
                    self.by_transport(goal)
                })
                .ok_or(detail)
        });
        self.refuting = refuting;
        result
    }

    /// An equality with one known endpoint may need the arithmetic at the other
    /// endpoint evaluated under checked scalar definitions or literal bounds.
    pub(in crate::proofs::prove) fn equivalent_integer_equality(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (left, right) = wrapping_equality_terms(goal)?;
        for index in 0..self.facts.len() {
            let Some((first, second, known_first)) =
                missing_equality(left, right, self.facts[index].proposition())
            else {
                continue;
            };
            let bridge = Proposition::Equal(first.clone(), second.clone());
            let Some(bridge) = self
                .closed_ref(&bridge)
                .or_else(|| self.landed_transport(&bridge, true))
            else {
                continue;
            };
            let known = self.facts[index].proof_arc(&self.facts);
            let bridge = Arc::new(bridge);
            let (left_equals_middle, middle_equals_right) = if known_first {
                (known, bridge)
            } else {
                (bridge, known)
            };
            return Some(node(
                goal.clone(),
                ProofRule::EqualityTransitivity {
                    left_equals_middle,
                    middle_equals_right,
                },
            ));
        }
        // A recursive call's equality may use the successor operands at both
        // endpoints. Substitute their checked definitions in the implication
        // before asking the modular arithmetic kernel to compare the equations.
        for index in 0..self.facts.len() {
            let fact = self.facts[index].proposition();
            let (fact, condition) = match fact {
                Proposition::Implication {
                    premise,
                    conclusion,
                } => (conclusion.as_ref(), Some(premise)),
                fact @ Proposition::Truth
                | fact @ Proposition::Falsehood
                | fact @ Proposition::Atom(_)
                | fact @ Proposition::CpuSupports(_)
                | fact @ Proposition::Equal(..)
                | fact @ Proposition::LessThan(..)
                | fact @ Proposition::LessOrEqual(..)
                | fact @ Proposition::IntegerMathEqual(..)
                | fact @ Proposition::IntegerMathLessThan(..)
                | fact @ Proposition::IntegerMathLessOrEqual(..)
                | fact @ Proposition::IeeeFloatComparison { .. }
                | fact @ Proposition::ScalarIeeeFloatComparison { .. }
                | fact @ Proposition::StructuralCaseMembership { .. }
                | fact @ Proposition::Conjunction(_)
                | fact @ Proposition::Disjunction(_)
                | fact @ Proposition::ContentConservation(_)
                | fact @ Proposition::FloatIntegerConversion(_)
                | fact @ Proposition::IeeeFloatIntegerExact { .. }
                | fact @ Proposition::IntegerIeeeFloatExact { .. }
                | fact @ Proposition::DeclarationIdentity(_)
                | fact @ Proposition::IsMere(_)
                | fact @ Proposition::Squash(_)
                | fact @ Proposition::Boxed(_)
                | fact @ Proposition::Universal { .. }
                | fact @ Proposition::PortWritten { .. }
                | fact @ Proposition::ModelSpecificWritten { .. } => (fact, None),
            };
            if wrapping_equality_terms(fact).is_none() {
                continue;
            }
            let condition = condition.cloned();
            let implication = Proposition::Implication {
                premise: Box::new(fact.clone()),
                conclusion: Box::new(goal.clone()),
            };
            let Some(target) = self.transported_goal(&implication) else {
                continue;
            };
            let Some(proof) = self.closed(target) else {
                continue;
            };
            let proof = if proof.conclusion == implication {
                proof
            } else {
                let equalities = self
                    .transport
                    .selected
                    .iter()
                    .map(|&position| self.facts[self.equations[position]].proof_arc(&self.facts))
                    .collect();
                node(
                    implication,
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(proof),
                        equalities,
                    },
                )
            };
            let mut known = self.facts[index].proof(&self.facts);
            if let Some(condition) = condition {
                let Ok(premise) = self.prove_direct_subgoal(&condition) else {
                    continue;
                };
                let Proposition::Implication { conclusion, .. } = &known.conclusion else {
                    unreachable!()
                };
                known = node(
                    *conclusion.clone(),
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(known),
                        premise: Arc::new(premise),
                    },
                );
            }
            return Some(node(
                goal.clone(),
                ProofRule::ImplicationElimination {
                    implication: Arc::new(proof),
                    premise: Arc::new(known),
                },
            ));
        }
        None
    }

    /// A checked constant difference can refute an equality even when a loop
    /// formal has no single value. Evaluating free integers at zero proposes
    /// an offset. The kernel must prove that offset for all permitted values
    /// and check the equality that connects it to the original goal.
    pub(crate) fn proves_modular_offset(&mut self, goal: &Proposition) -> bool {
        let (goal, condition) = match goal {
            Proposition::Implication {
                premise,
                conclusion,
            } => (conclusion.as_ref(), Some(premise)),
            goal @ Proposition::Truth
            | goal @ Proposition::Falsehood
            | goal @ Proposition::Atom(_)
            | goal @ Proposition::CpuSupports(_)
            | goal @ Proposition::Equal(..)
            | goal @ Proposition::LessThan(..)
            | goal @ Proposition::LessOrEqual(..)
            | goal @ Proposition::IntegerMathEqual(..)
            | goal @ Proposition::IntegerMathLessThan(..)
            | goal @ Proposition::IntegerMathLessOrEqual(..)
            | goal @ Proposition::IeeeFloatComparison { .. }
            | goal @ Proposition::ScalarIeeeFloatComparison { .. }
            | goal @ Proposition::StructuralCaseMembership { .. }
            | goal @ Proposition::Conjunction(_)
            | goal @ Proposition::Disjunction(_)
            | goal @ Proposition::ContentConservation(_)
            | goal @ Proposition::FloatIntegerConversion(_)
            | goal @ Proposition::IeeeFloatIntegerExact { .. }
            | goal @ Proposition::IntegerIeeeFloatExact { .. }
            | goal @ Proposition::DeclarationIdentity(_)
            | goal @ Proposition::IsMere(_)
            | goal @ Proposition::Squash(_)
            | goal @ Proposition::Boxed(_)
            | goal @ Proposition::Universal { .. }
            | goal @ Proposition::PortWritten { .. }
            | goal @ Proposition::ModelSpecificWritten { .. } => (goal, None),
        };
        let Some((left, right)) = wrapping_equality_terms(goal) else {
            return false;
        };
        let Some(carrier) = left.scalar_type().as_integer() else {
            return false;
        };
        if carrier.is_address()
            || carrier.bits().is_none()
            || right.scalar_type() != left.scalar_type()
            || !self.assumptions.local.is_empty()
        {
            return false;
        }
        let zero = ScalarTerm::Integer {
            scalar_type: carrier,
            value: carrier.zero(),
        };
        for index in 0..self.facts.len() {
            let Some((first, second, _)) =
                missing_equality(left, right, self.facts[index].proposition())
            else {
                continue;
            };
            let difference = ScalarTerm::WrappingIntegerSubtract {
                scalar_type: carrier,
                left: Box::new(first.clone()),
                right: Box::new(second.clone()),
            };
            let trial = Proposition::Equal(difference.clone(), zero.clone());
            let normalized = self
                .landed_denotation(&trial, true)
                .map(|(target, _)| target)
                .unwrap_or(trial);
            let Some((first, second)) = normalized.as_equal() else {
                continue;
            };
            let residual = if first == &zero {
                second
            } else if second == &zero {
                first
            } else {
                continue;
            };
            let Some((_, offset)) =
                terminal_semantics::inhabitation::known_scalar_value_with(residual, |id| {
                    let value_type = self.values.scalar_type(id)?;
                    Some((value_type, value_type.as_integer()?.zero()))
                })
            else {
                continue;
            };
            if offset == carrier.zero() {
                continue;
            }
            let relation = Proposition::Equal(
                difference,
                ScalarTerm::Integer {
                    scalar_type: carrier,
                    value: offset,
                },
            );
            let Some(proof) = self
                .closed_ref(&relation)
                .or_else(|| self.landed_transport(&relation, true))
            else {
                continue;
            };
            let fact = self.facts[index].proof(&self.facts);
            let original_assumptions = self.assumptions.original.to_cow();
            let original_axioms = self.contiguous_axioms();
            if [&proof, &fact].into_iter().all(|node| {
                proof_admission::accept_proof_evidence(
                    self.context,
                    &node.conclusion,
                    &original_assumptions,
                    original_axioms,
                    node,
                )
                .is_ok()
            }) {
                // A false conclusion refutes an implication only on a path
                // where its premise holds, including argument formation.
                return !condition.is_some_and(|condition| {
                    !self.prove_direct_subgoal(condition).is_ok_and(|proof| {
                        proof_admission::accept_proof_evidence(
                            self.context,
                            condition,
                            &original_assumptions,
                            self.contiguous_axioms(),
                            &proof,
                        )
                        .is_ok()
                    })
                });
            }
        }
        false
    }

    /// Mixed comparisons are mathematical orders. A fixed-carrier obligation
    /// may therefore have exactly the same operands as an admitted math fact.
    pub(in crate::proofs::prove) fn by_normalized_integer_fact(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let alternate = proof_admission::lift_fixed_integer_relation(goal)
            .or_else(|| lower_integer_math_relation(goal))?;
        let index = self.exact_fact(&alternate)?;
        Some(proof_admission::restate_integer_relation(
            goal.clone(),
            self.facts[index].proof(&self.facts),
            self.assumptions.len(),
        ))
    }

    pub(in crate::proofs::prove) fn prove_structural(
        &mut self,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        if let Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) = goal {
            if let Some(proof) = self.closed_ref(goal) {
                return Ok(proof);
            }
            if let Some(proof) = self.scalar_carrier_bound(goal) {
                return Ok(proof);
            }
            if matches!(goal, Proposition::LessOrEqual(..))
                && let Some(fact) =
                    self.exact_facts
                        .find_less_than(&self.facts, left, right, self.activity)
                && let Ok(weakened) = weaken_arc(self.facts[fact].proof_arc(&self.facts))
            {
                return Ok(weakened);
            }
        }

        if let Some(proof) = self
            .premise_order(goal)
            .or_else(|| self.order_through_cast(goal))
        {
            return Ok(proof);
        }
        match goal {
            Proposition::Truth => Ok(primitive(Proposition::Truth, PrimitiveJudgment::Truth)),
            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                self.float_meaning(goal)
            }
            Proposition::DeclarationIdentity(clause) if clause.is_byte_contents() => {
                self.byte_contents(goal)
            }
            Proposition::DeclarationIdentity(identity) => {
                let (.., left, right) = identity
                    .integer_subjects()
                    .ok_or("a typed Identity needs mathematical evidence")?;
                let comparison = identity
                    .true_integer_comparison()
                    .ok_or("identity has no builtin comparison")?;
                let equality = self.prove(&Proposition::Equal(left.clone(), right.clone()))?;
                let truth = node(
                    comparison,
                    ProofRule::PredicateDenotation {
                        premise: Arc::new(equality),
                    },
                );
                Ok(node(
                    goal.clone(),
                    ProofRule::PredicateDenotation {
                        premise: Arc::new(truth),
                    },
                ))
            }
            Proposition::Falsehood => Err("the goal is false"),
            Proposition::Conjunction(parts) => {
                (|| -> Result<ProofNode, Unproven> {
                    // When case splitting is enabled over multiple conjuncts, run a
                    // cheap direct pass first. If any unproved conjunct already has
                    // a scalar counterexample, reject the conjunction immediately
                    // instead of spending case splits on earlier conjuncts.
                    if self.case_split && parts.len() >= 2 {
                        let mut proofs: Vec<Option<ProofNode>> = vec![None; parts.len()];
                        let mut unproved: Vec<(usize, Unproven)> = Vec::new();
                        self.case_split = false;
                        for (index, part) in parts.iter().enumerate() {
                            match self.prove(part) {
                                Ok(proof) => proofs[index] = Some(proof),
                                Err(reason) => {
                                    unproved.push((index, reason));
                                    if self.steps_exhausted {
                                        break;
                                    }
                                }
                            }
                        }
                        self.case_split = true;
                        if unproved.is_empty() {
                            return Ok(node(
                                goal.clone(),
                                ProofRule::ConjunctionIntroduction(
                                    proofs
                                        .into_iter()
                                        .map(|proof| Arc::new(proof.unwrap()))
                                        .collect(),
                                ),
                            ));
                        }
                        if self.steps_exhausted {
                            return Err(STEPS_EXHAUSTED);
                        }
                        if !unproved.is_empty()
                            && self.assumptions.local.is_empty()
                            && (!self.bound_facts().all_disjunctions().is_empty() || !self.branch)
                        {
                            let remaining_goals: Vec<&Proposition> =
                                unproved.iter().map(|&(index, _)| &parts[index]).collect();
                            if self.has_any_scalar_counterexample(&remaining_goals) {
                                self.found_scalar_counterexample = true;
                                return Err(unproved[0].1);
                            }
                        }
                        // Failed partial conjunction proofs are discarded; return any
                        // combinations spent by earlier conjuncts so an outer split
                        // can share one case tree across the whole conjunction.
                        // If the very first conjunct exhausted the entire `before`
                        // budget on its own, no shared split over the full
                        // conjunction can succeed either — keep `case_combinations_exhausted`
                        // only when an earlier conjunct actually spent combinations.
                        let before = self.remaining_case_combinations;
                        let mut any_spent = false;
                        self.conjunction_spent_combinations = false;
                        // When 2+ conjuncts remain unproved and disjunctions are in
                        // scope, try proving overlapping conjuncts under a single
                        // shared split so we build one branch frame and one
                        // `DisjunctionElimination` tree instead of repeating the
                        // same split once per conjunct.
                        if unproved.len() >= 2 && !self.bound_facts().all_disjunctions().is_empty()
                        {
                            let first_goal = &parts[unproved[0].0];
                            if let Some(shared_plan) =
                                self.try_shared_conjunction_split(parts, &unproved, first_goal)
                            {
                                let (covered_indices, shared_proof) = shared_plan;
                                if covered_indices.len() == parts.len() {
                                    return Ok(shared_proof);
                                }
                                let shared_arc = Arc::new(shared_proof);
                                for (conjunct_pos, &part_index) in
                                    covered_indices.iter().enumerate()
                                {
                                    proofs[part_index] = Some(node(
                                        parts[part_index].clone(),
                                        ProofRule::ConjunctionElimination {
                                            conjunction: Arc::clone(&shared_arc),
                                            conjunct: conjunct_pos,
                                        },
                                    ));
                                }
                                any_spent |= self.remaining_case_combinations < before;
                                unproved.retain(|&(idx, _)| proofs[idx].is_none());
                            }
                        }
                        for (index, _) in unproved {
                            let before_part = self.remaining_case_combinations;
                            match self.prove(&parts[index]) {
                                Ok(proof) => {
                                    any_spent |= self.remaining_case_combinations < before_part;
                                    proofs[index] = Some(proof);
                                }
                                Err(reason) => {
                                    self.remaining_case_combinations = before;
                                    self.conjunction_spent_combinations = any_spent;
                                    return Err(reason);
                                }
                            }
                        }
                        return Ok(node(
                            goal.clone(),
                            ProofRule::ConjunctionIntroduction(
                                proofs
                                    .into_iter()
                                    .map(|proof| Arc::new(proof.unwrap()))
                                    .collect(),
                            ),
                        ));
                    }
                    // Failed partial conjunction proofs are discarded; return any
                    // combinations spent by earlier conjuncts so an outer split
                    // can share one case tree across the whole conjunction.
                    // Prove atomic conjuncts before compound ones (`Conjunction`,
                    // `Disjunction`, `Implication`) so a wrong disjunct fails fast
                    // on a cheap scalar relation instead of expanding nested
                    // disjunctions first.
                    if !self.case_split
                        && parts.len() >= 2
                        && parts.iter().any(|part| {
                            self.is_trivially_contradicted_atom(part)
                                && self.exact_fact(part).is_none()
                        })
                    {
                        return Err("conjunct contradicted by known literal definition");
                    }
                    let before = self.remaining_case_combinations;
                    let has_compound = parts.len() >= 2
                        && parts.iter().any(|part| {
                            matches!(
                                part,
                                Proposition::Conjunction(_)
                                    | Proposition::Disjunction(_)
                                    | Proposition::Implication { .. }
                            )
                        });
                    let proofs = if has_compound {
                        let mut slots: Vec<Option<Arc<ProofNode>>> = vec![None; parts.len()];
                        for compound in [false, true] {
                            for (index, part) in parts.iter().enumerate() {
                                let is_compound = matches!(
                                    part,
                                    Proposition::Conjunction(_)
                                        | Proposition::Disjunction(_)
                                        | Proposition::Implication { .. }
                                );
                                if is_compound != compound {
                                    continue;
                                }
                                match self.prove(part) {
                                    Ok(proof) => slots[index] = Some(Arc::new(proof)),
                                    Err(reason) => {
                                        self.remaining_case_combinations = before;
                                        return Err(reason);
                                    }
                                }
                            }
                        }
                        slots.into_iter().map(Option::unwrap).collect()
                    } else {
                        let mut proofs = Vec::with_capacity(parts.len());
                        for part in parts {
                            match self.prove(part) {
                                Ok(proof) => proofs.push(Arc::new(proof)),
                                Err(reason) => {
                                    self.remaining_case_combinations = before;
                                    return Err(reason);
                                }
                            }
                        }
                        proofs
                    };
                    Ok(node(
                        goal.clone(),
                        ProofRule::ConjunctionIntroduction(proofs),
                    ))
                })()
            }
            Proposition::Disjunction(parts) => {
                (|| -> Result<ProofNode, Unproven> {
                    // Fast O(1) direct-match pre-pass: an arrival edge proving a wide
                    // join disjunction typically matches its own arm directly by exact
                    // facts and reflexive/closed leaves without running full search
                    // (linear arithmetic, antisymmetry, transport) on earlier arms.
                    if parts.len() >= 2 {
                        for (index, part) in parts.iter().enumerate() {
                            if let Some(disjunct) = self.direct_disjunct_proof(part) {
                                return Ok(node(
                                    goal.clone(),
                                    ProofRule::DisjunctionIntroduction {
                                        disjunct: Arc::new(disjunct),
                                        index,
                                    },
                                ));
                            }
                        }
                    }
                    // If a premise already states a disjunction of this arity, try
                    // exact equality transport before proving each arm individually
                    // (avoids burning search on renamed carried disjunctions).
                    if parts.len() >= 2
                        && self.exact_facts.has_disjunction_of_len(parts.len())
                        && let Some(proof) = self.fast_transport_exact(goal)
                    {
                        return Ok(proof);
                    }
                    // Try direct introduction for every alternative before
                    // splitting the premises for the whole disjunction, attempting
                    // live arms ahead of arms directly contradicted by a literal
                    // definition so a winning arm does not starve behind dead ones.
                    let case_split = std::mem::replace(&mut self.case_split, false);
                    let mut last = "no disjunct is provable";
                    let mut deferred_indices: Vec<usize> = Vec::new();
                    if parts.len() >= 3 {
                        let mut live_scored: Vec<(u32, usize)> = Vec::with_capacity(parts.len());
                        for (index, part) in parts.iter().enumerate() {
                            if self.is_trivially_contradicted_arm(part) {
                                deferred_indices.push(index);
                                continue;
                            }
                            let score = self.disjunction_arm_match_score(part);
                            live_scored.push((score, index));
                        }
                        if live_scored.len() > 1 && live_scored.iter().any(|&(score, _)| score > 0)
                        {
                            live_scored
                                .sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                        }
                        for (_, index) in live_scored {
                            match self.prove(&parts[index]) {
                                Ok(disjunct) => {
                                    self.case_split = case_split;
                                    return Ok(node(
                                        goal.clone(),
                                        ProofRule::DisjunctionIntroduction {
                                            disjunct: Arc::new(disjunct),
                                            index,
                                        },
                                    ));
                                }
                                Err(reason) => {
                                    last = reason;
                                    if self.steps_exhausted {
                                        break;
                                    }
                                }
                            }
                        }
                    } else {
                        for (index, part) in parts.iter().enumerate() {
                            if parts.len() >= 2 && self.is_trivially_contradicted_arm(part) {
                                deferred_indices.push(index);
                                continue;
                            }
                            match self.prove(part) {
                                Ok(disjunct) => {
                                    self.case_split = case_split;
                                    return Ok(node(
                                        goal.clone(),
                                        ProofRule::DisjunctionIntroduction {
                                            disjunct: Arc::new(disjunct),
                                            index,
                                        },
                                    ));
                                }
                                Err(reason) => {
                                    last = reason;
                                    if self.steps_exhausted {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    // When the outer goal permits splitting, `prove_goal` follows
                    // a failed direct pass with `split` and `unreachable(goal)` so
                    // inconsistent contexts still close via `ex_falso` without
                    // spending direct search on arms already contradicted by known
                    // literal definitions.
                    if !self.steps_exhausted && !case_split {
                        for index in deferred_indices {
                            match self.prove(&parts[index]) {
                                Ok(disjunct) => {
                                    self.case_split = case_split;
                                    return Ok(node(
                                        goal.clone(),
                                        ProofRule::DisjunctionIntroduction {
                                            disjunct: Arc::new(disjunct),
                                            index,
                                        },
                                    ));
                                }
                                Err(reason) => {
                                    last = reason;
                                    if self.steps_exhausted {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    self.case_split = case_split;
                    // Before handing the entire disjunction to `prove_goal`'s outer
                    // split (which unions subjects across every arm, including dead
                    // arms), try case-splitting an arm that carries a reflexive
                    // `value == value` match (such as an arrival edge's own join arm).
                    // Because that arm names only its own subjects, `split_candidate`
                    // targets the exact dominating disjunctions needed to prove it.
                    if case_split
                        && self.active_cuts.is_empty()
                        && !self.in_disjunct_arm_split
                        && !self.steps_exhausted
                        && parts.len() >= 2
                        && !self.bound_facts().all_disjunctions().is_empty()
                    {
                        fn has_reflexive_value_equality(proposition: &Proposition) -> bool {
                            match proposition {
                                Proposition::Equal(
                                    ScalarTerm::Value { id: left_id, .. },
                                    ScalarTerm::Value { id: right_id, .. },
                                ) => left_id == right_id,
                                Proposition::Conjunction(conjuncts) => {
                                    conjuncts.iter().any(has_reflexive_value_equality)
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

                        let saved_case_exhausted = self.case_combinations_exhausted;
                        let saved_subgoal_case_exhausted = self.subgoal_case_exhausted;
                        let saved_found_ce = self.found_scalar_counterexample;
                        let saved_child_ce = self.child_counterexample_for_goal;
                        let mut candidates = parts
                            .iter()
                            .enumerate()
                            .filter_map(|(index, part)| {
                                if !has_reflexive_value_equality(part)
                                    || self.is_trivially_contradicted_arm(part)
                                {
                                    return None;
                                }
                                Some((
                                    std::cmp::Reverse(self.disjunction_arm_match_score(part)),
                                    index,
                                ))
                            })
                            .collect::<Vec<_>>();
                        candidates.sort_unstable();
                        for (_, index) in candidates.into_iter().take(2) {
                            let part = &parts[index];
                            let saved_cases = self.remaining_case_combinations;
                            if self.steps_exhausted || saved_cases == 0 {
                                break;
                            }
                            if self.has_scalar_counterexample(part) {
                                continue;
                            }
                            let result = self.with_disjunct_budget(|prover| prover.prove(part));
                            match result {
                                Ok(disjunct) => {
                                    return Ok(node(
                                        goal.clone(),
                                        ProofRule::DisjunctionIntroduction {
                                            disjunct: Arc::new(disjunct),
                                            index,
                                        },
                                    ));
                                }
                                Err(_) => {
                                    self.case_combinations_exhausted = saved_case_exhausted;
                                    self.subgoal_case_exhausted = saved_subgoal_case_exhausted;
                                    self.found_scalar_counterexample = saved_found_ce;
                                    self.child_counterexample_for_goal = saved_child_ce;
                                }
                            }
                        }
                    }
                    self.case_exhaustion(goal).ok_or(last)
                })()
            }
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
                let strict = matches!(goal, Proposition::LessThan(..));
                let cmp = self.compare_goal(goal, left, right, strict);
                cmp.or_else(|detail| {
                    self.lowered_math_scalar_relation(goal)
                        .or_else(|| {
                            (!self.floor_only())
                                .then(|| self.linear_order(goal))
                                .flatten()
                        })
                        .ok_or(detail)
                })
            }
            Proposition::Equal(left, right) => (|| -> Result<ProofNode, Unproven> {
                if left == right {
                    return Ok(primitive(
                        goal.clone(),
                        PrimitiveJudgment::ReflexiveEquality,
                    ));
                }
                if let Some(index) =
                    self.exact_facts
                        .find_reversed_equal(&self.facts, left, right, self.activity)
                    && let Ok(flipped) = flip(self.facts[index].proof(&self.facts))
                {
                    return Ok(flipped);
                }
                let tr = self.closed_ref(goal).or_else(|| self.by_transport(goal));
                if let Some(proof) = tr {
                    return Ok(proof);
                }
                if left.scalar_type() != right.scalar_type()
                    || !left
                        .scalar_type()
                        .as_integer()
                        .is_some_and(|integer| !integer.is_address())
                {
                    return Err(
                        "integer order antisymmetry requires a single non-address integer type",
                    );
                }
                if !self.floor_only()
                    && let Some(proof) = self
                        .equal_through_equations(goal)
                        .or_else(|| self.linear_equality(goal))
                        .or_else(|| self.guarded_saturating_cancellation(goal))
                {
                    return Ok(proof);
                }
                self.antisymmetry(
                    goal,
                    Proposition::LessOrEqual(left.clone(), right.clone()),
                    Proposition::LessOrEqual(right.clone(), left.clone()),
                )
            })(),
            Proposition::IntegerMathLessOrEqual(left, right) => {
                (|| -> Result<ProofNode, Unproven> {
                    if let Some(proof) = self.closed_ref(goal) {
                        return Ok(proof);
                    }
                    let width = |value| self.is_width_binder(value);
                    let width_failure =
                        if arithmetic::widths::mentions_parameter_width(left, &width)
                            || arithmetic::widths::mentions_parameter_width(right, &width)
                        {
                            match self.width_goal(left, right) {
                                Ok(proof) => return Ok(proof),
                                Err(detail) => Some(detail),
                            }
                        } else {
                            None
                        };
                    let (carrier_proof, tried_lowered_scalar) = self.carrier_order_checked(goal);
                    if let Some(proof) = carrier_proof {
                        return Ok(proof);
                    }
                    if matches!(
                        (left, right),
                        (
                            IntegerMathTerm::MathValue { .. },
                            IntegerMathTerm::MathValue { .. }
                        )
                    ) && let Some(proof) = self.mathematical_bound_order(left, right, false)
                    {
                        return Ok(proof);
                    }
                    let trans_hit = self
                        .mathematical_transitive_order(goal, left, right)
                        .or_else(|| self.translated_exact_math_order(goal, left, right));
                    if let Some(proof) = trans_hit {
                        return Ok(proof);
                    }
                    let direct_xp_hit = self.by_transport_direct(goal);
                    if let Some(proof) = direct_xp_hit {
                        return Ok(proof);
                    }
                    let xp_hit = self
                        .by_transport(goal)
                        .or_else(|| {
                            (!tried_lowered_scalar)
                                .then(|| self.lifted_scalar_math_relation(goal))
                                .flatten()
                        })
                        .or_else(|| self.quotient_or_remainder_order(goal))
                        .or_else(|| self.bounded_product_order(goal));
                    if let Some(proof) = xp_hit {
                        return Ok(proof);
                    }
                    if !self.floor_only() {
                        let prod_hit = self
                            .summand_product_order(left, right)
                            .or_else(|| self.product_premise_order(goal, left, right));
                        if let Some(proof) = prod_hit {
                            return Ok(proof);
                        }
                    }
                    let interval = self.arithmetic_interval(left, right);
                    if interval.is_ok() {
                        return interval;
                    }
                    self.correlated_subtract(left, right)
                        .or_else(|| self.mathematical_offset_order(left, right))
                        .or_else(|| self.equal_term_order(left, right))
                        .ok_or_else(|| interval.err().unwrap_or("no bound"))
                        .or_else(|detail| {
                            (!self.floor_only())
                                .then(|| self.linear_order(goal))
                                .flatten()
                                .ok_or(width_failure.unwrap_or(detail))
                        })
                })()
            }
            Proposition::IntegerMathEqual(left, right) => {
                // An exact result equation makes the goal one transport
                // step; only when no definition decides it does the prover
                // build the two-sided order proof evidence.
                if let Some(proof) = self
                    .reflexive_ref(goal)
                    .or_else(|| self.closed_ref(goal))
                    .or_else(|| self.by_transport(goal))
                    .or_else(|| self.lifted_scalar_math_relation(goal))
                    .or_else(|| self.math_remainder_zero(goal))
                    .or_else(|| {
                        (!self.floor_only())
                            .then(|| self.linear_equality(goal))
                            .flatten()
                    })
                    .or_else(|| {
                        (!self.floor_only())
                            .then(|| self.product_equality(goal))
                            .flatten()
                    })
                {
                    return Ok(proof);
                }
                self.antisymmetry(
                    goal,
                    Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                    Proposition::IntegerMathLessOrEqual(right.clone(), left.clone()),
                )
            }
            Proposition::IntegerMathLessThan(left, right) => self
                .closed_ref(goal)
                .or_else(|| self.by_transport(goal))
                .or_else(|| self.lifted_scalar_math_relation(goal))
                .or_else(|| self.mathematical_bound_order(left, right, true))
                .or_else(|| self.quotient_or_remainder_order(goal))
                .or_else(|| {
                    (!self.floor_only())
                        .then(|| self.strict_sum_bound(left, right))
                        .flatten()
                })
                .or_else(|| {
                    (!self.floor_only())
                        .then(|| self.difference_pair_order(goal))
                        .flatten()
                })
                .or_else(|| {
                    (!self.floor_only())
                        .then(|| self.linear_order(goal))
                        .flatten()
                })
                .ok_or("mathematical strict order over open terms"),
            Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_) => Err("goal form outside this prover"),
            Proposition::IntegerIeeeFloatExact { .. } => {
                proof_admission::check_integer_float_exact(self.context, goal)
                    .map(|()| node(goal.clone(), ProofRule::IntegerFloatExact))
                    .map_err(|error| match error {
                        proof_admission::FloatIntegerError::NotEstablished => {
                            "the live integer facts do not establish an exact float cast"
                        }
                        proof_admission::FloatIntegerError::Malformed(_) => {
                            "exact float cast proof has a malformed source"
                        }
                        proof_admission::FloatIntegerError::Unsupported(detail) => detail,
                        proof_admission::FloatIntegerError::Semantic(_) => {
                            "exact float cast semantic evaluation failed"
                        }
                        proof_admission::FloatIntegerError::Transport(_) => {
                            "exact float cast source substitution failed"
                        }
                    })
            }
            Proposition::IeeeFloatIntegerExact { .. } => self
                .closed_ref(goal)
                .or_else(|| self.float_integer_conversion(goal))
                .ok_or("the live float facts do not establish an exact integer cast"),
            Proposition::FloatIntegerConversion(_) => self
                .closed_ref(goal)
                .ok_or("the integer conversion result relation is not established"),
            Proposition::ScalarIeeeFloatComparison { .. } => self
                .closed_ref(goal)
                .or_else(|| self.comparison_from_meanings(goal))
                .or_else(|| self.ieee_float_order(goal))
                .or_else(|| self.float_integer_conversion(goal))
                .ok_or("the IEEE premises do not establish this comparison"),
            Proposition::Implication {
                premise,
                conclusion,
            } => self
                .implication(premise, conclusion, goal)
                .or_else(|error| self.closed_ref(goal).ok_or(error)),
            Proposition::IsMere(_) => self
                .closed_ref(goal)
                .ok_or("cannot prove proposition requirement"),
            Proposition::Squash(_) | Proposition::Boxed(_) => self
                .closed_ref(goal)
                .ok_or("cannot prove squashed or boxed requirement"),
            Proposition::Universal { .. } => self
                .closed_ref(goal)
                .ok_or("cannot prove `for every` requirement"),
            Proposition::PortWritten { port, byte } => self
                .assembly_effect_by_equality(goal, |fact| match fact {
                    Proposition::PortWritten {
                        port: f_port,
                        byte: f_byte,
                    } => Some((f_port, port, f_byte, byte)),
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
                    | Proposition::ModelSpecificWritten { .. } => None,
                })
                .ok_or("the required port write is not established on this path"),
            Proposition::ModelSpecificWritten { index, value } => {
                self.assembly_effect_by_equality(goal, |fact| match fact {
                    Proposition::ModelSpecificWritten {
                        index: f_index,
                        value: f_value,
                    } => Some((f_index, index, f_value, value)),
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
                    | Proposition::PortWritten { .. } => None,
                })
                .ok_or("the required model-specific register write is not established on this path")
            }
        }
    }

    pub(in crate::proofs::prove) fn with_disjunct_budget<ResultType>(
        &mut self,
        attempt: impl FnOnce(&mut Self) -> ResultType,
    ) -> ResultType {
        debug_assert!(!self.in_disjunct_arm_split);
        let saved_cases = self.remaining_case_combinations;
        let arm_budget = saved_cases.min(16);
        self.remaining_case_combinations = arm_budget;
        self.in_disjunct_arm_split = true;
        let result = attempt(self);
        self.in_disjunct_arm_split = false;
        let spent = arm_budget.saturating_sub(self.remaining_case_combinations);
        self.remaining_case_combinations = saved_cases.saturating_sub(spent);
        result
    }
    fn disjunction_arm_match_score(&mut self, proposition: &Proposition) -> u32 {
        fn score_rec(prover: &mut Prover<'_>, prop: &Proposition, depth: u8) -> u32 {
            if depth == 0 {
                return 0;
            }
            match prop {
                Proposition::Truth => 1,
                Proposition::Conjunction(parts) => {
                    let mut total = 0u32;
                    for part in parts {
                        total = total.saturating_add(score_rec(prover, part, depth - 1));
                    }
                    total
                }
                Proposition::Equal(left, right) if left == right => 1,
                Proposition::LessOrEqual(left, right) if left == right => 1,
                Proposition::IntegerMathEqual(left, right) if left == right => 1,
                Proposition::IntegerMathLessOrEqual(left, right) if left == right => 1,
                Proposition::Equal(left, right) => {
                    if prover
                        .exact_facts
                        .find(&prover.facts, prop, prover.activity)
                        .is_some()
                        || prover
                            .exact_facts
                            .find_reversed_equal(&prover.facts, left, right, prover.activity)
                            .is_some()
                    {
                        4
                    } else {
                        0
                    }
                }
                Proposition::Falsehood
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
                | Proposition::ModelSpecificWritten { .. } => {
                    if prover
                        .exact_facts
                        .find(&prover.facts, prop, prover.activity)
                        .is_some()
                    {
                        4
                    } else {
                        0
                    }
                }
            }
        }
        score_rec(self, proposition, 4)
    }

    fn assembly_effect_by_equality<'g>(
        &mut self,
        goal: &'g Proposition,
        extract: impl Fn(
            &Proposition,
        ) -> Option<(&ScalarTerm, &'g ScalarTerm, &ScalarTerm, &'g ScalarTerm)>,
    ) -> Option<ProofNode> {
        let mut candidates = Vec::new();
        for (index, fact) in self.facts.iter().enumerate() {
            if let Some((f1, g1, f2, g2)) = extract(fact.proposition()) {
                candidates.push((index, f1.clone(), g1.clone(), f2.clone(), g2.clone()));
            }
        }
        for (index, f1, g1, f2, g2) in candidates {
            let mut equalities = Vec::new();
            if f1 != g1 {
                let Ok(eq) = self.prove(&Proposition::Equal(f1, g1)) else {
                    continue;
                };
                equalities.push(std::sync::Arc::new(eq));
            }
            if f2 != g2 {
                let Ok(eq) = self.prove(&Proposition::Equal(f2, g2)) else {
                    continue;
                };
                equalities.push(std::sync::Arc::new(eq));
            }
            let premise = self.facts[index].proof(&self.facts);
            if equalities.is_empty() {
                return Some(premise);
            }
            return Some(node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: std::sync::Arc::new(premise),
                    equalities,
                },
            ));
        }
        None
    }

    pub(in crate::proofs::prove) fn by_implication(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !self.has_implications {
            return None;
        }
        for position in self.implications().candidates(goal) {
            let index = self.implications().positions[position].1;
            let Proposition::Implication {
                premise,
                conclusion,
            } = self.facts[index].proposition()
            else {
                continue;
            };
            if !conclusion.same_commutative_predicate(goal) {
                continue;
            }
            let premise = premise.clone();
            let conclusion = conclusion.as_ref().clone();
            let Ok(premise) = self.prove(&premise) else {
                continue;
            };
            let result = node(
                conclusion,
                ProofRule::ImplicationElimination {
                    implication: self.facts[index].proof_arc(&self.facts),
                    premise: Arc::new(premise),
                },
            );
            if result.conclusion == *goal {
                return Some(result);
            }
            if let Ok(flipped) = flip(result) {
                return Some(flipped);
            }
        }
        None
    }

    /// Collect active `ByteContents` equality edges `(left, right, proof)` from
    /// direct facts and from scalar-guarded implications whose guard holds.
    pub(in crate::proofs::prove) fn collect_byte_contents_edges(
        &mut self,
    ) -> Vec<(
        semantic_vocabulary::ByteContentsClauseValue,
        semantic_vocabulary::ByteContentsClauseValue,
        ProofNode,
    )> {
        let mut edges = Vec::new();
        let fact_count = self.facts.len();
        for index in 0..fact_count {
            if let Proposition::DeclarationIdentity(clause) = self.facts[index].proposition() {
                if let Some((left, right)) = clause.byte_contents_pair() {
                    edges.push((
                        left.clone(),
                        right.clone(),
                        self.facts[index].proof(&self.facts),
                    ));
                }
            } else if let Proposition::Implication {
                premise,
                conclusion,
            } = self.facts[index].proposition()
                && let Proposition::DeclarationIdentity(clause) = conclusion.as_ref()
                && let Some((left, right)) = clause.byte_contents_pair()
            {
                let left = left.clone();
                let right = right.clone();
                let premise = premise.as_ref().clone();
                let conclusion = conclusion.as_ref().clone();
                let premise_proof = if let Some(exact) = self.exact_fact(&premise) {
                    Some(self.facts[exact].proof(&self.facts))
                } else if matches!(premise, Proposition::Equal(..)) {
                    self.prove_direct_subgoal(&premise).ok()
                } else {
                    None
                };
                if let Some(premise_proof) = premise_proof {
                    let derived = node(
                        conclusion,
                        ProofRule::ImplicationElimination {
                            implication: self.facts[index].proof_arc(&self.facts),
                            premise: Arc::new(premise_proof),
                        },
                    );
                    edges.push((left, right, derived));
                }
            }
        }
        edges
    }

    /// Prove `ByteContents(start, target)` from a pre-collected set of active
    /// byte-contents equality edges using reflexivity, symmetry, and transitivity.
    pub(in crate::proofs::prove) fn prove_byte_contents_from_edges(
        start: &semantic_vocabulary::ByteContentsClauseValue,
        target: &semantic_vocabulary::ByteContentsClauseValue,
        edges: &[(
            semantic_vocabulary::ByteContentsClauseValue,
            semantic_vocabulary::ByteContentsClauseValue,
            ProofNode,
        )],
    ) -> Option<ProofNode> {
        let goal_prop = Proposition::DeclarationIdentity(
            semantic_vocabulary::ClauseIdentity::byte_contents(start.clone(), target.clone()),
        );
        if start == target {
            return Some(primitive(goal_prop, PrimitiveJudgment::ReflexiveEquality));
        }
        if edges.is_empty() {
            return None;
        }
        let mut visited: Vec<semantic_vocabulary::ByteContentsClauseValue> = vec![start.clone()];
        let mut proofs: Vec<Option<ProofNode>> = vec![None];
        let mut cursor = 0usize;
        while cursor < visited.len() {
            let current = visited[cursor].clone();
            let current_proof = proofs[cursor].clone();
            cursor += 1;
            for (left, right, edge_proof) in edges {
                let (next, step_proof) = if *left == current {
                    (right, edge_proof.clone())
                } else if *right == current {
                    let flipped_prop = Proposition::DeclarationIdentity(
                        semantic_vocabulary::ClauseIdentity::byte_contents(
                            right.clone(),
                            left.clone(),
                        ),
                    );
                    let flipped = node(
                        flipped_prop,
                        ProofRule::EqualitySymmetry {
                            equality: Arc::new(edge_proof.clone()),
                        },
                    );
                    (left, flipped)
                } else {
                    continue;
                };
                if visited.iter().any(|seen| seen == next) {
                    continue;
                }
                let combined = match &current_proof {
                    None => step_proof,
                    Some(prefix) => {
                        let combined_prop = Proposition::DeclarationIdentity(
                            semantic_vocabulary::ClauseIdentity::byte_contents(
                                start.clone(),
                                next.clone(),
                            ),
                        );
                        node(
                            combined_prop,
                            ProofRule::EqualityTransitivity {
                                left_equals_middle: Arc::new(prefix.clone()),
                                middle_equals_right: Arc::new(step_proof),
                            },
                        )
                    }
                };
                if next == target {
                    return Some(combined);
                }
                visited.push(next.clone());
                proofs.push(Some(combined));
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn byte_contents(
        &mut self,
        goal: &Proposition,
    ) -> Result<ProofNode, Unproven> {
        let Proposition::DeclarationIdentity(clause) = goal else {
            return Err("not a byte-contents identity");
        };
        let Some((left, right)) = clause.byte_contents_pair() else {
            return Err("not a byte-contents identity");
        };
        if left == right {
            return Ok(primitive(
                goal.clone(),
                PrimitiveJudgment::ReflexiveEquality,
            ));
        }
        let edges = self.collect_byte_contents_edges();
        Self::prove_byte_contents_from_edges(left, right, &edges)
            .ok_or("byte contents equality is not established")
    }
}

/// Fast O(1) syntactic filter matching `proof_admission`'s `IntegerCarrierBound`
/// rules so non-endpoint scalar comparisons skip full `PropositionContext`
/// validation inside `decide_primitive`.
#[inline]
fn may_be_integer_carrier_bound(goal: &Proposition) -> bool {
    let Proposition::LessOrEqual(left, right) = goal else {
        return false;
    };
    let (literal, value, lower) = match (left, right) {
        (
            literal @ (ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. }),
            value @ (ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }),
        ) => (literal, value, true),
        (
            value @ (ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }),
            literal @ (ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. }),
        ) => (literal, value, false),
        _ => return false,
    };
    let Some(integer_type) = value.scalar_type().as_integer() else {
        return false;
    };
    if let ScalarTerm::Integer {
        scalar_type,
        value: compact,
    } = literal
    {
        if *scalar_type != integer_type {
            return false;
        }
        return match integer_type.carrier() {
            IntegerCarrier::Fixed => {
                Some(*compact)
                    == if lower {
                        integer_type.minimum_value()
                    } else {
                        integer_type.maximum_value()
                    }
            }
            IntegerCarrier::Address => lower && *compact == integer_type.zero(),
            IntegerCarrier::Unbounded => {
                lower
                    && integer_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    && *compact == integer_type.zero()
            }
        };
    }
    true
}
