// Support for `search`: runs `ValueEqualityTransport` (normal, arrival, and
// landed-literal definitions) and primitive closed/reflexive/antisymmetry rules.

use super::super::*;
use crate::known::Known;

impl<'a> Prover<'a> {
    /// A definition and a scoped hypothesis may both describe the same
    /// word. Use them separately so neither overwrites the other.
    /// For delta = left XOR right, the intermediate word delta XOR right
    /// equals left by the definition, and right under delta = 0.
    pub(super) fn equality_from_zero_xor(
        &mut self,
        premise: &Proposition,
        conclusion: &Proposition,
    ) -> Option<ProofNode> {
        if self.floor_only() {
            return None;
        }
        let (left, right) = conclusion.as_equal()?;
        let (first_term, second_term) = premise.as_equal()?;
        let reversed = matches!(first_term, semantic_vocabulary::scalar_integer_literal!());
        let (delta, zero) = if reversed {
            (second_term, first_term)
        } else {
            (first_term, second_term)
        };
        let ScalarTerm::Value { id, .. } = delta else {
            return None;
        };
        if !matches!(zero, semantic_vocabulary::scalar_integer_literal!()) {
            return None;
        }
        let (carrier, literal) = zero.integer_value()?;
        if carrier.is_address()
            || literal != carrier.zero()
            || left.scalar_type() != zero.scalar_type()
        {
            return None;
        }
        let definition = self
            .definitions
            .get(*id)
            .copied()
            .flatten()
            .map(|index| self.equations[index])
            .or_else(|| {
                self.arrival_definitions
                    .get(*id)
                    .copied()
                    .flatten()
                    .map(|index| self.arrival_equations[index])
            })?;
        let (_, ScalarTerm::IntegerBitwiseXor { .. }) =
            self.facts[definition].proposition().as_equal()?
        else {
            return None;
        };
        let middle = ScalarTerm::integer_bitwise_xor(carrier, delta.clone(), right.clone()).ok()?;
        let inverse = Proposition::Equal(left.clone(), middle.clone());
        let first = self.by_transport_direct(&inverse)?;
        let hypothesis = node(
            premise.clone(),
            ProofRule::Assumption {
                index: self.assumptions.len(),
            },
        );
        let equation = if reversed {
            flip(hypothesis).ok()?
        } else {
            hypothesis
        };
        let identity = Proposition::Equal(middle, right.clone());
        let denoted = check_value_equality_denotation(
            self.context,
            &identity,
            std::iter::once(&equation.conclusion),
        )
        .ok()?;
        let second = node(
            identity,
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(self.closed(denoted)?),
                equalities: vec![Arc::new(equation)],
            },
        );
        Some(node(
            conclusion.clone(),
            ProofRule::EqualityTransitivity {
                left_equals_middle: Arc::new(first),
                middle_equals_right: Arc::new(second),
            },
        ))
    }

    /// `c in S::A || c in S::B || ...` naming every case of a theorem's sum
    /// subject once: the kernel derives it by induction over `c`.
    pub(in crate::proofs::prove) fn case_exhaustion(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (place, cases) = proof_admission::case_exhaustion_cases(goal).ok()?;
        let subject = self.data_subjects.iter().find(|data| data.place == place)?;
        (cases.len() == subject.shape.cases.len()
            && subject
                .shape
                .cases
                .iter()
                .all(|(case, _)| cases.contains(case)))
        .then(|| node(goal.clone(), ProofRule::StructuralCaseExhaustion))
    }

    pub(in crate::proofs::prove) fn exact_fact(&mut self, goal: &Proposition) -> Option<usize> {
        self.exact_facts.find(&self.facts, goal, self.activity)
    }

    /// `goal` by `ValueEqualityTransport`: under the definitions the prover
    /// holds, its denotation is `Truth`, or is the denotation of a fact. The
    /// kernel recomputes both denotations from the same definitions. Only
    /// when those definitions do not decide it, an arrival's compound
    /// equality may define its otherwise undefined value too: a match arm
    /// that read `window.length` crosses as `length == count - 0`, which the
    /// window's later measurement `count - start` with `start == 0` meets
    /// only by transport.
    /// Fast `ValueEqualityTransport` check that matches an already-prepared
    /// exact fact under normal equations (never `Truth`, since dead disjuncts
    /// may contain unformed terms that kernel `ValueEqualityTransport` rejects,
    /// and with no recursive search or arrival fallback). Used for disjunctive
    /// goals that are renamed copies of an existing disjunctive premise.
    pub(in crate::proofs::prove) fn fast_transport_exact(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if self.equations.is_empty() {
            return None;
        }
        self.select_denotation_inputs(goal, false);
        if self.transport.selected.is_empty() {
            return None;
        }
        let target = self.selected_denotation_only(goal, false)?;
        if target == Proposition::Truth {
            return None;
        }
        let index = self.exact_fact(&target)?;
        let premise = self.facts[index].proof_arc(&self.facts);
        Some(self.transport_selected(goal.clone(), premise, false))
    }

    /// Non-recursive `ValueEqualityTransport` check: succeeds only when the
    /// denoted goal is `Truth`, an exact fact, reflexive, or closed.
    pub(in crate::proofs::prove) fn by_transport_direct(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if matches!(goal, Proposition::Conjunction(_)) {
            return None;
        }
        self.transport_direct_through(goal, false)
            .or_else(|| self.transport_direct_through(goal, true))
    }

    fn transport_direct_through(
        &mut self,
        goal: &Proposition,
        arrivals: bool,
    ) -> Option<ProofNode> {
        let mode_bit = if arrivals { 2u8 } else { 1u8 };
        if self
            .in_transport_at
            .is_some_and(|(depth, mask)| depth == self.active_goals.len() && (mask & mode_bit) != 0)
        {
            return None;
        }
        if arrivals && self.arrival_equations.is_empty() {
            return None;
        }
        if !arrivals && self.equations.is_empty() {
            return None;
        }
        if arrivals && self.arrival_equations.len() == self.equations.len() {
            return None;
        }
        self.select_denotation_inputs(goal, arrivals);
        if self.transport.selected.is_empty() {
            return None;
        }
        if arrivals
            && !self.equations.is_empty()
            && !self
                .transport
                .selected
                .iter()
                .any(|&index| self.equations.get(index) != Some(&self.arrival_equations[index]))
        {
            return None;
        }
        let target = self.selected_denotation_only(goal, arrivals)?;
        let fast_premise = if target == Proposition::Truth {
            Some(Arc::new(primitive(
                Proposition::Truth,
                PrimitiveJudgment::Truth,
            )))
        } else if let Some(index) = self.exact_fact(&target) {
            Some(self.facts[index].proof_arc(&self.facts))
        } else {
            self.reflexive_ref(&target)
                .or_else(|| self.closed_ref(&target))
                .map(Arc::new)
        };
        if let Some(premise) = fast_premise {
            return Some(self.transport_selected(goal.clone(), premise, arrivals));
        }
        None
    }

    /// When a goal mentions a `StructuralRead` whose index path names values
    /// with definitions (such as a loop parameter equal to an entry parameter),
    /// derive `raw_read == canonical_value` by transporting `raw_read == norm_read`
    /// through the path definitions and composing with `norm_read == canonical_value`.
    /// Supplying those derived equalities directly alongside the goal's selected
    /// equations lets `check_value_equality_denotation` reduce the goal in one pass
    /// without prematurely expanding Boolean equalities.
    fn transport_with_normalized_structural_reads(
        &mut self,
        goal: &Proposition,
        arrivals: bool,
        mut selected_facts: Vec<usize>,
    ) -> Option<ProofNode> {
        if matches!(
            goal,
            Proposition::Conjunction(_) | Proposition::Disjunction(_)
        ) {
            return None;
        }
        let mut has_structural_read = false;
        goal.visit_scalar_terms(|term| {
            if matches!(term, ScalarTerm::StructuralRead { .. }) {
                has_structural_read = true;
            }
        });
        if !has_structural_read {
            return None;
        }
        let equations = if arrivals {
            &self.arrival_equations
        } else {
            &self.equations
        };
        if !Known::has_structural_read_equations(&self.facts, equations, &mut self.transport) {
            return None;
        }
        let mut raw_reads: Vec<ScalarTerm> = Vec::new();
        goal.visit_scalar_terms(|term| {
            if matches!(term, ScalarTerm::StructuralRead { .. }) && !raw_reads.contains(term) {
                raw_reads.push(term.clone());
            }
        });
        struct DerivedReadRecipe {
            derived_equation: Proposition,
            bridge_goal: Proposition,
            bridge_denoted: Proposition,
            bridge_premise_is_truth: bool,
            bridge_fact_start: usize,
            bridge_fact_len: usize,
            canonical_fact_index: usize,
        }
        let mut recipes: Vec<DerivedReadRecipe> = Vec::new();
        let mut bridge_fact_pool: Vec<usize> = Vec::new();
        let mut extra_value_ids: Vec<ValueId> = Vec::new();
        let mut path_scratch: Option<crate::known::TransportInputs> = None;
        for raw_read in raw_reads {
            if Known::lookup_special_equation(
                &self.facts,
                equations,
                &raw_read,
                &mut self.transport,
            )
            .is_some()
            {
                continue;
            }
            let ScalarTerm::StructuralRead { path, .. } = &raw_read else {
                continue;
            };
            let definitions = if arrivals {
                &self.arrival_definitions
            } else {
                &self.definitions
            };
            let scratch = path_scratch
                .get_or_insert_with(|| crate::known::TransportInputs::new(equations.len()));
            Known::transport_inputs_for_read_path(
                &self.facts,
                equations,
                path,
                definitions,
                scratch,
            );
            if !scratch.matched {
                continue;
            }
            let reflexive_probe = Proposition::Equal(raw_read.clone(), raw_read.clone());
            let Ok(substituted) = proof_admission::check_value_equality_substitution(
                self.context,
                &reflexive_probe,
                scratch
                    .selected
                    .iter()
                    .map(|&equation_index| self.facts[equations[equation_index]].proposition()),
            ) else {
                continue;
            };
            let Proposition::Equal(normalized_read, _) = &substituted else {
                continue;
            };
            let normalized_read = normalized_read.clone();
            if normalized_read == raw_read {
                continue;
            }
            let Some(canonical_equation_index) = Known::lookup_special_equation(
                &self.facts,
                equations,
                &normalized_read,
                &mut self.transport,
            ) else {
                continue;
            };
            let canonical_fact_index = equations[canonical_equation_index];
            let Proposition::Equal(
                _,
                canonical_value @ ScalarTerm::Value {
                    id: canonical_value_id,
                    ..
                },
            ) = self.facts[canonical_fact_index].proposition()
            else {
                continue;
            };
            let canonical_value = canonical_value.clone();
            let canonical_value_id = *canonical_value_id;
            let bridge_goal = Proposition::Equal(raw_read.clone(), normalized_read.clone());
            let Ok(bridge_denoted) = check_value_equality_denotation(
                self.context,
                &bridge_goal,
                scratch
                    .selected
                    .iter()
                    .map(|&equation_index| self.facts[equations[equation_index]].proposition()),
            ) else {
                continue;
            };
            let bridge_premise_is_truth = if bridge_denoted == Proposition::Truth {
                true
            } else if bridge_denoted == Proposition::Equal(normalized_read.clone(), normalized_read)
            {
                false
            } else {
                continue;
            };
            let bridge_fact_start = bridge_fact_pool.len();
            bridge_fact_pool.extend(
                scratch
                    .selected
                    .iter()
                    .map(|&equation_index| equations[equation_index]),
            );
            let bridge_fact_len = bridge_fact_pool.len() - bridge_fact_start;
            recipes.push(DerivedReadRecipe {
                derived_equation: Proposition::Equal(raw_read, canonical_value),
                bridge_goal,
                bridge_denoted,
                bridge_premise_is_truth,
                bridge_fact_start,
                bridge_fact_len,
                canonical_fact_index,
            });
            extra_value_ids.push(canonical_value_id);
        }
        if recipes.is_empty() {
            return None;
        }
        let definitions = if arrivals {
            &self.arrival_definitions
        } else {
            &self.definitions
        };
        // Also include any definitions of the canonical values introduced by
        // `recipes` so they unfold consistently with the goal.
        for value_id in extra_value_ids {
            if let Some(Some(equation_index)) = definitions.get(value_id) {
                let fact_index = equations[*equation_index];
                if !selected_facts.contains(&fact_index) {
                    selected_facts.push(fact_index);
                }
            }
        }
        let target = check_value_equality_denotation(
            self.context,
            goal,
            selected_facts
                .iter()
                .map(|&fact_index| self.facts[fact_index].proposition())
                .chain(recipes.iter().map(|recipe| &recipe.derived_equation)),
        )
        .ok()?;
        let premise = if target == Proposition::Truth {
            Some(Arc::new(primitive(
                Proposition::Truth,
                PrimitiveJudgment::Truth,
            )))
        } else if let Some(index) = self.exact_fact(&target) {
            Some(self.facts[index].proof_arc(&self.facts))
        } else {
            self.reflexive_ref(&target)
                .or_else(|| self.closed_ref(&target))
                .or_else(|| {
                    if target == *goal
                        || target == Proposition::Falsehood
                        || matches!(
                            target,
                            Proposition::Conjunction(_) | Proposition::Disjunction(_)
                        )
                    {
                        return None;
                    }
                    let saved = self.in_transport_at;
                    self.in_transport_at = Some((self.active_goals.len() + 1, 7u8));
                    let subgoal_proof = self.prove_direct_subgoal(&target).ok();
                    self.in_transport_at = saved;
                    subgoal_proof
                })
                .map(Arc::new)
        }?;
        let mut equalities: Vec<Arc<ProofNode>> = selected_facts
            .into_iter()
            .map(|fact_index| self.facts[fact_index].proof_arc(&self.facts))
            .collect();
        for recipe in recipes {
            let bridge_premise = if recipe.bridge_premise_is_truth {
                primitive(Proposition::Truth, PrimitiveJudgment::Truth)
            } else {
                primitive(recipe.bridge_denoted, PrimitiveJudgment::ReflexiveEquality)
            };
            let bridge_range =
                recipe.bridge_fact_start..(recipe.bridge_fact_start + recipe.bridge_fact_len);
            let bridge_equalities: Vec<Arc<ProofNode>> = bridge_fact_pool[bridge_range]
                .iter()
                .map(|&fact_index| self.facts[fact_index].proof_arc(&self.facts))
                .collect();
            let bridge_proof = node(
                recipe.bridge_goal,
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(bridge_premise),
                    equalities: bridge_equalities,
                },
            );
            let canonical_proof = self.facts[recipe.canonical_fact_index].proof_arc(&self.facts);
            let combined_proof = node(
                recipe.derived_equation,
                ProofRule::EqualityTransitivity {
                    left_equals_middle: Arc::new(bridge_proof),
                    middle_equals_right: canonical_proof,
                },
            );
            equalities.push(Arc::new(combined_proof));
        }
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            },
        ))
    }

    pub(in crate::proofs::prove) fn by_transport(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        // After `prove_structural` fails on a `Conjunction`, every conjunct has
        // already failed `prove_direct` (including `by_transport`), so denoting
        // the whole conjunction cannot make it provable.
        if matches!(goal, Proposition::Conjunction(_)) {
            return None;
        }
        self.transport_through(goal, false)
            .or_else(|| self.transport_through(goal, true))
            .or_else(|| self.landed_transport(goal, false))
    }

    /// `goal` by `ValueEqualityTransport` through the goal's definitions,
    /// landing each value whose two literal bounds meet on that literal
    /// (`wiki/spec/proofs/contracts.md`, "Range propagation": "An operand's
    /// bounds are the tightest literal bounds order reasoning gives it", and
    /// order reasoning includes equality substitution). In
    /// `(prefix - 496) + last` with `prefix` fixed at 496 by its operands'
    /// requirements, `prefix - 496` lands on 0, so `result <= last` denotes
    /// `0 + last <= last` without unfolding `prefix`'s 31 summands, which
    /// would exceed the kernel's predicate depth. Each landing is the
    /// antisymmetry of the value's two bound proof evidence records, and the kernel
    /// checks it with the transport. A definition already in the goal's
    /// closure is used as it stands; nothing is landed without both bounds.
    pub(in crate::proofs::prove) fn landed_transport(
        &mut self,
        goal: &Proposition,
        closed_only: bool,
    ) -> Option<ProofNode> {
        if !closed_only
            && (self.in_landed_transport
                || self.in_transport_at.is_some_and(|(depth, mask)| {
                    depth == self.active_goals.len() && (mask & 4u8) != 0
                }))
        {
            return None;
        }
        if !matches!(
            goal,
            Proposition::LessOrEqual(..) | Proposition::LessThan(..) | Proposition::Equal(..)
        ) || (!closed_only && self.equations.is_empty())
        {
            return None;
        }
        let prev_in_landed = self.in_landed_transport;
        if !closed_only {
            self.in_landed_transport = true;
        }
        let Some((target, equalities)) = self.landed_denotation(goal, closed_only) else {
            self.in_landed_transport = prev_in_landed;
            return None;
        };
        let premise = if target == Proposition::Truth {
            Some(Arc::new(primitive(
                Proposition::Truth,
                PrimitiveJudgment::Truth,
            )))
        } else if let Some(index) = self.exact_fact(&target) {
            Some(self.facts[index].proof_arc(&self.facts))
        } else {
            self.reflexive_ref(&target)
                .or_else(|| self.closed_ref(&target))
                .or_else(|| {
                    if closed_only
                        || target == Proposition::Falsehood
                        || matches!(
                            target,
                            Proposition::Conjunction(_) | Proposition::Disjunction(_)
                        )
                    {
                        return None;
                    }
                    let saved = self.in_transport_at;
                    self.in_transport_at = Some((self.active_goals.len() + 1, 7u8));
                    let subgoal_proof = self.prove_direct_subgoal(&target).ok();
                    self.in_transport_at = saved;
                    subgoal_proof
                })
                .map(Arc::new)
        };
        self.in_landed_transport = prev_in_landed;
        let premise = premise?;
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            },
        ))
    }

    /// Resolve a value through its checked definition or an incoming equality
    /// when no local definition exists. Keep the bound and equality proofs
    /// that justify the resulting denotation.
    pub(in crate::proofs::prove) fn landed_denotation(
        &mut self,
        goal: &Proposition,
        closed_only: bool,
    ) -> Option<(Proposition, Vec<Arc<ProofNode>>)> {
        if self.in_landed_denotation {
            return None;
        }
        self.in_landed_denotation = true;
        let result = self.landed_denotation_inner(goal, closed_only);
        self.in_landed_denotation = false;
        result
    }

    fn landed_denotation_inner(
        &mut self,
        goal: &Proposition,
        closed_only: bool,
    ) -> Option<(Proposition, Vec<Arc<ProofNode>>)> {
        enum LandedInput {
            Fact(usize),
            Landed(ProofNode),
        }
        if self.equations.is_empty() && !closed_only {
            return None;
        }
        let mut has_candidate = false;
        let complete = goal.visit_value_ids(|id| {
            if !has_candidate
                && (matches!(self.definitions.get(id), Some(Some(_)))
                    || matches!(self.arrival_definitions.get(id), Some(Some(_)))
                    || matches!(self.values.scalar_type(id), Some(ScalarType::Integer(_))))
            {
                has_candidate = true;
            }
        });
        if !has_candidate && complete {
            return None;
        }
        let mut inputs: Vec<LandedInput> = Vec::new();
        let mut landed = false;
        let mut pending = Vec::new();
        collect_proposition_values(goal, &mut pending);
        if pending.is_empty() {
            return None;
        }
        const INLINE_VISITED: usize = 16;
        let mut visited_inline: [Option<ValueId>; INLINE_VISITED] = [None; INLINE_VISITED];
        let mut visited_inline_len = 0usize;
        let mut visited_rows: Option<ValueRows<bool>> = None;
        while let Some(value) = pending.pop() {
            if let Some(rows) = &mut visited_rows {
                let Some(seen) = rows.get_mut(value) else {
                    continue;
                };
                if std::mem::replace(seen, true) {
                    continue;
                }
            } else {
                if self.definitions.get(value).is_none() {
                    continue;
                }
                if visited_inline[..visited_inline_len].contains(&Some(value)) {
                    continue;
                }
                if visited_inline_len < INLINE_VISITED {
                    visited_inline[visited_inline_len] = Some(value);
                    visited_inline_len += 1;
                } else {
                    let mut rows = self.definitions.like(false);
                    for seen in visited_inline.into_iter().flatten() {
                        if let Some(slot) = rows.get_mut(seen) {
                            *slot = true;
                        }
                    }
                    if let Some(slot) = rows.get_mut(value) {
                        *slot = true;
                    }
                    visited_rows = Some(rows);
                }
            }
            let definition = self
                .definitions
                .get(value)
                .copied()
                .flatten()
                .map(|equation_index| self.equations[equation_index])
                .or_else(|| {
                    self.arrival_definitions
                        .get(value)
                        .copied()
                        .flatten()
                        .map(|equation_index| self.arrival_equations[equation_index])
                });
            let defined_by_literal = definition.is_some_and(|definition| {
                matches!(
                    self.facts[definition].proposition(),
                    Proposition::Equal(_, term) if term.integer_big().is_some()
                )
            });
            if !defined_by_literal
                && let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value)
                && self.bound_facts().has_integer_relation()
                && self.bound_facts().has_any_for(value)
                && let Some(equality) = self.landing_equality(value, integer)
            {
                inputs.push(LandedInput::Landed(equality));
                landed = true;
                continue;
            }
            let Some(definition) = definition else {
                continue;
            };
            let fact = &self.facts[definition];
            let Proposition::Equal(subject, term) = fact.proposition() else {
                continue;
            };
            if !matches!(subject, ScalarTerm::Value { id, .. } if *id == value) {
                continue;
            }
            collect_term_values(term, &mut pending);
            inputs.push(LandedInput::Fact(definition));
        }
        if (!landed && !closed_only) || inputs.is_empty() {
            return None;
        }
        let target = check_value_equality_denotation(
            self.context,
            goal,
            inputs.iter().map(|entry| match entry {
                LandedInput::Fact(index) => self.facts[*index].proposition(),
                LandedInput::Landed(node) => &node.conclusion,
            }),
        )
        .ok()?;
        if target == *goal {
            return None;
        }
        let equalities = inputs
            .into_iter()
            .map(|entry| match entry {
                LandedInput::Fact(index) => self.facts[index].proof_arc(&self.facts),
                LandedInput::Landed(node) => Arc::new(node),
            })
            .collect();
        Some((target, equalities))
    }

    /// `value == k` when order reasoning bounds `value` by `k` on both
    /// sides; carrier endpoints alone never land a value.
    pub(in crate::proofs::prove) fn landing_equality(
        &mut self,
        value: ValueId,
        integer: IntegerType,
    ) -> Option<ProofNode> {
        let literal = self.landed_literal(value, integer)?.scalar(integer)?;
        let upper = self.bound(value, Direction::Upper)?;
        let lower = self.bound(value, Direction::Lower)?;
        let subject = ScalarTerm::value(value, ScalarType::Integer(integer));
        Some(node(
            Proposition::Equal(subject, literal),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Arc::new(upper.proof),
                backward: Arc::new(lower.proof),
            },
        ))
    }

    pub(in crate::proofs::prove) fn transport_through(
        &mut self,
        goal: &Proposition,
        arrivals: bool,
    ) -> Option<ProofNode> {
        // Bit 1 guards normal equations; bit 2 guards arrival equations. Recording
        // `(depth + 1, mode_bit)` prevents `prove_direct_subgoal(&target)` from
        // immediately re-running the same transport mode on the unfolded target.
        let mode_bit = if arrivals { 2u8 } else { 1u8 };
        if self
            .in_transport_at
            .is_some_and(|(depth, mask)| depth == self.active_goals.len() && (mask & mode_bit) != 0)
        {
            return None;
        }
        if arrivals && self.arrival_equations.is_empty() {
            return None;
        }
        if !arrivals && self.equations.is_empty() {
            return None;
        }
        if arrivals && self.arrival_equations.len() == self.equations.len() {
            return None;
        }
        self.select_denotation_inputs(goal, arrivals);
        if self.transport.selected.is_empty() {
            return None;
        }
        if arrivals
            && !self.equations.is_empty()
            && !self
                .transport
                .selected
                .iter()
                .any(|&index| self.equations.get(index) != Some(&self.arrival_equations[index]))
        {
            return None;
        }
        let target = self.selected_denotation_only(goal, arrivals)?;
        let fast_premise = if target == Proposition::Truth {
            Some(Arc::new(primitive(
                Proposition::Truth,
                PrimitiveJudgment::Truth,
            )))
        } else if let Some(index) = self.exact_fact(&target) {
            Some(self.facts[index].proof_arc(&self.facts))
        } else {
            self.reflexive_ref(&target)
                .or_else(|| self.closed_ref(&target))
                .map(Arc::new)
        };
        if let Some(premise) = fast_premise {
            return Some(self.transport_selected(goal.clone(), premise, arrivals));
        }
        // Snapshot the selected equations before recursive fallbacks can reuse
        // `self.transport.selected`.
        let equations = if arrivals {
            &self.arrival_equations
        } else {
            &self.equations
        };
        let selected: Vec<usize> = self
            .transport
            .selected
            .iter()
            .map(|&index| equations[index])
            .collect();
        let premise = self
            .equivalent_integer_equality(&target)
            .or_else(|| {
                (!self.floor_only())
                    .then(|| {
                        self.translated_fact_order(&target)
                            .or_else(|| self.unfolded_arithmetic_order(&target))
                    })
                    .flatten()
            })
            .or_else(|| {
                (!self.floor_only())
                    .then(|| self.multiple_remainder(&target))
                    .flatten()
            })
            // An exact copied value may expose an open relation. Reuse
            // ordinary proof rules only when its denotation has changed
            // and is not still a compound connective whose parts already
            // tried transport individually in `prove_structural`.
            .or_else(|| {
                if target == *goal
                    || target == Proposition::Falsehood
                    || matches!(
                        target,
                        Proposition::Conjunction(_) | Proposition::Disjunction(_)
                    )
                {
                    return None;
                }
                let saved = self.in_transport_at;
                self.in_transport_at = Some((self.active_goals.len() + 1, 7u8));
                let subgoal_proof = self.prove_direct_subgoal(&target).ok();
                self.in_transport_at = saved;
                subgoal_proof
            });
        let Some(premise) = premise else {
            return self.transport_with_normalized_structural_reads(goal, arrivals, selected);
        };
        let equalities: Vec<Arc<ProofNode>> = selected
            .into_iter()
            .map(|index| self.facts[index].proof_arc(&self.facts))
            .collect();
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(premise),
                equalities,
            },
        ))
    }

    /// Use the closure selected for this goal before another search can
    /// replace it. The premise must prove the checked denotation.
    pub(in crate::proofs::prove) fn transport_selected(
        &self,
        goal: Proposition,
        premise: Arc<ProofNode>,
        arrivals: bool,
    ) -> ProofNode {
        let equations = if arrivals {
            &self.arrival_equations
        } else {
            &self.equations
        };
        let equalities = self
            .transport
            .selected
            .iter()
            .map(|&index| self.facts[equations[index]].proof_arc(&self.facts))
            .collect();
        node(
            goal,
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            },
        )
    }

    pub(super) fn select_denotation_inputs(&mut self, goal: &Proposition, arrivals: bool) {
        let (equations, definitions) = if arrivals {
            (&self.arrival_equations, &self.arrival_definitions)
        } else {
            (&self.equations, &self.definitions)
        };
        crate::known::Known::transport_inputs(
            &self.facts,
            equations,
            goal,
            definitions,
            &mut self.transport,
        );
    }

    /// Compute the denotation of `goal` under the already-selected equations
    /// without allocating a snapshot of the selected equation indices.
    pub(super) fn selected_denotation_only(
        &self,
        goal: &Proposition,
        arrivals: bool,
    ) -> Option<Proposition> {
        if self.transport.selected.is_empty() {
            return None;
        }
        let equations = if arrivals {
            &self.arrival_equations
        } else {
            &self.equations
        };
        check_value_equality_denotation(
            self.context,
            goal,
            self.transport
                .selected
                .iter()
                .map(|&index| self.facts[equations[index]].proposition()),
        )
        .ok()
    }

    /// Save just the equations needed to replay this denotation after the
    /// next comparison reuses the selection scratch.
    pub(super) fn selected_denotation(
        &self,
        goal: &Proposition,
        arrivals: bool,
    ) -> Option<(Proposition, Vec<usize>)> {
        let denoted = self.selected_denotation_only(goal, arrivals)?;
        let equations = if arrivals {
            &self.arrival_equations
        } else {
            &self.equations
        };
        let inputs: Vec<_> = self
            .transport
            .selected
            .iter()
            .map(|&index| equations[index])
            .collect();
        Some((denoted, inputs))
    }

    /// Reuse normalization's exact definition closure. Unrelated arithmetic
    /// must not consume this goal's transport budget or duplicate proof trees.
    pub(in crate::proofs::prove) fn select_transport_inputs(&mut self, proposition: &Proposition) {
        self.select_denotation_inputs(proposition, false);
    }

    pub(in crate::proofs::prove) fn transported_goal(
        &mut self,
        goal: &Proposition,
    ) -> Option<Proposition> {
        self.select_transport_inputs(goal);
        if self.transport.selected.is_empty() {
            return None;
        }
        check_value_equality_denotation(
            self.context,
            goal,
            self.transport
                .selected
                .iter()
                .map(|&index| self.facts[self.equations[index]].proposition()),
        )
        .ok()
    }

    /// A comparison can publish the value of a Boolean through an implication
    /// instead of a literal equation. If the kernel decides its premise, the
    /// implication establishes the result even when the requested bit differs.
    pub(crate) fn establishes_opposite_boolean(&mut self, goal: &Proposition) -> bool {
        let Some((value, wanted)) = boolean_value_literal(goal) else {
            return false;
        };
        let opposite = Proposition::Equal(
            ScalarTerm::value(
                value,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(!wanted),
        );
        self.exact_fact(&opposite).is_some()
            || (self.has_implications
                && self.implications().candidates(&opposite).any(|position| {
                    let index = self.implications().positions[position].1;
                    let Proposition::Implication {
                        premise,
                        conclusion,
                    } = self.facts[index].proposition()
                    else {
                        return false;
                    };
                    conclusion.same_commutative_predicate(&opposite)
                        && self.closed_ref(premise.as_ref()).is_some()
                }))
    }

    /// Whether the rules cover `goal`'s form (`covered`) at this prover's
    /// program point: a value one of its equations fixes to a literal is that
    /// literal.
    pub(crate) fn has_rules_for(&mut self, goal: &Proposition) -> bool {
        let fixed = |facts: &[Fact], equations: &[usize], value| {
            equations.iter().any(|&index| {
                let equation = facts[index].proposition();
                matches!(equation,
                    Proposition::Equal(ScalarTerm::Value { id, .. }, semantic_vocabulary::scalar_integer_literal!())
                    if *id == value)
            })
        };
        if covered(
            goal,
            &|value| fixed(&self.facts, &self.equations, value),
            &|value| self.is_width_binder(value),
        ) {
            return true;
        }
        // Use the same exact definitions as proof evidence construction. A
        // checked update can expose `entry + 1 == entry + 2`: the kernel can
        // decide that comparison even though its original result was open.
        self.transported_goal(goal).is_some_and(|goal| {
            covered(
                &goal,
                &|value| fixed(&self.facts, &self.equations, value),
                &|value| self.is_width_binder(value),
            )
        })
    }

    pub(in crate::proofs::prove) fn closed_ref(
        &self,
        proposition: &Proposition,
    ) -> Option<ProofNode> {
        let judgment = self.closed_judgment(proposition)?;
        decide_primitive(self.context, proposition, judgment)
            .ok()
            .map(|()| primitive(proposition.clone(), judgment))
    }

    pub(in crate::proofs::prove) fn closed(&self, proposition: Proposition) -> Option<ProofNode> {
        if matches!(proposition, Proposition::IntegerIeeeFloatExact { .. }) {
            return proof_admission::check_integer_float_exact(self.context, &proposition)
                .ok()
                .map(|()| node(proposition, ProofRule::IntegerFloatExact));
        }
        let judgment = self.closed_judgment(&proposition)?;
        decide_primitive(self.context, &proposition, judgment)
            .ok()
            .map(|()| primitive(proposition, judgment))
    }

    fn closed_judgment(&self, proposition: &Proposition) -> Option<PrimitiveJudgment> {
        if is_open_leaf_scalar_relation(proposition) {
            return None;
        }
        let integer_conversion = |proposition: &Proposition| {
            matches!(
                proposition,
                Proposition::FloatIntegerConversion(_) | Proposition::IeeeFloatIntegerExact { .. }
            )
        };
        let judgment = if integer_conversion(proposition)
            || matches!(proposition, Proposition::Implication { premise, conclusion } if **conclusion == Proposition::Falsehood && integer_conversion(premise))
        {
            PrimitiveJudgment::ClosedFloatIntegerRelation
        } else if matches!(proposition, Proposition::ScalarIeeeFloatComparison { .. })
            || matches!(proposition, Proposition::Implication { premise, conclusion }
                if **conclusion == Proposition::Falsehood && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. }))
        {
            PrimitiveJudgment::ClosedIeeeFloatRelation
        } else {
            PrimitiveJudgment::ClosedIntegerRelation
        };
        if self.floor_only()
            && !ordering::premise_order::floor_allows_closed_comparison(proposition)
        {
            return None;
        }
        Some(judgment)
    }

    pub(in crate::proofs::prove) fn closed_math_le(
        &self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        self.closed(Proposition::IntegerMathLessOrEqual(
            left.clone(),
            right.clone(),
        ))
    }

    pub(in crate::proofs::prove) fn closed_math_lt(
        &self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        self.closed(Proposition::IntegerMathLessThan(
            left.clone(),
            right.clone(),
        ))
    }

    pub(in crate::proofs::prove) fn reflexive_eq(&self, term: &ScalarTerm) -> Option<ProofNode> {
        self.reflexive(Proposition::Equal(term.clone(), term.clone()))
    }

    pub(in crate::proofs::prove) fn antisymmetry(
        &mut self,
        goal: &Proposition,
        forward: Proposition,
        backward: Proposition,
    ) -> Result<ProofNode, Unproven> {
        let forward = self.prove(&forward)?;
        let backward = self.prove(&backward)?;
        Ok(node(
            goal.clone(),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Arc::new(forward),
                backward: Arc::new(backward),
            },
        ))
    }

    pub(in crate::proofs::prove) fn reflexive_ref(
        &self,
        proposition: &Proposition,
    ) -> Option<ProofNode> {
        if !is_syntactically_reflexive(proposition) {
            return None;
        }
        decide_primitive(
            self.context,
            proposition,
            PrimitiveJudgment::ReflexiveEquality,
        )
        .ok()
        .map(|()| primitive(proposition.clone(), PrimitiveJudgment::ReflexiveEquality))
    }

    pub(in crate::proofs::prove) fn reflexive(
        &self,
        proposition: Proposition,
    ) -> Option<ProofNode> {
        if !is_syntactically_reflexive(&proposition) {
            return None;
        }
        decide_primitive(
            self.context,
            &proposition,
            PrimitiveJudgment::ReflexiveEquality,
        )
        .ok()
        .map(|()| primitive(proposition, PrimitiveJudgment::ReflexiveEquality))
    }
}

/// Fast O(1) syntactic reject for distinct leaf relations that contain a free
/// `Value` or `MathValue` and therefore can never satisfy `ClosedIntegerRelation`
/// (reflexive `x <= x` / `x == x` stays eligible for constant-difference evaluation).
#[inline]
fn is_open_leaf_scalar_relation(proposition: &Proposition) -> bool {
    let simple_leaf = |term: &ScalarTerm| {
        matches!(
            term,
            ScalarTerm::Value { .. }
                | semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::Boolean(_)
                | ScalarTerm::IeeeFloatLiteral(_)
        )
    };
    let math_leaf = |term: &IntegerMathTerm| {
        matches!(
            term,
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
        )
    };
    match proposition {
        Proposition::LessOrEqual(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::Equal(left, right) => {
            if !simple_leaf(left) || !simple_leaf(right) {
                return false;
            }
            match (left, right) {
                (ScalarTerm::Value { id: left_id, .. }, ScalarTerm::Value { id: right_id, .. }) => {
                    left_id != right_id
                }
                (ScalarTerm::Value { .. }, _) | (_, ScalarTerm::Value { .. }) => true,
                _ => false,
            }
        }
        Proposition::IntegerMathLessOrEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right)
        | Proposition::IntegerMathEqual(left, right) => {
            if !math_leaf(left) || !math_leaf(right) {
                return false;
            }
            match (left, right) {
                (
                    IntegerMathTerm::MathValue {
                        value: left_value, ..
                    },
                    IntegerMathTerm::MathValue {
                        value: right_value, ..
                    },
                ) => left_value != right_value,
                (IntegerMathTerm::MathValue { .. }, _) | (_, IntegerMathTerm::MathValue { .. }) => {
                    true
                }
                _ => false,
            }
        }
        Proposition::Truth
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
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

#[inline]
fn is_syntactically_reflexive(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Equal(left, right) => left == right,
        Proposition::IntegerMathEqual(left, right) => left == right,
        Proposition::ContentConservation(conservation) => {
            conservation.left() == conservation.right()
        }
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
