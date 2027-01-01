// Mathematical integer interval and correlated affine image search for arithmetic bounds and landing.

use super::super::*;

impl<'a> Prover<'a> {
    /// `0 <= a - b` for an unsigned exact subtract, from `b <= a` between the
    /// two values: the kernel's correlated unsigned subtract maps that
    /// relation to the lower carrier bound of the difference.
    pub(in crate::proofs::prove) fn correlated_subtract(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let (IntegerMathTerm::IntegerLiteral(limit), IntegerMathTerm::Subtract(first, second)) =
            (left, right)
        else {
            return None;
        };
        if limit.magnitude() != 0 || limit.negative() {
            return None;
        }
        if let (
            IntegerMathTerm::MathValue {
                source_type,
                value: minuend,
            },
            IntegerMathTerm::MathValue {
                source_type: other,
                value: subtrahend,
            },
        ) = (first.as_ref(), second.as_ref())
            && source_type == other
        {
            let scalar_type = ScalarType::Integer(*source_type);
            let minuend = ScalarTerm::value(*minuend, scalar_type);
            let subtrahend = ScalarTerm::value(*subtrahend, scalar_type);
            if let Ok(relation) = self.prove_direct_subgoal(&Proposition::LessOrEqual(
                subtrahend.clone(),
                minuend.clone(),
            )) && let Ok(target) =
                ScalarTerm::exact_integer_subtract(*source_type, minuend, subtrahend.clone())
            {
                let witness = IntegerAffineWitness {
                    root: subtrahend,
                    target,
                    definition_axioms: Vec::new(),
                    literal_axioms: Vec::new(),
                };
                if let Ok(form) =
                    check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness)
                    && let Ok(image) = map_integer_affine_bound(&form, &relation.conclusion)
                {
                    let goal = Proposition::IntegerMathLessOrEqual(left.clone(), right.clone());
                    if image == goal {
                        return Some(node(
                            goal,
                            ProofRule::IntegerAffineBound {
                                root_bound: Arc::new(relation),
                                witness: std::sync::Arc::new(witness),
                            },
                        ));
                    }
                }
            }
        }
        // Cross-carrier or literal subtraction (`0 <= a - b`, such as
        // `address - u64`): prove `b <= a` and translate by `-b`.
        let ordered = self
            .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                second.as_ref().clone(),
                first.as_ref().clone(),
            ))
            .ok()?;
        let translated = translate(
            ordered,
            IntegerMathTerm::Subtract(Box::new(left.clone()), second.clone()),
        )?;
        let (trans_low, trans_high) = ends(&translated)?;
        let into = self.closed(Proposition::IntegerMathLessOrEqual(
            left.clone(),
            trans_low.clone(),
        ))?;
        let out = self.closed(Proposition::IntegerMathLessOrEqual(
            trans_high.clone(),
            right.clone(),
        ))?;
        chain_math(chain_math(into, translated)?, out)
    }

    pub(in crate::proofs::prove) fn arithmetic_interval(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Result<ProofNode, Unproven> {
        let (term, limit, direction) = match (left, right) {
            (term, IntegerMathTerm::IntegerLiteral(_)) => (term, right, Direction::Upper),
            (IntegerMathTerm::IntegerLiteral(_), term) => (term, left, Direction::Lower),
            (term, limit)
                if proof_admission::ClosedIntegerEvaluator::default()
                    .evaluate_closed(limit)
                    .ok()
                    .flatten()
                    .is_some() =>
            {
                (term, limit, Direction::Upper)
            }
            (limit, term)
                if proof_admission::ClosedIntegerEvaluator::default()
                    .evaluate_closed(limit)
                    .ok()
                    .flatten()
                    .is_some() =>
            {
                (term, limit, Direction::Lower)
            }
            (term @ IntegerMathTerm::Add(..), _) => (term, right, Direction::Upper),
            (_, term @ IntegerMathTerm::Add(..)) => (term, left, Direction::Lower),
            _ => return Err("arithmetic goal between two open terms"),
        };
        if self.assumptions.scoped_depth == 0
            && let Some(entry) = self.arithmetic_image_table[direction.index()].get(term)
            && let Ok(cached) = &entry.best
            && let Ok(proof) = self.land(cached.clone(), term, limit, direction)
        {
            return Ok(proof);
        }
        let saved_hit_mask = std::mem::replace(&mut self.active_goal_hit_mask, 0);
        let saved_hit_overflow = std::mem::replace(&mut self.active_goal_hit_overflow, false);
        let saved_landing_truncated = std::mem::replace(&mut self.subgoal_landing_truncated, false);
        let saved_hit_in_progress = std::mem::replace(&mut self.bound_hit_in_progress, false);
        let (interval_image, related) = match self.arithmetic_images(term, direction, Some(limit)) {
            Ok(pair) => pair,
            Err(err) => {
                self.active_goal_hit_mask |= saved_hit_mask;
                self.active_goal_hit_overflow |= saved_hit_overflow;
                self.subgoal_landing_truncated |= saved_landing_truncated;
                self.bound_hit_in_progress |= saved_hit_in_progress;
                return Err(err);
            }
        };
        let inner_hit_mask = self.active_goal_hit_mask;
        let inner_hit_overflow = self.active_goal_hit_overflow;
        let inner_landing_truncated = self.subgoal_landing_truncated;
        let inner_hit_in_progress = self.bound_hit_in_progress;
        self.active_goal_hit_mask = saved_hit_mask | inner_hit_mask;
        self.active_goal_hit_overflow = saved_hit_overflow || inner_hit_overflow;
        self.subgoal_landing_truncated = saved_landing_truncated || inner_landing_truncated;
        self.bound_hit_in_progress = saved_hit_in_progress || inner_hit_in_progress;
        if self.assumptions.scoped_depth == 0
            && !self.steps_exhausted
            && !inner_hit_in_progress
            && inner_hit_mask == 0
            && !inner_hit_overflow
            && !inner_landing_truncated
        {
            let best_image = match (&interval_image, &related) {
                (Ok(interval_node), Some(related_node)) => {
                    if direction.improves_image(related_node, Some(interval_node)) {
                        Some(related_node.clone())
                    } else {
                        Some(interval_node.clone())
                    }
                }
                (Ok(interval_node), None) => Some(interval_node.clone()),
                (Err(_), Some(related_node)) => Some(related_node.clone()),
                (Err(_), None) => None,
            };
            if let Some(best_node) = best_image {
                let table = &mut self.arithmetic_image_table[direction.index()];
                let should_update = if let Some(existing) = table.get(term) {
                    if existing.complete {
                        false
                    } else {
                        match &existing.best {
                            Ok(prev) => direction.improves_image(&best_node, Some(prev)),
                            Err(_) => true,
                        }
                    }
                } else {
                    true
                };
                if should_update {
                    table.insert(
                        term.clone(),
                        ArithmeticImageEntry {
                            best: Ok(best_node),
                            complete: false,
                        },
                    );
                }
            }
        }
        let interval = interval_image.and_then(|image| self.land(image, term, limit, direction));
        if interval.is_ok() {
            return interval;
        }
        if let Some(related) = related
            && let Ok(proof) = self.land(related, term, limit, direction)
        {
            return Ok(proof);
        }
        interval
    }

    /// Choose the tightest comparable endpoint for callers that need a
    /// literal bound. Safety goals can try the correlated proof separately.
    pub(in crate::proofs::prove) fn arithmetic_image(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        if self.assumptions.scoped_depth == 0
            && let Some(entry) = self.arithmetic_image_table[direction.index()].get(term)
            && entry.complete
        {
            return entry.best.clone();
        }
        let saved_hit_mask = std::mem::replace(&mut self.active_goal_hit_mask, 0);
        let saved_hit_overflow = std::mem::replace(&mut self.active_goal_hit_overflow, false);
        let saved_landing_truncated = std::mem::replace(&mut self.subgoal_landing_truncated, false);
        let saved_hit_in_progress = std::mem::replace(&mut self.bound_hit_in_progress, false);
        let result = (|| {
            let (interval, related) = self.arithmetic_images(term, direction, None)?;
            let Some(related) = related else {
                return interval;
            };
            let Ok(interval) = interval else {
                return Ok(related);
            };
            let stronger = direction.improves_image(&related, Some(&interval));
            Ok(if stronger { related } else { interval })
        })();
        let inner_hit_mask = self.active_goal_hit_mask;
        let inner_hit_overflow = self.active_goal_hit_overflow;
        let inner_landing_truncated = self.subgoal_landing_truncated;
        let inner_hit_in_progress = self.bound_hit_in_progress;
        self.active_goal_hit_mask = saved_hit_mask | inner_hit_mask;
        self.active_goal_hit_overflow = saved_hit_overflow || inner_hit_overflow;
        self.subgoal_landing_truncated = saved_landing_truncated || inner_landing_truncated;
        self.bound_hit_in_progress = saved_hit_in_progress || inner_hit_in_progress;
        if self.assumptions.scoped_depth == 0
            && !self.steps_exhausted
            && !inner_hit_in_progress
            && inner_hit_mask == 0
            && !inner_hit_overflow
            && !inner_landing_truncated
        {
            self.arithmetic_image_table[direction.index()].insert(
                term.clone(),
                ArithmeticImageEntry {
                    best: result.clone(),
                    complete: true,
                },
            );
        }
        result
    }

    /// Bound the mathematical expression itself. A correlated premise can
    /// retain an open endpoint the operands' separate ranges lose.
    pub(in crate::proofs::prove) fn arithmetic_images(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Result<(Result<ProofNode, Unproven>, Option<ProofNode>), Unproven> {
        self.with_search_stack(|prover| {
            prover.arithmetic_images_entered(term, direction, preferred)
        })
    }

    fn arithmetic_images_entered(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Result<(Result<ProofNode, Unproven>, Option<ProofNode>), Unproven> {
        if let IntegerMathTerm::Embed(scalar) = term {
            if matches!(
                scalar.as_ref(),
                ScalarTerm::Value { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::Application { .. }
            ) {
                return Err("embedded arithmetic does not expand");
            }
            let lifted = lift_exact_integer_order(&Proposition::LessOrEqual(
                scalar.as_ref().clone(),
                scalar.as_ref().clone(),
            ));
            let Some(Proposition::IntegerMathLessOrEqual(expanded, _)) = &lifted else {
                return Err("embedded arithmetic is not exact integer arithmetic");
            };
            let expanded = expanded.clone();
            if &expanded == term {
                return Err("embedded arithmetic does not expand");
            }
            let (first, second) = if term <= &expanded {
                (term, &expanded)
            } else {
                (&expanded, term)
            };
            let equality = self
                .closed(Proposition::IntegerMathEqual(first.clone(), second.clone()))
                .ok_or("the kernel refuses the exact arithmetic identity")?;
            let (interval, related) = self.arithmetic_images(&expanded, direction, preferred)?;
            let restate = |image: ProofNode| -> Result<ProofNode, Unproven> {
                let (conclusion, endpoint) = match (&image.conclusion, direction) {
                    (Proposition::IntegerMathLessOrEqual(actual, limit), Direction::Upper)
                        if actual == &expanded =>
                    {
                        (
                            Proposition::IntegerMathLessOrEqual(term.clone(), limit.clone()),
                            0,
                        )
                    }
                    (Proposition::IntegerMathLessOrEqual(limit, actual), Direction::Lower)
                        if actual == &expanded =>
                    {
                        (
                            Proposition::IntegerMathLessOrEqual(limit.clone(), term.clone()),
                            1,
                        )
                    }
                    _ => return Err("the expanded arithmetic bound names a different term"),
                };
                Ok(node(
                    conclusion,
                    ProofRule::IntegerOrderSubstitution {
                        relation: Arc::new(image),
                        equality: Arc::new(equality.clone()),
                        endpoint,
                    },
                ))
            };
            return Ok((
                interval.and_then(restate),
                related.and_then(|image| restate(image).ok()),
            ));
        }
        if let IntegerMathTerm::Add(inner, addend) = term
            && matches!(addend.as_ref(), IntegerMathTerm::IntegerLiteral(_))
            && !matches!(
                inner.as_ref(),
                IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
            )
            // A literal-only inner term has no value to translate; the kernel
            // evaluates it, and recursing here only repeats a failing search.
            && !closed_mathematical(inner, &|_| false)
        {
            let inner_bound = self.arithmetic_image(inner, direction)?;
            let Proposition::IntegerMathLessOrEqual(left, right) = &inner_bound.conclusion else {
                return Err("the inner arithmetic bound is not an order");
            };
            let conclusion = Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::Add(Box::new(left.clone()), addend.clone()),
                IntegerMathTerm::Add(Box::new(right.clone()), addend.clone()),
            );
            let image = self.normalize_image_endpoint(
                node(
                    conclusion,
                    ProofRule::IntegerMathOrderTranslation {
                        relation: Arc::new(inner_bound),
                        addend: Arc::new((**addend).clone()),
                    },
                ),
                direction,
            );
            if !super::mathematical_bounds::image_makes_progress(term, &image, direction) {
                return Err("translated arithmetic bound image makes no progress");
            }
            return Ok((Ok(image), None));
        }
        if let IntegerMathTerm::Add(first, second) = term {
            let target = arithmetic_target(Arithmetic::Add, first, second).ok();
            let interval = target
                .as_ref()
                .ok_or("sum has no scalar signature")
                .and_then(|target| {
                    let operands = target.operands();
                    let [left, right] = operands.as_slice() else {
                        return Err("sum term does not have two operands");
                    };
                    self.image(Arithmetic::Add, left, right, target.clone(), direction)
                })
                .or_else(|_| self.mathematical_sum_image(first, second, direction));
            if interval.as_ref().is_ok_and(|image| {
                preferred.is_some_and(|limit| {
                    super::mathematical_bounds::image_satisfies(image, limit, direction)
                })
            }) {
                return Ok((interval, None));
            }
            let related = self.related_image(target.as_ref(), term, direction, preferred);
            return Ok((interval, related));
        }
        if let IntegerMathTerm::Subtract(first, second) = term {
            let target = arithmetic_target(Arithmetic::Subtract, first, second).ok();
            let interval = target
                .as_ref()
                .ok_or("difference has no scalar signature")
                .and_then(|target| {
                    let operands = target.operands();
                    let [left, right] = operands.as_slice() else {
                        return Err("difference term does not have two operands");
                    };
                    self.image(Arithmetic::Subtract, left, right, target.clone(), direction)
                })
                .or_else(|_| self.mathematical_difference_image(first, second, direction));
            if interval.as_ref().is_ok_and(|image| {
                preferred.is_some_and(|limit| {
                    super::mathematical_bounds::image_satisfies(image, limit, direction)
                })
            }) {
                return Ok((interval, None));
            }
            let related = self.related_image(target.as_ref(), term, direction, preferred);
            return Ok((interval, related));
        }
        let (operation, first, second) = match term {
            IntegerMathTerm::Add(first, second) => (Arithmetic::Add, first, second),
            IntegerMathTerm::Subtract(first, second) => (Arithmetic::Subtract, first, second),
            IntegerMathTerm::Multiply(first, second) => (Arithmetic::Multiply, first, second),
            IntegerMathTerm::ShiftLeft { value, count } => {
                let leaf = |term: &IntegerMathTerm| match term {
                    IntegerMathTerm::MathValue { source_type, value } => Ok((
                        *source_type,
                        ScalarTerm::value(*value, ScalarType::Integer(*source_type)),
                    )),
                    IntegerMathTerm::IntegerLiteral(_)
                    | IntegerMathTerm::Embed(_)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..) => Err("shift operand is not a value"),
                };
                let (value_type, value) = leaf(value)?;
                let (count_type, count) = leaf(count)?;
                let shift =
                    ScalarTerm::exact_integer_shift_left(value_type, count_type, value, count)
                        .map_err(|_| "shift term")?;
                return Ok((self.shift_image(&shift, direction), None));
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                let interval = self.value_image(*source_type, *value, term, direction);
                if interval.as_ref().is_ok_and(|image| {
                    preferred.is_some_and(|limit| {
                        super::mathematical_bounds::image_satisfies(image, limit, direction)
                    })
                }) {
                    return Ok((interval, None));
                }
                let related = self.related_image(None, term, direction, preferred);
                return Ok((interval, related));
            }
            IntegerMathTerm::IntegerLiteral(_) => {
                let bound = self
                    .closed(Proposition::IntegerMathLessOrEqual(
                        term.clone(),
                        term.clone(),
                    ))
                    .ok_or("the kernel refuses the literal bound");
                return Ok((bound, None));
            }
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => return Err("arithmetic goal over a single term"),
        };
        let target = arithmetic_target(operation, first, second)?;
        let operands = target.operands();
        let [first, second] = operands.as_slice() else {
            return Err("arithmetic term does not have two operands");
        };
        let interval = self.image(operation, first, second, target.clone(), direction);
        if interval.as_ref().is_ok_and(|image| {
            preferred.is_some_and(|limit| {
                super::mathematical_bounds::image_satisfies(image, limit, direction)
            })
        }) {
            return Ok((interval, None));
        }
        let related = self.related_image(Some(&target), term, direction, preferred);
        Ok((interval, related))
    }

    /// Scalar order facts that can share a value with `target_values` either
    /// directly or through one value-definition axiom, in original fact order.
    fn related_order_candidates(&self, target_values: &[ValueId]) -> Vec<usize> {
        let all_scalar_orders = || {
            self.facts
                .iter()
                .enumerate()
                .filter_map(|(index, fact)| {
                    matches!(
                        fact.proposition(),
                        Proposition::LessOrEqual(..) | Proposition::LessThan(..)
                    )
                    .then_some(index)
                })
                .collect()
        };
        if target_values.is_empty()
            || target_values
                .iter()
                .any(|&value| !self.bound_facts().tracks_value(value))
        {
            return all_scalar_orders();
        }
        let mut candidates: Vec<usize> = Vec::new();
        let mut related_defined: Vec<ValueId> = Vec::new();
        let mut inspect_fact = |fact_index: usize| -> bool {
            match self.facts[fact_index].proposition() {
                Proposition::LessOrEqual(..) | Proposition::LessThan(..) => {
                    candidates.push(fact_index);
                }
                Proposition::Equal(eq_left, eq_right) if self.facts[fact_index].axiom.is_some() => {
                    for side in [eq_left, eq_right] {
                        if let ScalarTerm::Value { id, .. } = side
                            && !target_values.contains(id)
                            && !related_defined.contains(id)
                            && self
                                .definitions
                                .get(*id)
                                .and_then(|slot| *slot)
                                .is_some_and(|definition| self.equations[definition] == fact_index)
                        {
                            if !self.bound_facts().tracks_value(*id) {
                                return false;
                            }
                            related_defined.push(*id);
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
            true
        };
        for &fact_index in &self.bound_facts().fallback {
            if !inspect_fact(fact_index) {
                return all_scalar_orders();
            }
        }
        for &value in target_values {
            if !self
                .bound_facts()
                .for_each_value_fact(value, &mut inspect_fact)
            {
                return all_scalar_orders();
            }
        }
        for definition_id in related_defined {
            let _ = self
                .bound_facts()
                .for_each_value_fact(definition_id, |fact_index| {
                    if matches!(
                        self.facts[fact_index].proposition(),
                        Proposition::LessOrEqual(..) | Proposition::LessThan(..)
                    ) {
                        candidates.push(fact_index);
                    }
                    true
                });
        }
        if candidates.len() > 1 {
            candidates.sort_unstable();
            candidates.dedup();
        }
        candidates
    }

    /// Separate operand ranges lose constraints such as an addition's remaining
    /// capacity. Offer the retained relations and their exact definitions to the
    /// existing affine checker; it alone decides which bound follows.
    pub(in crate::proofs::prove) fn related_image(
        &mut self,
        target: Option<&ScalarTerm>,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Option<ProofNode> {
        if self.floor_only() {
            return self.mathematical_relation_image(term, direction, preferred);
        }
        let Some(target) = target else {
            let direct = self.mathematical_relation_image(term, direction, preferred);
            if direct.as_ref().is_some_and(|image| {
                !preferred.is_some_and(|limit| {
                    !super::mathematical_bounds::image_satisfies(image, limit, direction)
                })
            }) {
                return direct;
            }
            return self
                .mathematical_composed_image(term, direction, preferred)
                .or(direct);
        };
        let mut fallback = None;
        if self.bound_facts().has_scalar_order() {
            let mut target_values = Vec::new();
            collect_term_values(target, &mut target_values);
            let order_fact_indices = self.related_order_candidates(&target_values);
            if !order_fact_indices.is_empty() {
                let mut transport = None;
                let mut checked_roots: CandidateMap<&ScalarTerm, Option<usize>> =
                    CandidateMap::default();
                let mut witnesses: Vec<(IntegerAffineWitness, _)> = Vec::new();
                // Pass 0 checks `target` as written; pass 1 commutes `Add`/`Multiply`
                // operands so the affine checker can root at either side.
                for pass in 0..2 {
                    let exchanged;
                    let active_target = if pass == 0 {
                        target
                    } else {
                        exchanged = match target {
                            ScalarTerm::ExactIntegerAdd {
                                scalar_type,
                                left,
                                right,
                            } if left != right => ScalarTerm::exact_integer_add(
                                *scalar_type,
                                right.as_ref().clone(),
                                left.as_ref().clone(),
                            )
                            .ok(),
                            ScalarTerm::ExactIntegerMultiply {
                                scalar_type,
                                left,
                                right,
                            } if left != right => ScalarTerm::exact_integer_multiply(
                                *scalar_type,
                                right.as_ref().clone(),
                                left.as_ref().clone(),
                            )
                            .ok(),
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
                        };
                        let Some(exchanged) = exchanged.as_ref() else {
                            break;
                        };
                        checked_roots.clear();
                        witnesses.clear();
                        exchanged
                    };
                    for &order_index in order_fact_indices.iter() {
                        let fact = &self.facts[order_index];
                        let (left, right, strict) = match fact.proposition() {
                            Proposition::LessOrEqual(left, right) => (left, right, false),
                            Proposition::LessThan(left, right) => (left, right, true),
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
                            | Proposition::ModelSpecificWritten { .. } => continue,
                        };
                        for (root_endpoint, root) in [left, right].into_iter().enumerate() {
                            if !target_values.is_empty()
                                && matches!(root, semantic_vocabulary::scalar_integer_literal!())
                            {
                                continue;
                            }
                            let def_fact_and_axiom = match root {
                                ScalarTerm::Value { id, .. } => {
                                    self.definitions.get(*id).and_then(|slot| *slot).and_then(
                                        |definition| {
                                            let fact_index = self.equations[definition];
                                            self.facts[fact_index]
                                                .axiom
                                                .map(|axiom_index| (fact_index, axiom_index))
                                        },
                                    )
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
                                | ScalarTerm::IeeeFloatBits { .. } => None,
                            };
                            if !target_values.is_empty()
                                && !term_shares_value(root, &target_values)
                                && !def_fact_and_axiom.is_some_and(|(fact_index, _)| {
                                    matches!(
                                        self.facts[fact_index].proposition(),
                                        Proposition::Equal(eq_left, eq_right)
                                            if term_shares_value(eq_left, &target_values)
                                                || term_shares_value(eq_right, &target_values)
                                    )
                                })
                            {
                                continue;
                            }
                            let recorded_index = if let Some(&found) = checked_roots.get(root) {
                                found
                            } else {
                                let mut witness = IntegerAffineWitness {
                                    root: root.clone(),
                                    target: active_target.clone(),
                                    definition_axioms: Vec::new(),
                                    literal_axioms: Vec::new(),
                                };
                                if let Some((_, index)) = def_fact_and_axiom {
                                    witness.definition_axioms.push(index);
                                    witness.literal_axioms.push(None);
                                }
                                let entry = check_integer_affine_witness(
                                    self.context,
                                    self.contiguous_axioms(),
                                    &witness,
                                )
                                .ok()
                                .map(|form| {
                                    let index = witnesses.len();
                                    witnesses.push((witness, form));
                                    index
                                });
                                checked_roots.insert(root, entry);
                                entry
                            };
                            let Some(witness_index) = recorded_index else {
                                continue;
                            };
                            let (witness, form) = &witnesses[witness_index];
                            let order = Proposition::LessOrEqual(left.clone(), right.clone());
                            let (conclusion, transported) = match map_integer_affine_bound(
                                form, &order,
                            ) {
                                Ok(conclusion) => (conclusion, None),
                                Err(_) => {
                                    let ScalarTerm::ExactIntegerAdd { left: operand, .. } =
                                        active_target
                                    else {
                                        continue;
                                    };
                                    let other = if root_endpoint == 0 { right } else { left };
                                    let is_undefined_value = |term: &ScalarTerm| {
                                        matches!(
                                            term,
                                            ScalarTerm::Value { id, .. }
                                                if self.definitions.get(*id).copied().flatten().is_none()
                                        )
                                    };
                                    if other != operand.as_ref()
                                        && ((matches!(
                                            other,
                                            semantic_vocabulary::scalar_integer_literal!()
                                        ) && is_undefined_value(operand))
                                            || (matches!(
                                                operand.as_ref(),
                                                semantic_vocabulary::scalar_integer_literal!()
                                            ) && is_undefined_value(other))
                                            || (is_undefined_value(other)
                                                && is_undefined_value(operand)))
                                    {
                                        continue;
                                    }
                                    let aligned = if root_endpoint == 0 {
                                        Proposition::LessOrEqual(
                                            root.clone(),
                                            operand.as_ref().clone(),
                                        )
                                    } else {
                                        Proposition::LessOrEqual(
                                            operand.as_ref().clone(),
                                            root.clone(),
                                        )
                                    };
                                    let Ok(conclusion) = map_integer_affine_bound(form, &aligned)
                                    else {
                                        continue;
                                    };
                                    let scratch = transport.get_or_insert_with(|| {
                                        crate::known::TransportInputs::new(self.equations.len())
                                    });
                                    let Some(equalities) =
                                        self.order_transport(&order, &aligned, scratch)
                                    else {
                                        continue;
                                    };
                                    (conclusion, Some((aligned, equalities)))
                                }
                            };
                            let (actual, limit, endpoint) = match (&conclusion, direction) {
                                (
                                    Proposition::IntegerMathLessOrEqual(actual, limit),
                                    Direction::Upper,
                                ) => (actual, limit, 0),
                                (
                                    Proposition::IntegerMathLessOrEqual(limit, actual),
                                    Direction::Lower,
                                ) => (actual, limit, 1),
                                (
                                    Proposition::Truth
                                    | Proposition::Falsehood
                                    | Proposition::Atom(..)
                                    | Proposition::CpuSupports(..)
                                    | Proposition::Equal(..)
                                    | Proposition::LessThan(..)
                                    | Proposition::LessOrEqual(..)
                                    | Proposition::IntegerMathEqual(..)
                                    | Proposition::IntegerMathLessThan(..)
                                    | Proposition::IeeeFloatComparison { .. }
                                    | Proposition::ScalarIeeeFloatComparison { .. }
                                    | Proposition::StructuralCaseMembership { .. }
                                    | Proposition::Conjunction(..)
                                    | Proposition::Disjunction(..)
                                    | Proposition::Implication { .. }
                                    | Proposition::ContentConservation(..)
                                    | Proposition::FloatIntegerConversion(..)
                                    | Proposition::IeeeFloatIntegerExact { .. }
                                    | Proposition::IntegerIeeeFloatExact { .. }
                                    | Proposition::DeclarationIdentity(..)
                                    | Proposition::IsMere(..)
                                    | Proposition::Squash(..)
                                    | Proposition::Boxed(..)
                                    | Proposition::Universal { .. }
                                    | Proposition::PortWritten { .. }
                                    | Proposition::ModelSpecificWritten { .. },
                                    Direction::Lower | Direction::Upper,
                                ) => continue,
                            };
                            let goal = match direction {
                                Direction::Upper => {
                                    Proposition::IntegerMathLessOrEqual(term.clone(), limit.clone())
                                }
                                Direction::Lower => {
                                    Proposition::IntegerMathLessOrEqual(limit.clone(), term.clone())
                                }
                            };
                            // Commuting the operands must itself have checked evidence.
                            // This also rejects an image for a different expression.
                            let (first, second) = if actual <= term {
                                (actual, term)
                            } else {
                                (term, actual)
                            };
                            let Some(equality) = self.closed(Proposition::IntegerMathEqual(
                                first.clone(),
                                second.clone(),
                            )) else {
                                continue;
                            };
                            let mut premise = fact.proof(&self.facts);
                            if strict {
                                premise = node(
                                    order.clone(),
                                    ProofRule::IntegerOrderWeakening {
                                        relation: Arc::new(premise),
                                    },
                                );
                            }
                            if let Some((aligned, equalities)) = transported {
                                premise = node(
                                    aligned,
                                    ProofRule::ValueEqualityTransport {
                                        premise: Arc::new(premise),
                                        equalities,
                                    },
                                );
                            }
                            let preferred = preferred.map_or_else(
                                || matches!(limit, IntegerMathTerm::IntegerLiteral(_)),
                                |preferred| {
                                    if preferred == limit {
                                        return true;
                                    }
                                    compare_integer_math_terms(limit, preferred)
                                        .ok()
                                        .flatten()
                                        .is_some_and(|ordering| match direction {
                                            Direction::Upper => ordering.is_le(),
                                            Direction::Lower => ordering.is_ge(),
                                        })
                                },
                            );
                            let image = node(
                                conclusion,
                                ProofRule::IntegerAffineBound {
                                    root_bound: Arc::new(premise),
                                    witness: std::sync::Arc::new(witness.clone()),
                                },
                            );
                            let candidate = node(
                                goal,
                                ProofRule::IntegerOrderSubstitution {
                                    relation: Arc::new(image),
                                    equality: Arc::new(equality),
                                    endpoint,
                                },
                            );
                            if preferred {
                                return Some(candidate);
                            }
                            if fallback.is_none() {
                                fallback = Some(candidate);
                            }
                        }
                    }
                }
            }
        }
        // Existing scalar successes return above. A literal-bound query has
        // no unmet requested limit that needs another search through the facts.
        if preferred.is_none() {
            return fallback;
        }
        if direction == Direction::Upper
            && let Some(image) = self.remaining_capacity_image(target, term)
            && preferred.is_some_and(|limit| {
                super::mathematical_bounds::image_satisfies(&image, limit, direction)
            })
        {
            return Some(image);
        }
        let mathematical = self.mathematical_relation_image(term, direction, preferred);
        if mathematical.as_ref().is_some_and(|image| {
            preferred.is_some_and(|limit| {
                super::mathematical_bounds::image_satisfies(image, limit, direction)
            })
        }) {
            return mathematical;
        }
        self.mathematical_composed_image(term, direction, preferred)
            .or(fallback)
            .or(mathematical)
    }

    /// A normalized guard may spell the constant or conversion where the
    /// operation names its SSA result. Retain the exact definitions that
    /// make the two orders denote the same operands.
    pub(in crate::proofs::prove) fn order_transport(
        &self,
        retained: &Proposition,
        aligned: &Proposition,
        transport: &mut crate::known::TransportInputs,
    ) -> Option<Vec<Arc<ProofNode>>> {
        crate::known::Known::transport_inputs(
            &self.facts,
            &self.equations,
            aligned,
            &self.definitions,
            transport,
        );
        let definitions = || {
            transport
                .selected
                .iter()
                .map(|&index| self.facts[self.equations[index]].proposition())
        };
        let checked = CheckedValueEquations::check(self.context, definitions()).ok()?;
        let actual = checked.denotation(retained).ok()?;
        let needed = checked.denotation(aligned).ok()?;
        (actual == needed).then(|| {
            transport
                .selected
                .iter()
                .map(|&index| self.facts[self.equations[index]].proof_arc(&self.facts))
                .collect()
        })
    }

    /// The goal `term <= limit` (or `limit <= term`) from `affine`, the
    /// kernel's image bound on `term`: the image itself when it is the goal,
    /// or chained with the closed relation between the image and the limit.
    pub(in crate::proofs::prove) fn land(
        &mut self,
        affine: ProofNode,
        term: &IntegerMathTerm,
        limit: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let image = affine.conclusion.clone();
        let image_term = match (&image, direction) {
            (Proposition::IntegerMathLessOrEqual(term, _), Direction::Upper)
            | (Proposition::IntegerMathLessOrEqual(_, term), Direction::Lower) => term,
            _ => return Err("the bound image points the other way"),
        };
        if image_term != term {
            return Err("the bound image is not the goal's term");
        }
        let goal = match direction {
            Direction::Upper => Proposition::IntegerMathLessOrEqual(term.clone(), limit.clone()),
            Direction::Lower => Proposition::IntegerMathLessOrEqual(limit.clone(), term.clone()),
        };
        if image == goal {
            return Ok(affine);
        }
        let (image_left, image_right) = match &image {
            Proposition::IntegerMathLessOrEqual(left, right) => (left, right),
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
            | Proposition::ModelSpecificWritten { .. } => {
                return Err("the bound image is not an order");
            }
        };
        let (gap_lhs, gap_rhs) = match direction {
            Direction::Upper => (image_right, limit),
            Direction::Lower => (limit, image_left),
        };
        let gap = Proposition::IntegerMathLessOrEqual(gap_lhs.clone(), gap_rhs.clone());
        let bridged = if let Some(proof) = self.closed(gap.clone()) {
            proof
        } else if matches!(gap_lhs, IntegerMathTerm::IntegerLiteral(_))
            && matches!(gap_rhs, IntegerMathTerm::IntegerLiteral(_))
        {
            return Err(
                "the operands' bounds exceed the carrier and may lie outside its representable range",
            );
        } else if self.landing_depth >= MAX_LANDING_DEPTH {
            self.subgoal_landing_truncated = true;
            return Err("arithmetic interval search exceeded its nesting limit");
        } else {
            self.landing_depth += 1;
            let bridged = self.prove_direct_subgoal(&gap);
            self.landing_depth -= 1;
            bridged.map_err(|_| "the operands' bounds exceed the carrier and may lie outside its representable range")?
        };
        let (first_step, second_step) = match direction {
            Direction::Upper => (affine, bridged),
            Direction::Lower => (bridged, affine),
        };
        Ok(node(
            goal,
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first_step),
                middle_less_or_equal_right: Arc::new(second_step),
            },
        ))
    }
}
