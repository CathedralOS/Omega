//! Bounds on mathematical sums retain each operand's own integer type.

use super::super::*;
use proof_admission::ClosedIntegerEvaluator;
use semantic_vocabulary::IntegerMathLiteral;

/// Find the offset left after isolating one occurrence of the subject in
/// exact addition and subtraction. The remaining terms keep their own bounds.
fn offset_from(term: &IntegerMathTerm, subject: &IntegerMathTerm) -> Option<IntegerMathTerm> {
    if term == subject {
        return Some(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
    }
    match term {
        IntegerMathTerm::Add(left, right) => {
            for (base, offset) in [(left, right), (right, left)] {
                if base.as_ref() == subject {
                    return Some(offset.as_ref().clone());
                }
                if let Some(inner) = offset_from(base, subject) {
                    return Some(IntegerMathTerm::Add(Box::new(inner), offset.clone()));
                }
            }
            None
        }
        IntegerMathTerm::Subtract(left, right) => Some(IntegerMathTerm::Subtract(
            Box::new(offset_from(left, subject)?),
            right.clone(),
        )),
        IntegerMathTerm::Embed(scalar)
            if matches!(
                scalar.as_ref(),
                ScalarTerm::ExactIntegerAdd { .. } | ScalarTerm::ExactIntegerSubtract { .. }
            ) =>
        {
            let reflexive =
                Proposition::LessOrEqual(scalar.as_ref().clone(), scalar.as_ref().clone());
            let Proposition::IntegerMathLessOrEqual(ref expanded, _) =
                lift_exact_integer_order(&reflexive)?
            else {
                return None;
            };
            (expanded != term)
                .then(|| offset_from(expanded, subject))
                .flatten()
        }
        _ => None,
    }
}

impl Prover<'_> {
    /// A sum's bound and an addend's range bound the remaining operand. Cancel
    /// the addend in mathematical integers before returning to the carrier.
    pub(in crate::proofs::prove) fn project_arithmetic_bound(
        &mut self,
        subject: &ScalarTerm,
        order: &Proposition,
        direction: Direction,
        proof: impl FnOnce(&Self) -> ProofNode,
    ) -> Option<Bound> {
        let subject_math = IntegerMathTerm::embed(subject.clone())?;
        let (_, left, right) = ordering::premise_order::math_order(order)?;
        let open = match direction {
            Direction::Upper => left,
            Direction::Lower => right,
        };
        if open == &subject_math {
            return None;
        }
        let offset = offset_from(open, &subject_math)?;
        let relation = self.mathematical_order_image(proof(self), open, direction)?;
        let (left, right) = ends(&relation)?;
        let limit = match direction {
            Direction::Upper => right,
            Direction::Lower => left,
        };
        let limit_image = self
            .mathematical_difference_image(limit, &offset, direction)
            .ok()?;
        let (low, high) = ends(&limit_image)?;
        let shifted = match direction {
            Direction::Upper => low,
            Direction::Lower => high,
        };
        let projected = match direction {
            Direction::Upper => {
                Proposition::IntegerMathLessOrEqual(subject_math.clone(), shifted.clone())
            }
            Direction::Lower => {
                Proposition::IntegerMathLessOrEqual(shifted.clone(), subject_math.clone())
            }
        };
        let cancel = IntegerMathTerm::Subtract(
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
            Box::new(offset),
        );
        let projected = self.translate_mathematical_order(relation, cancel, &projected)?;
        let image = match direction {
            Direction::Upper => chain_math(projected, limit_image)?,
            Direction::Lower => chain_math(limit_image, projected)?,
        };
        let unchanged = self.reflexive(Proposition::IntegerMathEqual(
            subject_math.clone(),
            subject_math,
        ))?;
        self.carrier_bound_from_image(subject, image, unchanged, direction)
    }

    /// An offset with a checked sign orders a base and its translated endpoint.
    /// The kernel checks the sign and the translation on mathematical integers.
    pub(in crate::proofs::prove) fn mathematical_offset_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let mut pending = left.operands();
        pending.extend(right.operands());
        while let Some(offset) = pending.pop() {
            pending.extend(offset.operands());
            if offset == left || offset == right {
                continue;
            }
            for (base, sum, extend_right) in [(left, right, true), (right, left, false)] {
                let matches = if self.floor_only() {
                    matches!(
                        sum,
                        IntegerMathTerm::Add(first, second)
                            if (first.as_ref() == base && second.as_ref() == offset)
                                || (first.as_ref() == offset && second.as_ref() == base)
                    )
                } else {
                    let translated =
                        IntegerMathTerm::Add(Box::new(base.clone()), Box::new(offset.clone()));
                    compare_integer_math_terms(&translated, sum).ok().flatten()
                        == Some(Ordering::Equal)
                };
                if !matches {
                    continue;
                }
                let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
                let bound = if extend_right {
                    Proposition::IntegerMathLessOrEqual(zero, offset.clone())
                } else {
                    Proposition::IntegerMathLessOrEqual(offset.clone(), zero)
                };
                let Ok(proof) = self.prove_direct_subgoal(&bound) else {
                    continue;
                };
                if let Some(translated) = self.translate_mathematical_order(
                    proof,
                    base.clone(),
                    &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                ) {
                    return Some(translated);
                }
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn mathematical_sum_image(
        &mut self,
        first: &IntegerMathTerm,
        second: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let term = IntegerMathTerm::Add(Box::new(first.clone()), Box::new(second.clone()));
        let first = self.arithmetic_image(first, direction)?;
        let second = self.arithmetic_image(second, direction)?;
        let (Proposition::IntegerMathLessOrEqual(a, b), Proposition::IntegerMathLessOrEqual(c, d)) =
            (&first.conclusion, &second.conclusion)
        else {
            return Err("sum operand bounds are not mathematical orders");
        };
        let add = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            IntegerMathTerm::Add(Box::new(left.clone()), Box::new(right.clone()))
        };
        let left = add(a, c);
        let middle = add(b, c);
        let right = add(b, d);
        let first_goal = Proposition::IntegerMathLessOrEqual(left.clone(), middle.clone());
        let second_goal = Proposition::IntegerMathLessOrEqual(middle, right.clone());
        let (c, b) = (c.clone(), b.clone());
        let first = self
            .translate_mathematical_order(first, c, &first_goal)
            .ok_or("the kernel cannot translate the first sum bound")?;
        let second = self
            .translate_mathematical_order(second, b, &second_goal)
            .ok_or("the kernel cannot translate the second sum bound")?;
        let image = node(
            Proposition::IntegerMathLessOrEqual(left, right),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        );
        let image = self.normalize_image_endpoint(image, direction);
        if !image_makes_progress(&term, &image, direction) {
            return Err("sum bound image makes no progress");
        }
        Ok(image)
    }

    pub(in crate::proofs::prove) fn mathematical_difference_image(
        &mut self,
        first: &IntegerMathTerm,
        second: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let term = IntegerMathTerm::Subtract(Box::new(first.clone()), Box::new(second.clone()));
        let opposite = match direction {
            Direction::Upper => Direction::Lower,
            Direction::Lower => Direction::Upper,
        };
        let first = self.arithmetic_image(first, direction)?;
        let second = self.arithmetic_image(second, opposite)?;
        let (Proposition::IntegerMathLessOrEqual(a, b), Proposition::IntegerMathLessOrEqual(c, d)) =
            (&first.conclusion, &second.conclusion)
        else {
            return Err("difference operand bounds are not mathematical orders");
        };
        let sub = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            IntegerMathTerm::Subtract(Box::new(left.clone()), Box::new(right.clone()))
        };
        let left = sub(a, d);
        let middle = sub(b, d);
        let right = sub(b, c);
        let first_goal = Proposition::IntegerMathLessOrEqual(left.clone(), middle.clone());
        let second_goal = Proposition::IntegerMathLessOrEqual(middle, right.clone());
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let first_addend = sub(&zero, d);
        let second_addend = sub(&right, d);
        let first = self
            .translate_mathematical_order(first, first_addend, &first_goal)
            .ok_or("the kernel cannot translate the first difference bound")?;
        let second = self
            .translate_mathematical_order(second, second_addend, &second_goal)
            .ok_or("the kernel cannot translate the second difference bound")?;
        let image = node(
            Proposition::IntegerMathLessOrEqual(left, right),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        );
        let image = self.normalize_image_endpoint(image, direction);
        if !image_makes_progress(&term, &image, direction) {
            return Err("difference bound image makes no progress");
        }
        Ok(image)
    }

    /// Keep the exact authored mathematical relation. A strict upper bound
    /// supplies its predecessor; no fit premise is invented from the goal.
    pub(in crate::proofs::prove) fn mathematical_relation_image(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Option<ProofNode> {
        let mut fallback = None;
        for &index in self.facts_bounding(term, direction).iter() {
            let Some(candidate) = self.mathematical_fact_image(index, term, direction) else {
                continue;
            };
            if !image_makes_progress(term, &candidate, direction) {
                continue;
            }
            if preferred.is_some_and(|limit| image_satisfies(&candidate, limit, direction)) {
                return Some(candidate);
            }
            if direction.improves_image(&candidate, fallback.as_ref()) {
                fallback = Some(candidate);
            }
        }
        fallback
    }

    /// The facts that state a bound on `term` in `direction`, in fact order.
    /// The same terms are asked about under the same fixed facts many times,
    /// so the prover keeps each answer. It keeps no proof.
    fn facts_bounding(&mut self, term: &IntegerMathTerm, direction: Direction) -> Arc<[usize]> {
        if let Some(found) = self.facts_bounding[direction.index()].get(term) {
            return found.clone();
        }
        let form = proof_admission::integer_math_normal_form(term);
        let found: Arc<[usize]> = (0..self.facts.len())
            .filter(|&index| {
                self.fact_relation(index).is_some_and(|relation| {
                    relation.bounds_in(
                        self.facts[index].proposition(),
                        term,
                        form.as_ref(),
                        direction,
                    )
                })
            })
            .collect();
        self.facts_bounding[direction.index()].insert(term.clone(), found.clone());
        found
    }

    /// The fact as a mathematical relation, read once for this prover.
    fn fact_relation(&self, index: usize) -> Option<&FactRelation> {
        let relations = self.fact_relations.get_or_init(|| {
            (0..self.facts.len())
                .map(|_| std::cell::OnceCell::new())
                .collect()
        });
        relations[index]
            .get_or_init(|| {
                let lifted = match self.facts[index].proposition() {
                    scalar @ (Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)) => {
                        Some(proof_admission::lift_fixed_integer_relation(scalar)?)
                    }
                    _ => None,
                };
                let order = lifted.as_ref().unwrap_or(self.facts[index].proposition());
                let forms = ordering::premise_order::math_order(order).map(|(_, left, right)| {
                    [left, right].map(proof_admission::integer_math_normal_form)
                });
                Some(FactRelation { lifted, forms })
            })
            .as_ref()
    }

    fn mathematical_fact_image(
        &self,
        index: usize,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<ProofNode> {
        let fact = &self.facts[index];
        let relation = self.fact_relation(index)?;
        if !relation.bounds_in(fact.proposition(), term, None, direction) {
            return None;
        }
        let lifted = relation.lifted.is_some();
        let order = relation.lifted.as_ref().unwrap_or(fact.proposition());
        let proof = || {
            let original = fact.proof(&self.facts);
            if lifted {
                proof_admission::restate_integer_relation(
                    order.clone(),
                    original,
                    self.assumptions.len(),
                )
            } else {
                original
            }
        };
        // An equality supplies both bounds on an exact value. Its endpoint
        // retains the precision of the expression in the original proof.
        if let Proposition::IntegerMathEqual(left, right) = order {
            let bound = if left == term { right } else { left };
            ClosedIntegerEvaluator::default()
                .evaluate_closed(bound)
                .ok()??;
            let (from, to) = match direction {
                Direction::Upper => (term, bound),
                Direction::Lower => (bound, term),
            };
            return self.order_from_math_equality(proof(), from.clone(), to.clone());
        }
        self.mathematical_order_image(proof(), term, direction)
    }

    /// Express an order as an inclusive bound on the requested term. Strict
    /// integer orders tighten the bound by one in mathematical integers.
    pub(in crate::proofs::prove) fn mathematical_order_image(
        &self,
        mut relation: ProofNode,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<ProofNode> {
        let (strict, left, right) = ordering::premise_order::math_order(&relation.conclusion)?;
        if !strict
            && match direction {
                Direction::Upper => left == term,
                Direction::Lower => right == term,
            }
        {
            return Some(self.normalize_image_endpoint(relation, direction));
        }
        let (left, right) = (left.clone(), right.clone());
        let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
        if strict {
            relation = node(
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one.clone())),
                    right.clone(),
                ),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(relation),
                },
            );
        }
        let (addend, goal) = match (direction, strict) {
            (Direction::Upper, true) => (
                IntegerMathTerm::literal(IntegerValue::Signed(-1)),
                Proposition::IntegerMathLessOrEqual(
                    term.clone(),
                    IntegerMathTerm::Subtract(Box::new(right.clone()), Box::new(one)),
                ),
            ),
            (Direction::Lower, true) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one)),
                    term.clone(),
                ),
            ),
            (Direction::Upper, false) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(term.clone(), right.clone()),
            ),
            (Direction::Lower, false) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(left.clone(), term.clone()),
            ),
        };
        self.translate_mathematical_order(relation, addend, &goal)
            .map(|image| self.normalize_image_endpoint(image, direction))
    }

    /// A retained bound on base + capacity also bounds base + requested when
    /// the actual requested count is smaller. Every order and endpoint rewrite
    /// is ordinary checked evidence; the bound itself is never assumed.
    pub(in crate::proofs::prove) fn mathematical_composed_image(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Option<ProofNode> {
        let mut fallback = None;
        for index in 0..self.facts.len() {
            let actual = match (self.facts[index].proposition(), direction) {
                (
                    Proposition::IntegerMathLessOrEqual(left, _)
                    | Proposition::IntegerMathLessThan(left, _),
                    Direction::Upper,
                ) => left,
                (
                    Proposition::IntegerMathLessOrEqual(_, right)
                    | Proposition::IntegerMathLessThan(_, right),
                    Direction::Lower,
                ) => right,
                _ => continue,
            };
            if !matches!(actual, IntegerMathTerm::Add(..)) || actual == term {
                continue;
            }
            let actual = actual.clone();
            let Some(existing) = self.mathematical_fact_image(index, &actual, direction) else {
                continue;
            };
            let (left, right) = match direction {
                Direction::Upper => (term, &actual),
                Direction::Lower => (&actual, term),
            };
            let bridge = self
                .common_sum_order(left, right, direction == Direction::Upper)
                .or_else(|| {
                    if !preferred.is_some_and(|limit| image_satisfies(&existing, limit, direction))
                    {
                        return None;
                    }
                    self.translated_equality_order(left, right)
                        .map(|proof| (proof, false))
                });
            let Some((bridge, strict)) = bridge else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(first, middle) = &bridge.conclusion else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(bound_left, bound_right) = &existing.conclusion
            else {
                continue;
            };
            let (goal, first_proof, second_proof) = match direction {
                Direction::Upper if middle == bound_left => (
                    Proposition::IntegerMathLessOrEqual(first.clone(), bound_right.clone()),
                    bridge,
                    existing,
                ),
                Direction::Lower if bound_right == first => (
                    Proposition::IntegerMathLessOrEqual(bound_left.clone(), middle.clone()),
                    existing,
                    bridge,
                ),
                _ => continue,
            };
            let mut image = node(
                goal,
                ProofRule::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle: Arc::new(first_proof),
                    middle_less_or_equal_right: Arc::new(second_proof),
                },
            );
            if strict {
                let Proposition::IntegerMathLessOrEqual(_, bound) = &image.conclusion else {
                    continue;
                };
                let goal = Proposition::IntegerMathLessOrEqual(
                    term.clone(),
                    IntegerMathTerm::Subtract(
                        Box::new(bound.clone()),
                        Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                    ),
                );
                let Some(translated) = self.translate_mathematical_order(
                    image,
                    IntegerMathTerm::literal(IntegerValue::Signed(-1)),
                    &goal,
                ) else {
                    continue;
                };
                image = translated;
            }
            let image = self.normalize_image_endpoint(image, direction);
            if !image_makes_progress(term, &image, direction) {
                continue;
            }
            if preferred.is_some_and(|limit| image_satisfies(&image, limit, direction)) {
                return Some(image);
            }
            if direction.improves_image(&image, fallback.as_ref()) {
                fallback = Some(image);
            }
        }
        fallback
    }

    /// If the two endpoints differ by a retained equality, translating that
    /// equality by their common offset preserves the bound. For example,
    /// `a + x == b` lets a bound on `b + y` bound `a + (x + y)`.
    fn translated_equality_order(
        &self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let goal = Proposition::IntegerMathLessOrEqual(left.clone(), right.clone());
        for fact in &self.facts {
            let lifted;
            let (a, b) = match fact.proposition() {
                Proposition::IntegerMathEqual(a, b) => (a, b),
                scalar @ Proposition::Equal(..) => {
                    lifted = proof_admission::lift_fixed_integer_relation(scalar);
                    let Some(Proposition::IntegerMathEqual(a, b)) = &lifted else {
                        continue;
                    };
                    (a, b)
                }
                _ => continue,
            };
            for (start, end) in [(a, b), (b, a)] {
                let offset =
                    IntegerMathTerm::Subtract(Box::new(left.clone()), Box::new(start.clone()));
                let order = Proposition::IntegerMathLessOrEqual(start.clone(), end.clone());
                let Some(translation) =
                    self.prepare_mathematical_order_translation(&order, offset, &goal)
                else {
                    continue;
                };
                let equality = fact.proof(&self.facts);
                let relation = if let Proposition::Equal(a, _) = &equality.conclusion {
                    let equality = if IntegerMathTerm::embed(a.clone()).as_ref() == Some(start) {
                        equality
                    } else {
                        flip(equality).ok()?
                    };
                    super::ranges::lift_endpoint_order(weaken(equality).ok()?)?
                } else {
                    let reflexive = self.closed(Proposition::IntegerMathLessOrEqual(
                        start.clone(),
                        start.clone(),
                    ))?;
                    node(
                        order,
                        ProofRule::IntegerOrderSubstitution {
                            relation: Arc::new(reflexive),
                            equality: Arc::new(equality),
                            endpoint: 1,
                        },
                    )
                };
                return Some(translation.apply(relation));
            }
        }
        None
    }

    fn common_sum_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
        prefer_strict: bool,
    ) -> Option<(ProofNode, bool)> {
        let (IntegerMathTerm::Add(a, b), IntegerMathTerm::Add(c, d)) = (left, right) else {
            return None;
        };
        for (common, smaller) in [(a, b), (b, a)] {
            for (other_common, larger) in [(c, d), (d, c)] {
                if compare_integer_math_terms(common, other_common)
                    .ok()
                    .flatten()
                    != Some(Ordering::Equal)
                {
                    continue;
                }
                if prefer_strict {
                    let strict =
                        Proposition::IntegerMathLessThan((**smaller).clone(), (**larger).clone());
                    if let Some(scalar) = lower_integer_math_relation(&strict)
                        && let Ok(proof) = self.prove_direct_subgoal(&scalar)
                    {
                        let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
                        let relation = node(
                            Proposition::IntegerMathLessOrEqual(
                                IntegerMathTerm::Add(smaller.clone(), Box::new(one.clone())),
                                (**larger).clone(),
                            ),
                            ProofRule::IntegerOrderDiscreteness {
                                relation: Arc::new(proof),
                            },
                        );
                        let goal = Proposition::IntegerMathLessOrEqual(
                            IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one)),
                            right.clone(),
                        );
                        if let Some(proof) =
                            self.translate_mathematical_order(relation, (**common).clone(), &goal)
                        {
                            return Some((proof, true));
                        }
                    }
                }
                if let Ok(proof) = self.prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                    (**smaller).clone(),
                    (**larger).clone(),
                )) && let Some(proof) = self.translate_mathematical_order(
                    proof,
                    (**common).clone(),
                    &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                ) {
                    return Some((proof, false));
                }
            }
        }
        None
    }

    pub(super) fn normalize_image_endpoint(
        &self,
        image: ProofNode,
        direction: Direction,
    ) -> ProofNode {
        let (left, right, endpoint) = match (&image.conclusion, direction) {
            (Proposition::IntegerMathLessOrEqual(left, right), Direction::Upper) => {
                (left, right, 1)
            }
            (Proposition::IntegerMathLessOrEqual(left, right), Direction::Lower) => {
                (left, right, 0)
            }
            _ => return image,
        };
        let actual = if endpoint == 0 { left } else { right };
        let Some(value) = ClosedIntegerEvaluator::default()
            .evaluate_closed(actual)
            .ok()
            .flatten()
        else {
            return image;
        };
        let Some(magnitude) = value.abs().to_u128() else {
            return image;
        };
        let Ok(literal) = IntegerMathLiteral::new(value.is_negative(), magnitude) else {
            return image;
        };
        let literal = IntegerMathTerm::IntegerLiteral(literal);
        if &literal == actual {
            return image;
        }
        let Some(equality) = self.closed(sorted_math_equal(actual.clone(), literal.clone())) else {
            return image;
        };
        let goal = if endpoint == 0 {
            Proposition::IntegerMathLessOrEqual(literal, right.clone())
        } else {
            Proposition::IntegerMathLessOrEqual(left.clone(), literal)
        };
        node(
            goal,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(image),
                equality: Arc::new(equality),
                endpoint,
            },
        )
    }
}

impl Direction {
    fn image_endpoint(self, proof: &ProofNode) -> Option<&IntegerMathTerm> {
        let (left, right) = ends(proof)?;
        Some(match self {
            Direction::Upper => right,
            Direction::Lower => left,
        })
    }

    pub(super) fn improves_image(self, candidate: &ProofNode, current: Option<&ProofNode>) -> bool {
        let Some(current) = current.and_then(|proof| self.image_endpoint(proof)) else {
            return true;
        };
        self.image_endpoint(candidate).is_some_and(|next| {
            self.prefers(compare_integer_math_terms(next, current).ok().flatten())
        })
    }
}

pub(in crate::proofs::prove) fn image_satisfies(
    image: &ProofNode,
    limit: &IntegerMathTerm,
    direction: Direction,
) -> bool {
    let Some(bound) = direction.image_endpoint(image) else {
        return false;
    };
    compare_integer_math_terms(bound, limit)
        .ok()
        .flatten()
        .is_some_and(|ordering| match direction {
            Direction::Upper => ordering.is_le(),
            Direction::Lower => ordering.is_ge(),
        })
}

/// An open bound endpoint that is already equivalent to or strictly weaker
/// than `term` itself (for example `E <= Embed(E) + 16`) adds no upper/lower
/// information and can loop through `land` and `by_transport`.
pub(super) fn image_makes_progress(
    term: &IntegerMathTerm,
    image: &ProofNode,
    direction: Direction,
) -> bool {
    let Some(endpoint) = direction.image_endpoint(image) else {
        return false;
    };
    if matches!(endpoint, IntegerMathTerm::IntegerLiteral(_))
        || ClosedIntegerEvaluator::default()
            .evaluate_closed(endpoint)
            .ok()
            .flatten()
            .is_some()
    {
        return true;
    }
    match compare_integer_math_terms(endpoint, term).ok().flatten() {
        Some(ordering) => match direction {
            Direction::Upper => ordering == Ordering::Less,
            Direction::Lower => ordering == Ordering::Greater,
        },
        None => true,
    }
}

/// One fact as `mathematical_relation_image` reads it.
pub(in crate::proofs::prove) struct FactRelation {
    /// The mathematical relation a scalar comparison lifts to.
    lifted: Option<Proposition>,
    /// The normal forms of an order's lesser and greater side.
    forms: Option<[Option<proof_admission::IntegerMathNormalForm>; 2]>,
}

impl FactRelation {
    /// Whether the fact has `term` at the endpoint that bounds it in
    /// `direction`: either side of an equality, the lesser side for an upper
    /// bound and the greater side for a lower bound. `original` is the fact's
    /// own proposition. Sides whose normal forms differ are not equal, so
    /// only the others reach the kernel's comparison.
    fn bounds_in(
        &self,
        original: &Proposition,
        term: &IntegerMathTerm,
        form: Option<&proof_admission::IntegerMathNormalForm>,
        direction: Direction,
    ) -> bool {
        let order = self.lifted.as_ref().unwrap_or(original);
        if let Proposition::IntegerMathEqual(left, right) = order {
            return left == term || right == term;
        }
        let Some((_, left, right)) = ordering::premise_order::math_order(order) else {
            return false;
        };
        let (actual, side) = match direction {
            Direction::Upper => (left, 0),
            Direction::Lower => (right, 1),
        };
        if actual == term {
            return true;
        }
        if let (Some(form), Some(Some(actual))) =
            (form, self.forms.as_ref().map(|forms| forms[side].as_ref()))
            && form != actual
        {
            return false;
        }
        compare_integer_math_terms(actual, term).ok().flatten() == Some(Ordering::Equal)
    }
}
