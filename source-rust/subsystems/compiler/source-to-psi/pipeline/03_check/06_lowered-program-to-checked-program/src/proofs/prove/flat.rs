//! The working rows store premise ordinals and compact endpoints. One pass
//! over the selected cone builds the index. A leaf then reads at most two
//! rows. Only a successful comparison materializes its kernel evidence.
use super::*;
use semantic_vocabulary::{PlaceId, StructuralCaseId};

#[derive(Clone, Copy)]
struct Endpoint {
    literal: IntegerValue,
    source: Option<usize>,
}

#[derive(Default)]
struct Row {
    offset: usize,
    bounds: [Option<Endpoint>; 2],
    equality: Option<usize>,
}

#[derive(Default)]
pub(crate) struct FlatFacts {
    base: u64,
    offsets: Vec<u32>,
    rows: Vec<Row>,
    cases: CandidateMap<(PlaceId, StructuralCaseId), usize>,
}

#[derive(Clone, Copy)]
struct Inputs<'a> {
    context: &'a PropositionContext,
    values: ProofValues<'a>,
    assumptions: PropositionSlice<'a>,
    axioms: &'a [Proposition],
}

impl<'a> Inputs<'a> {
    fn premise(self, ordinal: usize) -> Option<&'a Proposition> {
        if ordinal < self.assumptions.len() {
            self.assumptions.get(ordinal)
        } else {
            self.axioms.get(ordinal - self.assumptions.len())
        }
    }

    fn evidence(self, ordinal: usize) -> Option<ProofNode> {
        let rule = if ordinal < self.assumptions.len() {
            ProofRule::Assumption { index: ordinal }
        } else {
            ProofRule::SemanticAxiom {
                index: ordinal - self.assumptions.len(),
            }
        };
        Some(node(self.premise(ordinal)?.clone(), rule))
    }

    fn checked(self, goal: Proposition, judgment: PrimitiveJudgment) -> Option<ProofNode> {
        decide_primitive(self.context, &goal, judgment).ok()?;
        Some(primitive(goal, judgment))
    }
}

impl FlatFacts {
    fn reset(&mut self, values: ProofValues<'_>) {
        for row in self.rows.drain(..) {
            self.offsets[row.offset] = u32::MAX;
        }
        self.cases.clear();
        self.base = values.identity(0).map_or(0, |id| id.get());
        if self.offsets.len() < values.count() {
            self.offsets.resize(values.count(), u32::MAX);
        }
    }

    fn row(&self, id: ValueId) -> Option<&Row> {
        let offset = usize::try_from(id.get().checked_sub(self.base)?).ok()?;
        self.rows.get(*self.offsets.get(offset)? as usize)
    }

    fn record(
        &mut self,
        inputs: Inputs<'_>,
        ordinal: usize,
        subject: &ScalarTerm,
        other: &ScalarTerm,
        direction: Direction,
        equality: bool,
        strict: bool,
    ) {
        let ScalarTerm::Value { id, scalar_type } = *subject else {
            return;
        };
        if inputs.values.scalar_type(id) != Some(scalar_type) || other.scalar_type() != scalar_type
        {
            return;
        }
        let Some(offset) = id
            .get()
            .checked_sub(self.base)
            .and_then(|offset| usize::try_from(offset).ok())
        else {
            return;
        };
        let Some(slot) = self.offsets.get_mut(offset) else {
            return;
        };
        if *slot == u32::MAX {
            *slot = u32::try_from(self.rows.len()).expect("dense value index");
            self.rows.push(Row {
                offset,
                ..Row::default()
            });
        }
        let row = &mut self.rows[*slot as usize];
        if equality
            && matches!(
                other,
                ScalarTerm::Value { .. } | ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. }
            )
        {
            row.equality.get_or_insert(ordinal);
        }
        let ScalarTerm::Integer {
            scalar_type: integer,
            value,
        } = *other
        else {
            return;
        };
        if integer.is_address() || !integer.admits(value) {
            return;
        }
        let literal = if strict {
            let Some(adjacent) =
                step(value, direction == Direction::Lower).filter(|&next| integer.admits(next))
            else {
                return;
            };
            adjacent
        } else {
            value
        };
        for side in [Direction::Upper, Direction::Lower] {
            if !equality && direction != side {
                continue;
            }
            let bound = &mut row.bounds[side.index()];
            if let Some(old) = *bound
                && !side.prefers(integer.compare(literal, old.literal))
            {
                continue;
            }
            *bound = Some(Endpoint {
                literal,
                source: Some(ordinal),
            });
        }
    }

    fn index(&mut self, inputs: Inputs<'_>) {
        self.reset(inputs.values);
        for (ordinal, fact) in inputs.assumptions.iter().chain(inputs.axioms).enumerate() {
            if let Proposition::StructuralCaseMembership { subject, case } = fact {
                self.cases.insert((subject.root(), *case), ordinal);
            } else if let Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right) = fact
            {
                let equality = matches!(fact, Proposition::Equal(..));
                let strict = matches!(fact, Proposition::LessThan(..));
                self.record(
                    inputs,
                    ordinal,
                    left,
                    right,
                    Direction::Upper,
                    equality,
                    strict,
                );
                self.record(
                    inputs,
                    ordinal,
                    right,
                    left,
                    Direction::Lower,
                    equality,
                    strict,
                );
            }
        }
    }

    fn endpoint(
        &self,
        inputs: Inputs<'_>,
        subject: &ScalarTerm,
        direction: Direction,
    ) -> Option<Endpoint> {
        if let ScalarTerm::Integer { scalar_type, value } = *subject {
            return scalar_type.admits(value).then_some(Endpoint {
                literal: value,
                source: None,
            });
        }
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(integer),
        } = *subject
        else {
            return None;
        };
        if integer.is_address()
            || inputs.values.scalar_type(id) != Some(ScalarType::Integer(integer))
        {
            return None;
        }
        if let Some(bound) = self.row(id).and_then(|row| row.bounds[direction.index()]) {
            return Some(bound);
        }
        let literal = match direction {
            Direction::Upper => integer.maximum_value()?,
            Direction::Lower => integer.minimum_value()?,
        };
        Some(Endpoint {
            literal,
            source: None,
        })
    }

    fn bound(
        inputs: Inputs<'_>,
        subject: &ScalarTerm,
        direction: Direction,
        endpoint: Endpoint,
    ) -> Option<ProofNode> {
        let literal =
            ScalarTerm::integer(subject.scalar_type().as_integer()?, endpoint.literal).ok()?;
        let conclusion = Prover::oriented(subject, literal, direction);
        let Some(ordinal) = endpoint.source else {
            let judgment = if matches!(subject, ScalarTerm::Value { .. }) {
                PrimitiveJudgment::IntegerCarrierBound
            } else {
                PrimitiveJudgment::ClosedIntegerRelation
            };
            return inputs.checked(conclusion, judgment);
        };
        let mut proof = inputs.evidence(ordinal)?;
        if let Proposition::Equal(left, _) = &proof.conclusion {
            if (left == subject) != (direction == Direction::Upper) {
                proof = flip(proof).ok()?;
            }
            proof = weaken(proof).ok()?;
        } else if matches!(proof.conclusion, Proposition::LessThan(..)) {
            proof = node(
                conclusion.clone(),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(proof),
                },
            );
        }
        (proof.conclusion == conclusion).then_some(proof)
    }

    fn order(
        &self,
        inputs: Inputs<'_>,
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        let integer = left.scalar_type().as_integer()?;
        if integer.is_address() || right.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        let high = self.endpoint(inputs, left, Direction::Upper)?;
        let low = self.endpoint(inputs, right, Direction::Lower)?;
        let strict = matches!(goal, Proposition::LessThan(..));
        let comparison = integer.compare(high.literal, low.literal)?;
        if comparison.is_gt() || (strict && comparison.is_eq()) {
            return None;
        }
        let high_term = ScalarTerm::integer(integer, high.literal).ok()?;
        let low_term = ScalarTerm::integer(integer, low.literal).ok()?;
        let mut proof = if left == &high_term {
            None
        } else {
            Some(Self::bound(inputs, left, Direction::Upper, high)?)
        };
        if comparison.is_lt() {
            let gap = if strict {
                Proposition::LessThan(high_term, low_term.clone())
            } else {
                Proposition::LessOrEqual(high_term, low_term.clone())
            };
            let bridge = inputs.checked(gap, PrimitiveJudgment::ClosedIntegerRelation)?;
            proof = Some(if let Some(first) = proof {
                chain(first, bridge).ok()?
            } else {
                bridge
            });
        }
        if right != &low_term {
            let last = Self::bound(inputs, right, Direction::Lower, low)?;
            proof = Some(if let Some(first) = proof {
                chain(first, last).ok()?
            } else {
                last
            });
        }
        proof.filter(|proof| proof.conclusion == *goal)
    }

    fn equality(
        &self,
        inputs: Inputs<'_>,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        let via = |subject: &ScalarTerm| {
            let ScalarTerm::Value { id, .. } = subject else {
                return None;
            };
            self.row(*id)?.equality
        };
        let first = via(left)?;
        let Proposition::Equal(first_left, first_right) = inputs.premise(first)? else {
            return None;
        };
        let middle = if first_left == left {
            first_right
        } else {
            first_left
        };
        if middle == right {
            let proof = inputs.evidence(first)?;
            return if first_left == left {
                Some(proof)
            } else {
                flip(proof).ok()
            };
        }
        let last = via(right)?;
        let Proposition::Equal(last_left, last_right) = inputs.premise(last)? else {
            return None;
        };
        if (if last_left == right {
            last_right
        } else {
            last_left
        }) != middle
        {
            return None;
        }
        let mut forward = inputs.evidence(first)?;
        let mut backward = inputs.evidence(last)?;
        if first_left != left {
            forward = flip(forward).ok()?;
        }
        if last_right != right {
            backward = flip(backward).ok()?;
        }
        Some(node(
            Proposition::Equal(left.clone(), right.clone()),
            ProofRule::EqualityTransitivity {
                left_equals_middle: Arc::new(forward),
                middle_equals_right: Arc::new(backward),
            },
        ))
    }

    pub(crate) fn prove(
        &mut self,
        context: &PropositionContext,
        values: ProofValues<'_>,
        goal: &Proposition,
        assumptions: PropositionSlice<'_>,
        axioms: &[Proposition],
    ) -> Option<ProofNode> {
        let inputs = Inputs {
            context,
            values,
            assumptions,
            axioms,
        };
        // Index only the selected hypotheses, never facts from sibling
        // edges. A compound safety check pays this cost once for all leaves.
        let supported = |part: &Proposition| {
            matches!(
                part,
                Proposition::Equal(
                    ScalarTerm::Value { .. },
                    ScalarTerm::Value { .. } | ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. }
                ) | Proposition::LessThan(
                    ScalarTerm::Integer { .. } | ScalarTerm::Value { .. },
                    ScalarTerm::Integer { .. } | ScalarTerm::Value { .. }
                ) | Proposition::LessOrEqual(
                    ScalarTerm::Integer { .. } | ScalarTerm::Value { .. },
                    ScalarTerm::Integer { .. } | ScalarTerm::Value { .. }
                ) | Proposition::StructuralCaseMembership { .. }
                    | Proposition::IntegerMathLessOrEqual(..)
            )
        };
        if let Proposition::Conjunction(parts) = goal {
            if parts.is_empty() || !parts.iter().all(supported) {
                return None;
            }
            self.index(inputs);
            let proofs = parts
                .iter()
                .map(|part| self.leaf(inputs, part).map(Arc::new))
                .collect::<Option<Vec<_>>>()?;
            return Some(node(
                goal.clone(),
                ProofRule::ConjunctionIntroduction(proofs),
            ));
        }
        if !supported(goal) {
            return None;
        }
        self.index(inputs);
        self.leaf(inputs, goal)
    }

    fn leaf(&self, inputs: Inputs<'_>, goal: &Proposition) -> Option<ProofNode> {
        if let Proposition::Equal(left, right) = goal {
            return self.equality(inputs, left, right);
        }
        if let Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) = goal {
            return self.order(inputs, goal, left, right);
        }
        if let Proposition::StructuralCaseMembership { subject, case } = goal {
            let ordinal = *self.cases.get(&(subject.root(), *case))?;
            if inputs.premise(ordinal)? == goal {
                return inputs.evidence(ordinal);
            }
        }
        if let Proposition::IntegerMathLessOrEqual(left, right) = goal {
            return self.arithmetic(inputs, left, right);
        }
        None
    }
}

impl FlatFacts {
    /// Match one lowered mathematical operation. Wider or nested expressions
    /// still need general arithmetic search. Establish a numeric bound before
    /// building the affine witness, then use the kernel's actual image.
    fn arithmetic(
        &self,
        inputs: Inputs<'_>,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        use IntegerMathTerm as Math;
        let (term, limit, direction) = match (left, right) {
            (term, Math::IntegerLiteral(limit)) => (term, limit, Direction::Upper),
            (Math::IntegerLiteral(limit), term) => (term, limit, Direction::Lower),
            _ => return None,
        };
        let (first, second) = match term {
            Math::Add(first, second)
            | Math::Subtract(first, second)
            | Math::Multiply(first, second)
            | Math::ShiftLeft {
                value: first,
                count: second,
            } => (first, second),
            Math::Embed(_)
            | Math::IntegerLiteral(_)
            | Math::MathValue { .. }
            | Math::Quotient(..)
            | Math::Remainder(..) => return None,
        };
        let Math::MathValue {
            source_type: integer,
            value,
        } = **first
        else {
            return None;
        };
        if integer.is_address() {
            return None;
        }
        let first_term = ScalarTerm::value(value, ScalarType::Integer(integer));
        let second_term = if let Math::MathValue { source_type, value } = **second {
            ScalarTerm::value(value, ScalarType::Integer(source_type))
        } else if let Math::IntegerLiteral(literal) = **second {
            ScalarTerm::integer(integer, literal.as_integer_value(integer)?).ok()?
        } else {
            return None;
        };
        let second_type = second_term.scalar_type().as_integer()?;
        let second_direction = if matches!(term, Math::Subtract(..)) {
            direction.opposite()
        } else if matches!(term, Math::ShiftLeft { .. }) {
            Direction::Upper
        } else {
            direction
        };
        let first_bound = self.endpoint(inputs, &first_term, direction)?;
        let second_bound = self.endpoint(inputs, &second_term, second_direction)?;
        let limit_value = limit.as_integer_value(integer)?;
        let first_value = first_bound.literal;
        let second_value = second_bound.literal;
        let fits = |value| {
            integer
                .compare(value, limit_value)
                .is_some_and(|order| match direction {
                    Direction::Upper => !order.is_gt(),
                    Direction::Lower => !order.is_lt(),
                })
        };
        let mut corners = None;
        let target = match term {
            Math::Add(..)
                if fits(integer.exact_add_values(
                    integer,
                    first_value,
                    second_type,
                    second_value,
                )?) =>
            {
                ScalarTerm::exact_integer_add(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::Subtract(..)
                if fits(integer.exact_subtract_values(
                    integer,
                    first_value,
                    second_type,
                    second_value,
                )?) =>
            {
                ScalarTerm::exact_integer_subtract(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::Multiply(..) if integer == second_type => {
                let opposite_first = self.endpoint(inputs, &first_term, direction.opposite())?;
                let opposite_second = self.endpoint(inputs, &second_term, direction.opposite())?;
                for factor in [first_value, opposite_first.literal] {
                    for other in [second_value, opposite_second.literal] {
                        let product = match (factor, other) {
                            (IntegerValue::Unsigned(first), IntegerValue::Unsigned(second)) => {
                                IntegerValue::Unsigned(first.checked_mul(second)?)
                            }
                            (IntegerValue::Signed(first), IntegerValue::Signed(second)) => {
                                IntegerValue::Signed(first.checked_mul(second)?)
                            }
                            _ => return None,
                        };
                        if !fits(product) {
                            return None;
                        }
                    }
                }
                corners = Some((opposite_first, opposite_second));
                ScalarTerm::exact_integer_multiply(integer, first_term.clone(), second_term.clone())
                    .ok()?
            }
            Math::ShiftLeft { .. }
                if matches!(second_value, IntegerValue::Unsigned(_))
                    && matches!(first_value, IntegerValue::Unsigned(_))
                    && direction == Direction::Upper
                    && fits(integer.exact_shift_left(
                        first_value,
                        second_type,
                        second_value,
                    )?) =>
            {
                ScalarTerm::exact_integer_shift_left(
                    integer,
                    second_type,
                    first_term.clone(),
                    second_term.clone(),
                )
                .ok()?
            }
            Math::IntegerLiteral(_)
            | Math::MathValue { .. }
            | Math::Embed(_)
            | Math::Add(..)
            | Math::Subtract(..)
            | Math::Multiply(..)
            | Math::ShiftLeft { .. }
            | Math::Quotient(..)
            | Math::Remainder(..) => return None,
        };
        let mut parts = Vec::with_capacity(if corners.is_some() { 4 } else { 2 });
        parts.push(Self::bound(inputs, &first_term, direction, first_bound)?);
        if let Some((opposite_first, _)) = corners {
            parts.push(Self::bound(
                inputs,
                &first_term,
                direction.opposite(),
                opposite_first,
            )?);
        }
        parts.push(Self::bound(
            inputs,
            &second_term,
            second_direction,
            second_bound,
        )?);
        if let Some((_, opposite_second)) = corners {
            parts.push(Self::bound(
                inputs,
                &second_term,
                direction.opposite(),
                opposite_second,
            )?);
        }
        let image = affine_image(inputs.context, inputs.axioms, first_term, target, parts).ok()?;
        let Proposition::IntegerMathLessOrEqual(image_left, image_right) = &image.conclusion else {
            return None;
        };
        if image_left == left && image_right == right {
            return Some(image);
        }
        let gap = match direction {
            Direction::Upper if image_left == term => {
                Proposition::IntegerMathLessOrEqual(image_right.clone(), right.clone())
            }
            Direction::Lower if image_right == term => {
                Proposition::IntegerMathLessOrEqual(left.clone(), image_left.clone())
            }
            Direction::Upper | Direction::Lower => return None,
        };
        let closed = inputs.checked(gap, PrimitiveJudgment::ClosedIntegerRelation)?;
        match direction {
            Direction::Upper => chain_math(image, closed),
            Direction::Lower => chain_math(closed, image),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;

    #[test]
    fn flat_bounds_use_only_current_typed_premises() {
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Signed(value)).unwrap();
        let assumptions = [Proposition::LessThan(left.clone(), literal(4))];
        let axioms = [Proposition::Equal(literal(4), right.clone())];
        let mut flat = FlatFacts::default();
        let goal = Proposition::LessThan(left.clone(), right.clone());
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                &axioms,
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
        let base = flat.rows.as_ptr();
        let weaker = [Proposition::LessOrEqual(left.clone(), literal(4))];
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&weaker),
                &axioms
            )
            .is_none()
        );
        assert_eq!(flat.rows.as_ptr(), base);
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&[]),
                &[]
            )
            .is_none()
        );
        let fixed = [Proposition::Equal(left.clone(), literal(4))];
        let equal = Proposition::Equal(left, right);
        let proof = flat
            .prove(
                &context,
                values,
                &equal,
                PropositionSlice::Borrowed(&[&fixed[0]]),
                &axioms,
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &equal, &fixed, &axioms, &proof).unwrap();
        assert!(
            flat.prove(
                &context,
                values,
                &equal,
                PropositionSlice::Contiguous(&weaker),
                &axioms
            )
            .is_none()
        );
    }

    #[test]
    fn flat_membership_requires_the_same_projection_and_current_premise() {
        use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralCaseSubject};

        let context = PropositionContext::default();
        let values = ProofValues::ScalarTypes(&[]);
        let membership = |index| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(
                PlaceId::new(1).unwrap(),
                vec![CanonicalStructuralPathSegment::FixedIndex(index)],
            ),
            case: StructuralCaseId::new(2).unwrap(),
        };
        let goal = membership(0);
        let other = membership(1);
        let mut flat = FlatFacts::default();
        let present = [&goal];
        let premises = PropositionSlice::Borrowed(&present);
        let proof = flat.prove(&context, values, &goal, premises, &[]).unwrap();
        assert_eq!(proof.conclusion, goal);
        assert!(matches!(proof.rule, ProofRule::Assumption { index: 0 }));
        assert!(
            flat.prove(&context, values, &other, premises, &[])
                .is_none()
        );
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Borrowed(&[]),
                &[]
            )
            .is_none()
        );
    }

    #[test]
    fn flat_arithmetic_produces_checked_images_and_refuses_overflow() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let at_most = |id, value| {
            Proposition::LessOrEqual(
                ScalarTerm::value(id, kind),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap(),
            )
        };
        let known = [at_most(first, 10), at_most(second, 2)];
        let leaf = |value| {
            Box::new(Math::MathValue {
                source_type: integer,
                value,
            })
        };
        let mut flat = FlatFacts::default();
        for (term, maximum) in [
            (Math::Add(leaf(first), leaf(second)), 12),
            (Math::Multiply(leaf(first), leaf(second)), 20),
            (
                Math::ShiftLeft {
                    value: leaf(first),
                    count: leaf(second),
                },
                40,
            ),
        ] {
            let goal = Proposition::IntegerMathLessOrEqual(
                term.clone(),
                Math::literal(IntegerValue::Unsigned(maximum)),
            );
            let proof = flat
                .prove(
                    &context,
                    values,
                    &goal,
                    PropositionSlice::Contiguous(&known),
                    &[],
                )
                .expect("flat image");
            proof_admission::accept_proof_evidence(&context, &goal, &known, &[], &proof).unwrap();
            let too_small = Proposition::IntegerMathLessOrEqual(
                term,
                Math::literal(IntegerValue::Unsigned(maximum - 1)),
            );
            assert!(
                flat.prove(
                    &context,
                    values,
                    &too_small,
                    PropositionSlice::Contiguous(&known),
                    &[]
                )
                .is_none()
            );
            assert!(
                flat.prove(
                    &context,
                    values,
                    &goal,
                    PropositionSlice::Contiguous(&[at_most(first, 255), at_most(second, 2)]),
                    &[]
                )
                .is_none()
            );
        }
    }
}
