// Support module for `clauses`: conservative sufficient-goal substitution when
// a single uncertain storage observation has multiple reaching alternatives.

use super::*;

/// State a sufficient condition for a goal when one observation has several
/// possible reaching values. Every alternative must satisfy the whole atom.
/// Conjunctions split independently. A disjunction first keeps any whole-goal
/// substitution, then may require one branch for every alternative. An atom
/// with two uncertain observations still refuses instead of enumerating a
/// product. Implication weakens its premise and strengthens its conclusion.
/// This is never an assumption or an equality with the current cell.
pub fn substitute_sufficient_clause<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
) -> Result<Proposition, Error> {
    if let Proposition::Conjunction(parts) = proposition {
        let mut goals = Vec::with_capacity(parts.len());
        for part in parts {
            let mut goal = substitute_sufficient_clause(part, bindings)?;
            match &mut goal {
                Proposition::Truth => {}
                Proposition::Falsehood => return Ok(Proposition::Falsehood),
                Proposition::Conjunction(parts) => goals.extend(std::mem::take(parts)),
                _ => goals.push(goal),
            }
        }
        if goals.len() > 1 {
            goals.sort();
            goals.dedup();
        }
        return Ok(match goals.len() {
            0 => Proposition::Truth,
            1 => goals.pop().expect("one goal"),
            _ => Proposition::Conjunction(goals),
        });
    }
    match substitute_observed_goal(proposition, bindings, GoalApproximation::Sufficient) {
        Ok(goal) => Ok(goal),
        Err(_error)
            if matches!(
                proposition,
                Proposition::Disjunction(_) | Proposition::Implication { .. }
            ) =>
        {
            // Uniform branches can prove a disjunction. Implication instead
            // weakens its premise and strengthens its conclusion. Keep the
            // whole-goal attempt first so one observation retains correlation.
            substitute_goal_parts(proposition, bindings, GoalApproximation::Sufficient)
        }
        Err(error) => Err(error),
    }
}

/// Only a sufficient condition is returned as a goal. A necessary condition
/// stays inside an implication's premise: whenever the original premise holds,
/// this weaker premise holds too. It is never published as known truth.
#[derive(Clone, Copy)]
enum GoalApproximation {
    Sufficient,
    Necessary,
}

impl GoalApproximation {
    fn opposite(self) -> Self {
        match self {
            Self::Sufficient => Self::Necessary,
            Self::Necessary => Self::Sufficient,
        }
    }
}

/// After a whole compound fails, visit its Boolean structure once. Retrying
/// each nested disjunction whole would repeatedly traverse the same subtree.
fn substitute_goal_parts<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
    approximation: GoalApproximation,
) -> Result<Proposition, Error> {
    match proposition {
        Proposition::Conjunction(parts) => parts
            .iter()
            .map(|part| substitute_goal_parts(part, bindings, approximation))
            .collect::<Result<Vec<_>, _>>()
            .map(Proposition::Conjunction),
        Proposition::Disjunction(parts) => parts
            .iter()
            .map(|part| substitute_goal_parts(part, bindings, approximation))
            .collect::<Result<Vec<_>, _>>()
            .map(Proposition::Disjunction),
        Proposition::Implication {
            premise,
            conclusion,
        } => Ok(Proposition::Implication {
            premise: Box::new(substitute_goal_parts(
                premise,
                bindings,
                approximation.opposite(),
            )?),
            conclusion: Box::new(substitute_goal_parts(conclusion, bindings, approximation)?),
        }),
        _ => substitute_observed_goal(proposition, bindings, approximation),
    }
}

fn substitute_observed_goal<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
    approximation: GoalApproximation,
) -> Result<Proposition, Error> {
    if let Ok(exact) = substitute_clause(proposition, bindings) {
        return Ok(exact);
    }
    let mut alternatives = GoalAlternatives {
        bindings,
        observation: None,
        selectors: None,
        selected: 0,
    };
    let first = substitute_clause(proposition, &mut alternatives)?;
    let count = alternatives
        .observation
        .as_ref()
        .map_or(1, |(_, values)| values.len());
    if count <= 1 {
        return Ok(first);
    }
    let mut goals = Vec::with_capacity(count);
    goals.push(first);
    for selected in 1..count {
        alternatives.selected = selected;
        goals.push(substitute_clause(proposition, &mut alternatives)?);
    }
    if let Some(pair) = alternatives.selectors {
        // Integer trichotomy is exact in either polarity. Keep the two
        // orders separate so prefix bounds need no disequality inference.
        // Each comparison scopes only its goal and never enters knowledge.
        let (written, selected) = *pair;
        let [stored, previous]: [Proposition; 2] = goals
            .try_into()
            .map_err(|_| Error::from("an indexed store needs exactly two observations"))?;
        let when = |premise, conclusion| Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        };
        return Ok(Proposition::Conjunction(vec![
            when(
                Proposition::Equal(written.clone(), selected.clone()),
                stored,
            ),
            when(
                Proposition::LessThan(written.clone(), selected.clone()),
                previous.clone(),
            ),
            when(Proposition::LessThan(selected, written), previous),
        ]));
    }
    goals.sort();
    goals.dedup();
    Ok(match goals.len() {
        1 => goals.pop().expect("one alternative"),
        _ => match approximation {
            GoalApproximation::Sufficient => Proposition::Conjunction(goals),
            GoalApproximation::Necessary => Proposition::Disjunction(goals),
        },
    })
}

#[derive(PartialEq, Eq)]
enum GoalObservation {
    Value(ValueId, ScalarType),
    Field(
        ContentPlaceVersion,
        PlaceId,
        Vec<CanonicalStructuralPathSegment>,
        ScalarType,
    ),
    StructuralRead(
        ContentPlaceVersion,
        PlaceId,
        Vec<ScalarReadProjection>,
        ScalarType,
    ),
}

struct GoalAlternatives<'a, B: ?Sized> {
    bindings: &'a mut B,
    // At most one uncertain observation per atom so we never form a Cartesian product across two.
    observation: Option<(GoalObservation, Vec<ScalarTerm>)>,
    selectors: Option<Box<(ScalarTerm, ScalarTerm)>>,
    selected: usize,
}

impl<B: ClauseBindings + ?Sized> GoalAlternatives<'_, B> {
    fn select(
        &mut self,
        make_key: impl FnOnce() -> GoalObservation,
        scalar_type: ScalarType,
        alternatives: GoalValues,
    ) -> Result<ScalarTerm, B::Error> {
        let GoalValues {
            mut values,
            selectors,
        } = alternatives;
        if values.is_empty()
            || values
                .iter()
                .any(|value| value.scalar_type() != scalar_type)
        {
            return Err(B::Error::from(
                "a scalar observation has no typed reaching alternatives",
            ));
        }
        if values.len() > 1 && selectors.is_none() {
            values.sort();
            values.dedup();
        }
        if values.len() == 1 {
            return Ok(values.pop().expect("one value"));
        }
        if self.observation.is_some() {
            return Err(B::Error::from(
                "a goal relates multiple uncertain storage observations",
            ));
        }
        if let Some(pair) = selectors {
            let (written, selected) = pair.as_ref();
            if written.scalar_type() != selected.scalar_type()
                || !matches!(written.scalar_type(), ScalarType::Integer(_))
            {
                return Err(B::Error::from(
                    "indexed alternatives need matching integer selectors",
                ));
            }
            self.selectors = Some(pair);
        }
        let result = values[self.selected].clone();
        self.observation = Some((make_key(), values));
        Ok(result)
    }
}

impl<B: ClauseBindings + ?Sized> ClauseBindings for GoalAlternatives<'_, B> {
    type Error = B::Error;

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, B::Error> {
        if let Some((GoalObservation::Value(saved_id, saved_type), values)) = &self.observation
            && *saved_id == id
            && *saved_type == scalar_type
        {
            return Ok(values[self.selected].clone());
        }
        let values = self.bindings.value_alternatives(id, scalar_type)?;
        self.select(
            || GoalObservation::Value(id, scalar_type),
            scalar_type,
            values,
        )
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, B::Error> {
        if let Some((GoalObservation::Field(sv, sr, sp, st), values)) = &self.observation
            && *sv == version
            && *sr == root
            && *st == scalar_type
            && sp.as_slice() == path
        {
            return Ok(values[self.selected].clone());
        }
        let values = self
            .bindings
            .field_alternatives(version, root, path, scalar_type)?;
        self.select(
            || GoalObservation::Field(version, root, path.to_vec(), scalar_type),
            scalar_type,
            values,
        )
    }

    fn structural_read(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, B::Error> {
        if let Some((GoalObservation::StructuralRead(sv, sr, sp, st), values)) = &self.observation
            && *sv == version
            && *sr == root
            && *st == value_type
            && sp.as_slice() == path
        {
            return Ok(values[self.selected].clone());
        }
        let values = self
            .bindings
            .structural_read_alternatives(version, root, path, value_type)?;
        self.select(
            || GoalObservation::StructuralRead(version, root, path.to_vec(), value_type),
            value_type,
            values,
        )
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, B::Error> {
        self.bindings.extent(root, path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, B::Error> {
        self.bindings.byte_predicate(predicate, root, path)
    }

    fn byte_contents(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, B::Error> {
        self.bindings.byte_contents(version, root, path)
    }

    fn case(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<CaseAnswer, B::Error> {
        self.bindings.case(version, root, path, case)
    }

    fn case_predicate(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, B::Error> {
        self.bindings.case_predicate(version, root, path, case)
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), B::Error> {
        self.bindings.validate_float_meaning_source(source)
    }

    fn requires_complete_terms(&self) -> bool {
        self.bindings.requires_complete_terms()
    }

    fn computed(&mut self, term: ScalarTerm) -> Result<ScalarTerm, B::Error> {
        self.bindings.computed(term)
    }

    fn computed_integer_math(
        &mut self,
        term: IntegerMathTerm,
    ) -> Result<IntegerMathTerm, B::Error> {
        self.bindings.computed_integer_math(term)
    }

    fn push_implication_premise(&mut self, premise: &Proposition) -> usize {
        self.bindings.push_implication_premise(premise)
    }

    fn pop_implication_premise(&mut self, count: usize) {
        self.bindings.pop_implication_premise(count)
    }

    fn connective_supplies_premises(&self) -> bool {
        self.bindings.connective_supplies_premises()
    }
}
