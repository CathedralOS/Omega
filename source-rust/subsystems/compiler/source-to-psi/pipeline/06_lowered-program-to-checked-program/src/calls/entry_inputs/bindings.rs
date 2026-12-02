//! Translate caller facts and derived integer intervals into callee input
//! bindings.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, PlaceId, Proposition, PropositionContext,
    ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::{Checked, MachineTables, ProgramPoint};
use terminal_psi::TerminalMachine;
use terminal_semantics::substitution::clauses::substitute_clause_with_computation_names;

use crate::{Bindings, Unbound, graph::Graph, joins};

/// What `derived` finds for the actuals of one arrival.
pub(super) struct Derived {
    /// The literal bounds the prover derives for each integer actual, stated
    /// of its formal.
    pub(super) bounds: Vec<Proposition>,
    /// The formals whose actual the integer rules do not reach.
    pub(super) unreached: Vec<ValueId>,
}

/// The interval machine `id` derives at `point` for each value that crosses
/// to a callee's formal, and which of those values the integer rules do not
/// reach (`prove::reach`).
#[allow(clippy::too_many_arguments)]
pub(super) fn derived(
    tables: &MachineTables,
    graph: &Graph,
    knowledge: &mut crate::KnowledgeIndex<'_>,
    context: &semantic_vocabulary::PropositionContext,
    id: MachineId,
    point: ProgramPoint,
    crossing: &[(ScalarTerm, ValueId)],
    beyond: &[ValueId],
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Derived> {
    let mut found = Derived {
        bounds: Vec::new(),
        unreached: Vec::new(),
    };
    // Structural actuals already contributed their field observations to the
    // caller's description. Only scalar actuals can contribute bounds here.
    if crossing.is_empty() {
        return Ok(found);
    }
    let crossing_values: Vec<ValueId> = crossing.iter().map(|(_, here)| *here).collect();
    let (assumptions, axioms) =
        knowledge.narrowed_raw_for_values(graph, tables, id, point, &crossing_values)?;
    let mut prover =
        crate::prove::Prover::new(context, &assumptions, &axioms, &tables.values, activity);
    for (name, here) in crossing {
        if let ScalarTerm::Value { id: formal, .. } = name
            && prover.crossing_beyond_rules(*here, &crossing_values, beyond)
        {
            found.unreached.push(*formal);
        }
        let ScalarType::Integer(integer) = name.scalar_type() else {
            continue;
        };
        if tables.values.get(*here).map(|row| row.scalar_type) != Some(name.scalar_type()) {
            continue;
        }
        let (lower, upper) = prover.literal_bounds(*here);
        if let Some(literal) = lower.and_then(|lower| ScalarTerm::integer(integer, lower).ok()) {
            found
                .bounds
                .push(Proposition::LessOrEqual(literal, name.clone()));
        }
        if let Some(literal) = upper.and_then(|upper| ScalarTerm::integer(integer, upper).ok()) {
            found
                .bounds
                .push(Proposition::LessOrEqual(name.clone(), literal));
        }
    }
    Ok(found)
}

/// The premises connected to `seed_values` available before projecting a
/// contract description.
pub(crate) fn known_at_indexed<'tables>(
    tables: &'tables MachineTables,
    graph: &Graph,
    knowledge: &mut crate::KnowledgeIndex<'_>,
    context: &semantic_vocabulary::PropositionContext,
    id: MachineId,
    point: ProgramPoint,
    seed_values: &[ValueId],
) -> Checked<crate::known::Known<'tables>> {
    let (assumptions, axioms) =
        knowledge.narrowed_leaves_for_values(graph, tables, id, point, seed_values)?;
    // Use the same equality transport as proof search. In particular, a taken
    // result such as `(condition == true) == true` establishes `condition`'s
    // literal value before caller-only Boolean identities are projected away.
    Ok(crate::known::Known::from_leaves(
        context,
        assumptions,
        axioms,
        &tables.values,
    ))
}

/// State the available facts using the names on the other side of a contract
/// boundary. A fact over a value without a name there can only be forgotten.
pub(crate) fn describe(
    known: &crate::known::Known,
    context: &PropositionContext,
    crossing: &[(ScalarTerm, ScalarTerm)],
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Proposition {
    let mut parts = Vec::new();
    let mut computation_names = Vec::new();
    let mut aliases = Vec::new();
    let mut transport = crate::known::TransportInputs::new(known.equations.len());
    for (name, here) in crossing {
        // Callable identity and selection have no mathematical equality.
        // Its declared type crosses independently of inferred predicates.
        if matches!(name.scalar_type(), ScalarType::Callable(_)) {
            continue;
        }
        let definition = match here {
            ScalarTerm::Value { id, scalar_type } => {
                known.expand_value(context, *id, *scalar_type, &mut transport)
            }
            term => term.clone(),
        };
        if let Ok(term) = crate::bound(&definition, &mut *bindings)
            && *name != term
        {
            // The receiving name holds a value the description names
            // elsewhere, for example a field the caller overwrote with
            // another field's value. Facts are restated under it below.
            if matches!(
                term,
                ScalarTerm::Value { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::BooleanField { .. }
            ) {
                aliases.push((term.clone(), name.clone()));
            }
            if let Some(math_eq) = lift_layout_arithmetic_equality(name, &term) {
                parts.push(math_eq);
            } else {
                parts.push(Proposition::Equal(name.clone(), term));
            }
        }
        if definition.scalar_type() == name.scalar_type() && !definition.operands().is_empty() {
            computation_names.push((definition, name.clone()));
        }
    }
    computation_names.sort_unstable();
    computation_names.dedup_by(|right, left| right.0 == left.0);
    for fact in known.facts.iter().filter(|fact| fact.axiom.is_none()) {
        // A normalized fact may already name the exact computation passed
        // across the boundary. Give that computation its receiving name
        // before resolving operands the receiver cannot see.
        parts.push(joins::project(fact.proposition(), &mut |atom| {
            substitute_clause_with_computation_names(atom, &mut *bindings, &computation_names).ok()
        }));
    }
    // The receiver checks against these facts directly; it does not search
    // through the equality above. State each fact again with the other name
    // in place of the one the description chose.
    for (from, to) in &aliases {
        let mut renamed = RenamedTerm {
            from,
            to,
            inner: &mut *bindings,
        };
        for fact in known.facts.iter().filter(|fact| fact.axiom.is_none()) {
            parts.push(joins::project(fact.proposition(), &mut |atom| {
                substitute_clause_with_computation_names(atom, &mut renamed, &computation_names)
                    .ok()
            }));
        }
    }
    // A restated fact can itself be a conjunction. Terminal's canonical
    // encoding refuses one nested in another, so join its operands here.
    let mut flat = Vec::with_capacity(parts.len());
    while let Some(mut part) = parts.pop() {
        match &mut part {
            Proposition::Conjunction(nested) => parts.extend(std::mem::take(nested)),
            // Restating a fact under the other name of the same value can
            // produce `x == x`; it says nothing.
            Proposition::Equal(left, right) if left == right => {}
            Proposition::IntegerMathEqual(left, right) if left == right => {}
            _ => flat.push(part),
        }
    }
    joins::connective(flat, true)
}

/// Bindings that resolve like `inner`, except that the one term `from` reads
/// as `to`. Both name the same value at the arrival being described.
struct RenamedTerm<'s> {
    from: &'s ScalarTerm,
    to: &'s ScalarTerm,
    inner: &'s mut dyn Bindings<Error = Unbound>,
}

impl RenamedTerm<'_> {
    fn rename(&self, term: ScalarTerm) -> ScalarTerm {
        if term == *self.from {
            self.to.clone()
        } else {
            term
        }
    }
}

impl Bindings for RenamedTerm<'_> {
    type Error = Unbound;
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.inner.validate_float_meaning_source(source)
    }
    fn value(&mut self, value: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        let term = self.inner.value(value, scalar_type)?;
        Ok(self.rename(term))
    }
    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        let term = self.inner.field(version, root, path, scalar_type)?;
        Ok(self.rename(term))
    }
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        let term = self.inner.structural_read(root, path, ty)?;
        Ok(self.rename(term))
    }
    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        self.inner.extent(root, path, scalar_type)
    }
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Unbound> {
        self.inner.byte_predicate(predicate, root, path)
    }
    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        self.inner.case(root, path, case)
    }
}

pub(super) struct InputBindings<'s, 'a> {
    pub(super) actuals: &'s [ValueId],
    pub(super) target: &'s TerminalMachine,
    pub(super) denotation: crate::known::TransportInputs,
    pub(super) known: &'s crate::known::Known<'s>,
    pub(super) context: &'s semantic_vocabulary::PropositionContext,
    pub(super) fields: crate::places::CallObservations<'s, 'a>,
    /// The caller's value equalities, gathered on the first value that does
    /// not bind directly.
    pub(super) equal: Option<Vec<(ValueId, ValueId)>>,
}

impl InputBindings<'_, '_> {
    /// `value` as a callee formal or as the field of a structural input it
    /// was read from.
    fn direct(&mut self, value: ValueId, scalar_type: ScalarType) -> Option<ScalarTerm> {
        self.actuals
            .iter()
            .position(|actual| *actual == value)
            .and_then(|position| self.target.parameters.get(position))
            .filter(|formal| formal.scalar_type == scalar_type)
            .map(|formal| ScalarTerm::value(formal.id, scalar_type))
            .or_else(|| {
                self.fields
                    .formal_observation(value, scalar_type, |held, snapshot| {
                        self.known.same_denotation(
                            self.context,
                            held,
                            snapshot,
                            &mut self.denotation,
                        )
                    })
            })
    }
}

impl Bindings for InputBindings<'_, '_> {
    type Error = Unbound;
    fn value(&mut self, value: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        if let Some(term) = self.direct(value, scalar_type) {
            return Ok(term);
        }
        // A fact may name a value the arrival cannot see while an equal one
        // is read from what it passes on. In a call cycle the head of
        // `render_loop` reads `main.i` from its own block formal, and the
        // guard in `mark` reads the same unchanged field from `mark`'s: the
        // guard's bound is stated over the first read and only the second
        // is an input of the edge to `render_bump`. Follow the caller's own
        // value equalities to a value the edge does pass. Describing an
        // arrival is inference: every arrival still proves the result.
        // Both directions of each equality, sorted, so a value's equals are
        // one contiguous run.
        let equal = self.equal.get_or_insert_with(|| {
            let mut pairs = Vec::new();
            for &index in &self.known.equations {
                if let Some(Proposition::Equal(
                    ScalarTerm::Value { id: left, .. },
                    ScalarTerm::Value { id: right, .. },
                )) = self.known.facts.get(index).map(|fact| fact.proposition())
                    && left != right
                {
                    pairs.push((*left, *right));
                    pairs.push((*right, *left));
                }
            }
            pairs.sort_unstable();
            pairs.dedup();
            pairs
        });
        let mut seen = vec![value];
        let mut next = 0;
        while let Some(&here) = seen.get(next) {
            next += 1;
            let first = equal.partition_point(|(from, _)| *from < here);
            for &(from, other) in &equal[first..] {
                if from != here {
                    break;
                }
                if !seen.contains(&other) {
                    seen.push(other);
                }
            }
        }
        for other in seen.into_iter().skip(1) {
            if let Some(term) = self.direct(other, scalar_type) {
                return Ok(term);
            }
        }
        Err(Unbound::Unproved(
            "a caller value is not read from an actual input",
        ))
    }
    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        Err(Unbound::Unproved(
            "a caller storage path is not a callee input value",
        ))
    }
    fn case(
        &mut self,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        Err(Unbound::Unproved(
            "a caller storage case is not a callee input value",
        ))
    }
}

/// Exact arithmetic over target layout applications (`size_of::<T>() + align_of::<T>()`)
/// cannot form target-neutrally as `ScalarTerm::ExactIntegerAdd` inside a contract
/// clause, because its carrier-range obligation is target-dependent. Lifting the
/// equality into total mathematical integer arithmetic preserves the exact relation
/// across private call and state boundaries without introducing an unprovable
/// target-neutral formation obligation.
fn lift_layout_arithmetic_equality(name: &ScalarTerm, term: &ScalarTerm) -> Option<Proposition> {
    let mut has_application = false;
    let mut has_exact_arithmetic = false;
    term.visit_terms(|sub| {
        if matches!(sub, ScalarTerm::Application { .. }) {
            has_application = true;
        }
        if matches!(
            sub,
            ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::IntegerExactCast { .. }
        ) {
            has_exact_arithmetic = true;
        }
    });
    if !has_application || !has_exact_arithmetic {
        return None;
    }
    let lhs = semantic_vocabulary::IntegerMathTerm::embed(name.clone())?;
    let rhs = lift_exact_arithmetic_to_math(term)?;
    Some(Proposition::IntegerMathEqual(lhs, rhs))
}

fn lift_exact_arithmetic_to_math(
    term: &ScalarTerm,
) -> Option<semantic_vocabulary::IntegerMathTerm> {
    use semantic_vocabulary::IntegerMathTerm;
    match term {
        ScalarTerm::ExactIntegerAdd { left, right, .. } => Some(IntegerMathTerm::Add(
            Box::new(lift_exact_arithmetic_to_math(left)?),
            Box::new(lift_exact_arithmetic_to_math(right)?),
        )),
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => Some(IntegerMathTerm::Subtract(
            Box::new(lift_exact_arithmetic_to_math(left)?),
            Box::new(lift_exact_arithmetic_to_math(right)?),
        )),
        ScalarTerm::ExactIntegerMultiply { left, right, .. } => Some(IntegerMathTerm::Multiply(
            Box::new(lift_exact_arithmetic_to_math(left)?),
            Box::new(lift_exact_arithmetic_to_math(right)?),
        )),
        ScalarTerm::IntegerWiden { operand, .. } | ScalarTerm::IntegerExactCast { operand, .. } => {
            lift_exact_arithmetic_to_math(operand)
        }
        other => {
            let mut has_partial = false;
            other.visit_terms(|sub| {
                if !matches!(
                    terminal_semantics::CanonicalScalarGoal::for_term(sub),
                    Ok(None)
                ) {
                    has_partial = true;
                }
            });
            if has_partial {
                return None;
            }
            IntegerMathTerm::embed(other.clone())
        }
    }
}
