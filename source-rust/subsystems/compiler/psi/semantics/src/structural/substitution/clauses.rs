//! Checked clause substitution shared by elaboration and proof checking.
//!
//! Bindings resolve names at the consumer's exact program point. Missing names
//! and unsupported observations return errors rather than retaining callee IDs.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerMathTerm, PlaceId, Proposition,
    ScalarReadProjection, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};

/// What a case test says where a clause is used.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaseAnswer {
    /// Structure decides it: what was stored, a dispatch edge or a stated
    /// case.
    Holds(bool),
    /// Structure does not decide it, but the sum still holds what it held at
    /// a storage boundary, where this Boolean logical name is true exactly
    /// when the sum holds the case. The test is then a proposition over that
    /// name, which knowledge at the boundary can decide.
    Named(ValueId),
}

impl CaseAnswer {
    /// The test as a proposition over the consumer's names.
    pub fn proposition(self) -> Proposition {
        match self {
            Self::Holds(true) => Proposition::Truth,
            Self::Holds(false) => Proposition::Falsehood,
            Self::Named(id) => Proposition::Equal(
                ScalarTerm::value(id, ScalarType::Boolean),
                ScalarTerm::Boolean(true),
            ),
        }
    }
}

impl From<bool> for CaseAnswer {
    fn from(holds: bool) -> Self {
        Self::Holds(holds)
    }
}

/// Resolve a structural read through an ordinary field binding when every
/// selector has a concrete position in the receiving scope.
pub fn bind_fixed_read<B: ClauseBindings + ?Sized>(
    bindings: &mut B,
    root: PlaceId,
    path: &[ScalarReadProjection],
    ty: ScalarType,
) -> Result<ScalarTerm, B::Error> {
    let fixed = path
        .iter()
        .map(|step| match step {
            ScalarReadProjection::Referent => Some(CanonicalStructuralPathSegment::Referent),
            ScalarReadProjection::Static(step) => Some(*step),
            ScalarReadProjection::Index(index) => {
                let (_, literal) = index.integer_value()?;
                let index = match literal {
                    semantic_vocabulary::IntegerValue::Unsigned(value) => {
                        u64::try_from(value).ok()?
                    }
                    semantic_vocabulary::IntegerValue::Signed(value) => {
                        u64::try_from(value).ok()?
                    }
                };
                Some(CanonicalStructuralPathSegment::FixedIndex(index))
            }
            ScalarReadProjection::Extent | ScalarReadProjection::Alignment => None,
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| {
            B::Error::from("indexed clause needs a current observation of its selected storage")
        })?;
    bindings.field(ContentPlaceVersion::Current, root, &fixed, ty)
}

/// What each name of a clause stands for where the clause is used. A clause
/// is written over its owner's names: a callee's formals, or the fields of
/// the value a data type's `requires` is about.
pub trait ClauseBindings {
    type Error: From<&'static str>;
    /// The immutable input that supplied this whole value at the call.
    fn whole_input(&mut self, _root: PlaceId) -> Result<PlaceId, Self::Error> {
        Err(Self::Error::from("no whole-value input correspondence"))
    }
    /// The caller's input and exact field path that supplied an identity operand.
    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        Ok(semantic_vocabulary::StructuralCaseSubject::new(
            self.whole_input(subject.root())?,
            subject.path().to_vec(),
        ))
    }
    /// The term a value of the clause's owner stands for.
    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error>;
    /// Goal-only alternatives for an owner-local logical name. A join may
    /// bind a saved storage observation to the incoming actual's contents.
    fn value_alternatives(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Self::Error> {
        self.value(id, scalar_type).map(|value| vec![value])
    }

    /// The value the scalar field at `path` beneath `root` holds. Entry
    /// observations keep the invocation input; current observations follow
    /// the consumer's cut and the formal's owned or borrowed meaning.
    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error>;
    /// The selectors already name values in the receiving scope. When every
    /// selector is concrete, the ordinary field observation owns the read.
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        bind_fixed_read(self, root, path, ty)
    }

    /// A conservative set of values this same scalar cell may hold. Goal
    /// substitution can require its predicate for every alternative; ordinary
    /// substitution and knowledge publication never use this approximation.
    fn field_alternatives(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Self::Error> {
        self.field(version, root, path, scalar_type)
            .map(|value| vec![value])
    }

    /// A conservative set of values a projected scalar read (such as a dynamic
    /// index into a fixed-size array) may observe. Used only by goal
    /// substitution, never for ordinary substitution or knowledge publication.
    fn structural_read_alternatives(
        &mut self,
        root: PlaceId,
        path: &[ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Self::Error> {
        self.structural_read(root, path, ty)
            .map(|value| vec![value])
    }

    /// The current extent of this exact descriptor at the consumer's point.
    /// Consumers without its version-bound observation must refuse it.
    fn extent(
        &mut self,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        Err(Self::Error::from(
            "clause extent has no descriptor observation",
        ))
    }
    /// Whether `predicate` holds of the bytes the view at `path` beneath
    /// `root` shows, at the consumer's point. A view's bytes are decided by
    /// where they come from (byte_views.md: "Checking rejoins the source's
    /// declared predicates or literal contents"), so a consumer that cannot
    /// trace them to a source must refuse.
    fn byte_predicate(
        &mut self,
        _predicate: semantic_vocabulary::ByteSequencePredicate,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        Err(Self::Error::from(
            "clause byte predicate has no byte source observation",
        ))
    }
    /// Whether the sum at `path` beneath `root` is `case` where the clause is
    /// used: decided by structure, or named by the Boolean the consumer
    /// gives that sum's case at a storage boundary.
    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<CaseAnswer, Self::Error>;

    /// Resolve a case predicate, or retain its exact subject when only scalar
    /// names are being changed within the same machine.
    fn case_predicate(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        self.case(root, path, case).map(CaseAnswer::proposition)
    }

    /// Actual call imports must rejoin a projection to the current owner's
    /// real scalar producer. Declaration-template bindings may explicitly keep
    /// symbolic sources; an unspecified consumer cannot invent correspondence.
    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        Err(Self::Error::from(
            "float meaning projection has no actual owner correspondence",
        ))
    }

    /// Declaration formation cannot skip a partial term because another
    /// branch already decides its enclosing condition. Ordinary substitution
    /// keeps its existing case-directed projection behavior.
    fn requires_complete_terms(&self) -> bool {
        false
    }

    /// Resolve one computation after its operands have been resolved. Ordinary
    /// call substitution retains the selected computation. Declaration
    /// formation can instead register it as a pending logical computation.
    fn computed(&mut self, term: ScalarTerm) -> Result<ScalarTerm, Self::Error> {
        Ok(term)
    }
}

/// Substitute actual scalar and structural subjects from a callback result
/// relation application `F::ensures(a1, ..., an, r)` into the selected
/// callback's published `ensures` propositions.
pub fn substitute_callback_ensures(
    clauses: &[Proposition],
    scalars: &[ScalarTerm],
    places: &[semantic_vocabulary::StructuralCaseSubject],
) -> Result<Vec<Proposition>, &'static str> {
    struct CallbackRelationBindings<'a> {
        scalars: &'a [ScalarTerm],
        places: &'a [semantic_vocabulary::StructuralCaseSubject],
    }
    impl ClauseBindings for CallbackRelationBindings<'_> {
        type Error = &'static str;
        fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
            let subject = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            if !subject.path().is_empty() {
                return Err("callback result relation nested structural subject");
            }
            Ok(subject.root())
        }
        fn identity_input(
            &mut self,
            subject: &semantic_vocabulary::StructuralCaseSubject,
        ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
            let actual = self
                .places
                .get(subject.root().get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            let mut path = actual.path().to_vec();
            path.extend_from_slice(subject.path());
            Ok(semantic_vocabulary::StructuralCaseSubject::new(
                actual.root(),
                path,
            ))
        }
        fn value(
            &mut self,
            value: ValueId,
            scalar_type: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let term = self
                .scalars
                .get(value.get().saturating_sub(1) as usize)
                .ok_or("callback result relation scalar subject out of range")?;
            if term.scalar_type() != scalar_type {
                return Err("callback result relation scalar type mismatch");
            }
            Ok(term.clone())
        }
        fn field(
            &mut self,
            _version: ContentPlaceVersion,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            scalar_type: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let actual = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            let mut steps: Vec<ScalarReadProjection> = actual
                .path()
                .iter()
                .copied()
                .map(ScalarReadProjection::Static)
                .collect();
            steps.extend(path.iter().copied().map(ScalarReadProjection::Static));
            Ok(ScalarTerm::StructuralRead {
                root: actual.root(),
                path: steps,
                scalar_type,
            })
        }
        fn case(
            &mut self,
            _root: PlaceId,
            _path: &[CanonicalStructuralPathSegment],
            _case: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("callback result relation sum case projection is not supported yet")
        }
    }
    let mut bindings = CallbackRelationBindings { scalars, places };
    let mut substituted = Vec::with_capacity(clauses.len());
    for clause in clauses {
        substituted.push(substitute_clause(clause, &mut bindings)?);
    }
    Ok(substituted)
}

/// State a sufficient condition for a goal when one observation has several
/// possible reaching values. Every alternative must satisfy the whole atom.
/// Conjunctions split independently. A disjunction first keeps any whole-goal
/// substitution, then may require one branch for every alternative. An atom
/// with two uncertain observations still refuses instead of enumerating a
/// product. Implication weakens its premise and strengthens its conclusion.
/// This is never an assumption or an equality with the current cell.
pub fn substitute_sufficient_clause<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut dyn ClauseBindings<Error = Error>,
) -> Result<Proposition, Error> {
    if let Proposition::Conjunction(parts) = proposition {
        let mut goals = Vec::with_capacity(parts.len());
        for part in parts {
            match substitute_sufficient_clause(part, bindings)? {
                Proposition::Truth => {}
                Proposition::Falsehood => return Ok(Proposition::Falsehood),
                Proposition::Conjunction(parts) => goals.extend(parts),
                goal => goals.push(goal),
            }
        }
        goals.sort();
        goals.dedup();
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
    bindings: &mut dyn ClauseBindings<Error = Error>,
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
    bindings: &mut dyn ClauseBindings<Error = Error>,
    approximation: GoalApproximation,
) -> Result<Proposition, Error> {
    if let Ok(exact) = substitute_clause(proposition, bindings) {
        return Ok(exact);
    }
    let mut alternatives = GoalAlternatives {
        bindings,
        observation: None,
        selected: 0,
    };
    let first = substitute_clause(proposition, &mut alternatives)?;
    let count = alternatives
        .observation
        .as_ref()
        .map_or(1, |(_, values)| values.len());
    let mut goals = vec![first];
    for selected in 1..count {
        alternatives.selected = selected;
        goals.push(substitute_clause(proposition, &mut alternatives)?);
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
    StructuralRead(PlaceId, Vec<ScalarReadProjection>, ScalarType),
}

struct GoalAlternatives<'a, Error> {
    bindings: &'a mut dyn ClauseBindings<Error = Error>,
    observation: Option<(GoalObservation, Vec<ScalarTerm>)>,
    selected: usize,
}

impl<Error: From<&'static str>> GoalAlternatives<'_, Error> {
    fn select(
        &mut self,
        key: GoalObservation,
        scalar_type: ScalarType,
        mut values: Vec<ScalarTerm>,
    ) -> Result<ScalarTerm, Error> {
        if values.is_empty()
            || values
                .iter()
                .any(|value| value.scalar_type() != scalar_type)
        {
            return Err(Error::from(
                "a scalar observation has no typed reaching alternatives",
            ));
        }
        values.sort();
        values.dedup();
        if values.len() == 1 {
            return Ok(values.pop().expect("one value"));
        }
        if self.observation.is_some() {
            return Err(Error::from(
                "a goal relates multiple uncertain storage observations",
            ));
        }
        let result = values[self.selected].clone();
        self.observation = Some((key, values));
        Ok(result)
    }
}

impl<Error: From<&'static str>> ClauseBindings for GoalAlternatives<'_, Error> {
    type Error = Error;

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Error> {
        let key = GoalObservation::Value(id, scalar_type);
        if let Some((saved, values)) = &self.observation
            && saved == &key
        {
            return Ok(values[self.selected].clone());
        }
        let values = self.bindings.value_alternatives(id, scalar_type)?;
        self.select(key, scalar_type, values)
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Error> {
        let key = GoalObservation::Field(version, root, path.to_vec(), scalar_type);
        if let Some((saved, values)) = &self.observation
            && saved == &key
        {
            return Ok(values[self.selected].clone());
        }
        let values = self
            .bindings
            .field_alternatives(version, root, path, scalar_type)?;
        self.select(key, scalar_type, values)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Error> {
        let key = GoalObservation::StructuralRead(root, path.to_vec(), ty);
        if let Some((saved, values)) = &self.observation
            && saved == &key
        {
            return Ok(values[self.selected].clone());
        }
        let values = self.bindings.structural_read_alternatives(root, path, ty)?;
        self.select(key, ty, values)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Error> {
        self.bindings.extent(root, path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Error> {
        self.bindings.byte_predicate(predicate, root, path)
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<CaseAnswer, Error> {
        self.bindings.case(root, path, case)
    }

    fn case_predicate(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Error> {
        self.bindings.case_predicate(root, path, case)
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Error> {
        self.bindings.validate_float_meaning_source(source)
    }

    fn requires_complete_terms(&self) -> bool {
        self.bindings.requires_complete_terms()
    }

    fn computed(&mut self, term: ScalarTerm) -> Result<ScalarTerm, Error> {
        self.bindings.computed(term)
    }
}

/// States a clause over the consumer's values by
/// replacing each of its names with what `bindings` says it stands for. The
/// consumer owns the resolution of storage observations and value identities.
///
/// A case test becomes `Truth` or `Falsehood` where structure decides it,
/// and the connective around it is simplified. A conjunction with a false
/// conjunct is false and a disjunction with a true disjunct is true whatever
/// their other parts are, which is what lets a clause project a payload
/// under the test of its case (data_and_literals.md: "inactive payloads
/// cannot be projected"): the projection is only resolved when the test did
/// not already decide its connective. Where structure does not decide it,
/// the bindings may name the case the sum held at a storage boundary
/// (`CaseAnswer::Named`), and the test is a Boolean equality over that name.
///
/// Any other form is refused: substituting under a construct this function
/// does not know would be a silent change of meaning.
pub fn substitute_clause<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut dyn ClauseBindings<Error = Error>,
) -> Result<Proposition, Error> {
    substitute_clause_with_computation_names(proposition, bindings, &[])
}

/// Substitute a clause after giving exact source computations names at the
/// destination. The caller establishes the correspondence and sorts the pairs
/// by source term. A whole computation can cross even when its operands cannot.
pub fn substitute_clause_with_computation_names<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut dyn ClauseBindings<Error = Error>,
    computation_names: &[(ScalarTerm, ScalarTerm)],
) -> Result<Proposition, Error> {
    Ok(match proposition {
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            let mapped = clause
                .map_float_sources(|source| bound_term(source, bindings, computation_names))?;
            for source in mapped.float_projection_sources() {
                bindings.validate_float_meaning_source(source)?;
            }
            Proposition::DeclarationIdentity(mapped)
        }
        Proposition::DeclarationIdentity(clause) => {
            let mut mapped = clause.clone();
            for value in &mut mapped.values {
                match &mut value.operand {
                    // The input that supplied the whole value supplied each
                    // of its fields, at the same path.
                    semantic_vocabulary::ClauseOperand::Input(subject) => {
                        *subject = bindings.identity_input(subject)?;
                    }
                    semantic_vocabulary::ClauseOperand::Scalar(term) => {
                        *term = bound_term(term, bindings, computation_names)?
                    }
                    semantic_vocabulary::ClauseOperand::Formal(_) => {
                        return Err(Error::from("a schema formal has no applied value"));
                    }
                    semantic_vocabulary::ClauseOperand::Application { .. }
                    | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. } => {}
                    semantic_vocabulary::ClauseOperand::FloatMeaning(_) => {
                        return Err(Error::from(
                            "a float meaning outside a FloatMeaning Identity",
                        ));
                    }
                }
            }
            Proposition::DeclarationIdentity(mapped)
        }
        Proposition::IsMere(inner) => Proposition::IsMere(Box::new(
            substitute_clause_with_computation_names(inner, bindings, computation_names)?,
        )),
        Proposition::Boxed(inner) => Proposition::Boxed(Box::new(
            substitute_clause_with_computation_names(inner, bindings, computation_names)?,
        )),
        Proposition::Squash(inner) => Proposition::Squash(Box::new(
            substitute_clause_with_computation_names(inner, bindings, computation_names)?,
        )),
        Proposition::Universal {
            carrier,
            binder,
            body,
        } => Proposition::Universal {
            carrier: *carrier,
            binder: *binder,
            body: Box::new(substitute_clause_with_computation_names(
                body,
                bindings,
                computation_names,
            )?),
        },
        Proposition::PortWritten { port, byte } => Proposition::PortWritten {
            port: bound_term(port, bindings, computation_names)?,
            byte: bound_term(byte, bindings, computation_names)?,
        },
        Proposition::ModelSpecificWritten { index, value } => Proposition::ModelSpecificWritten {
            index: bound_term(index, bindings, computation_names)?,
            value: bound_term(value, bindings, computation_names)?,
        },
        Proposition::FloatIntegerConversion(clause) => {
            clause
                .validate()
                .map_err(|error| Error::from(error.description()))?;
            let mut mapped = clause.clone();
            mapped.source = bound_term(&clause.source, bindings, computation_names)?;
            mapped.result = bound_term(&clause.result, bindings, computation_names)?;
            mapped
                .validate()
                .map_err(|error| Error::from(error.description()))?;
            bindings.validate_float_meaning_source(&mapped.source)?;
            Proposition::FloatIntegerConversion(mapped)
        }
        Proposition::IeeeFloatIntegerExact { source, target } => {
            let mapped = bound_term(source, bindings, computation_names)?;
            if mapped.scalar_type() != source.scalar_type() {
                return Err(Error::from(
                    "exact float integer cast substitution changes its source format",
                ));
            }
            bindings.validate_float_meaning_source(&mapped)?;
            Proposition::IeeeFloatIntegerExact {
                source: mapped,
                target: *target,
            }
        }
        Proposition::IntegerIeeeFloatExact { source, target } => {
            let mapped = bound_term(source, bindings, computation_names)?;
            if mapped.scalar_type() != source.scalar_type() {
                return Err(Error::from(
                    "exact float integer cast substitution changes its source carrier",
                ));
            }
            Proposition::IntegerIeeeFloatExact {
                source: mapped,
                target: *target,
            }
        }
        Proposition::Truth => Proposition::Truth,
        Proposition::Falsehood => Proposition::Falsehood,
        // An opaque proposition has no bindable scalar or storage name.
        // Its enclosing proposition scope owns its complete meaning; this
        // preserves that identity and introduces no premise or proof.
        Proposition::Atom(atom) => Proposition::Atom(*atom),
        // Two Boolean literals compare by value: a byte predicate a literal's
        // octets decide is `true` or `false`, and its clause is then settled.
        Proposition::Equal(left, right) => match (
            bound_term(left, bindings, computation_names)?,
            bound_term(right, bindings, computation_names)?,
        ) {
            (ScalarTerm::Boolean(left), ScalarTerm::Boolean(right)) => {
                if left == right {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                }
            }
            (left, right) => Proposition::Equal(left, right),
        },
        Proposition::LessThan(left, right) => Proposition::LessThan(
            bound_term(left, bindings, computation_names)?,
            bound_term(right, bindings, computation_names)?,
        ),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(
            bound_term(left, bindings, computation_names)?,
            bound_term(right, bindings, computation_names)?,
        ),
        Proposition::IntegerMathEqual(left, right) => {
            let mut left = bound_mathematical(left, bindings, computation_names)?;
            let mut right = bound_mathematical(right, bindings, computation_names)?;
            // Substituting a literal can change the canonical order of this
            // symmetric relation; keep its operands ordered after binding.
            if left > right {
                std::mem::swap(&mut left, &mut right);
            }
            Proposition::IntegerMathEqual(left, right)
        }
        Proposition::IntegerMathLessThan(left, right) => Proposition::IntegerMathLessThan(
            bound_mathematical(left, bindings, computation_names)?,
            bound_mathematical(right, bindings, computation_names)?,
        ),
        Proposition::IntegerMathLessOrEqual(left, right) => Proposition::IntegerMathLessOrEqual(
            bound_mathematical(left, bindings, computation_names)?,
            bound_mathematical(right, bindings, computation_names)?,
        ),
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            // A comparison keeps its IEEE predicate while names change. In
            // particular, an ordered false result is not the opposite integer
            // relation: either operand may be NaN.
            let mut left = bound_term(left, bindings, computation_names)?;
            let mut right = bound_term(right, bindings, computation_names)?;
            if left.scalar_type() != ScalarType::IeeeFloat(*format)
                || right.scalar_type() != ScalarType::IeeeFloat(*format)
            {
                return Err(Error::from("float clause substitution changes its format"));
            }
            if kind.is_symmetric() && left > right {
                std::mem::swap(&mut left, &mut right);
            }
            Proposition::ScalarIeeeFloatComparison {
                kind: *kind,
                format: *format,
                left,
                right,
            }
        }
        Proposition::StructuralCaseMembership { subject, case } => {
            bindings.case_predicate(subject.root(), subject.path(), *case)?
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => Proposition::Implication {
            premise: Box::new(substitute_clause_with_computation_names(
                premise,
                bindings,
                computation_names,
            )?),
            conclusion: Box::new(substitute_clause_with_computation_names(
                conclusion,
                bindings,
                computation_names,
            )?),
        },
        Proposition::Conjunction(parts) => connective(parts, bindings, computation_names, true)?,
        Proposition::Disjunction(parts) => connective(parts, bindings, computation_names, false)?,
        _ => {
            return Err(Error::from("clause form outside the scalar subset"));
        }
    })
}

/// One term of a clause under substitution.
pub fn substitute_clause_term<Error: From<&'static str>>(
    term: &ScalarTerm,
    bindings: &mut dyn ClauseBindings<Error = Error>,
) -> Result<ScalarTerm, Error> {
    bound_term(term, bindings, &[])
}

fn bound_term<Error: From<&'static str>>(
    term: &ScalarTerm,
    bindings: &mut dyn ClauseBindings<Error = Error>,
    computation_names: &[(ScalarTerm, ScalarTerm)],
) -> Result<ScalarTerm, Error> {
    enum Pending {
        Visit(ScalarTerm),
        Complete(ScalarTerm, usize),
    }
    let mut pending = vec![Pending::Visit(term.clone())];
    let mut completed = Vec::new();
    while let Some(step) = pending.pop() {
        if let Pending::Visit(term) = &step
            && let Ok(index) = computation_names.binary_search_by(|(source, _)| source.cmp(term))
        {
            completed.push(computation_names[index].1.clone());
            continue;
        }
        let resolved = match step {
            Pending::Complete(mut term, count) => {
                if completed.len() < count {
                    return Err(Error::from("clause computation lost a resolved operand"));
                }
                for operand in term.operands_mut().into_iter().rev() {
                    *operand = completed
                        .pop()
                        .ok_or(Error::from("clause computation lost a resolved operand"))?;
                }
                match term {
                    ScalarTerm::StructuralRead {
                        root,
                        path,
                        scalar_type,
                    } => bindings.structural_read(root, &path, scalar_type)?,
                    other @ ScalarTerm::DeclarationApplication { .. } => other,
                    other => bindings.computed(other)?,
                }
            }
            Pending::Visit(term) => match term {
                ScalarTerm::Value { id, scalar_type } => bindings.value(id, scalar_type)?,
                ScalarTerm::IntegerField {
                    version,
                    root,
                    path,
                    scalar_type,
                } => bindings.field(version, root, &path, ScalarType::Integer(scalar_type))?,
                ScalarTerm::BooleanField {
                    version,
                    root,
                    path,
                } => bindings.field(version, root, &path, ScalarType::Boolean)?,
                ScalarTerm::IeeeFloatField {
                    version,
                    root,
                    path,
                    format,
                } => bindings.field(version, root, &path, ScalarType::IeeeFloat(format))?,
                ScalarTerm::ViewExtent {
                    root,
                    path,
                    scalar_type,
                } => bindings.extent(root, &path, scalar_type)?,
                ScalarTerm::ByteSequencePredicate {
                    predicate,
                    root,
                    path,
                } => bindings.byte_predicate(predicate, root, &path)?,
                ScalarTerm::DeclarationApplication { ref arguments, .. }
                    if arguments.is_empty() =>
                {
                    term
                }
                ScalarTerm::Application { .. }
                | semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::Boolean(_)
                | ScalarTerm::IeeeFloatLiteral(_) => term,
                mut term => {
                    let first = pending.len();
                    let storage = matches!(term, ScalarTerm::StructuralRead { .. });
                    let operands = term.operands_mut();
                    let count = operands.len();
                    if count == 0 && !storage {
                        return Err(Error::from("clause term outside the scalar subset"));
                    }
                    // Move each operand once. Every temporary is replaced
                    // before its parent reaches bindings; an error discards
                    // the unfinished tree.
                    for operand in operands.into_iter().rev() {
                        pending.push(Pending::Visit(std::mem::replace(
                            operand,
                            ScalarTerm::Boolean(false),
                        )));
                    }
                    pending.insert(first, Pending::Complete(term, count));
                    continue;
                }
            },
        };
        completed.push(resolved);
    }
    if completed.len() != 1 {
        return Err(Error::from("clause substitution did not produce one term"));
    }
    completed
        .pop()
        .ok_or(Error::from("clause substitution did not produce one term"))
}

/// One mathematical-integer term of a clause under substitution. An embedded
/// name is replaced by what `bindings` says it stands for, embedded again:
/// the value keeps its carrier, and a literal actual is the mathematical
/// integer it denotes (`IntegerMathTerm::embed`). The arithmetic around it is
/// over unbounded integers and is kept as written
/// (mathematical_values.md: "These terms denote unbounded mathematical
/// integers and cannot overflow").
fn bound_mathematical<Error: From<&'static str>>(
    term: &IntegerMathTerm,
    bindings: &mut dyn ClauseBindings<Error = Error>,
    computation_names: &[(ScalarTerm, ScalarTerm)],
) -> Result<IntegerMathTerm, Error> {
    let embedded = |term: ScalarTerm| {
        IntegerMathTerm::embed(term)
            .ok_or(Error::from("clause embeds a term that is not an integer"))
    };
    enum Pending {
        Visit(IntegerMathTerm),
        Complete(IntegerMathTerm, usize),
    }
    let mut pending = vec![Pending::Visit(term.clone())];
    let mut completed = Vec::new();
    while let Some(step) = pending.pop() {
        let resolved = match step {
            Pending::Complete(mut term, count) => {
                if completed.len() < count {
                    return Err(Error::from("mathematical clause lost a resolved operand"));
                }
                for operand in term.operands_mut().into_iter().rev() {
                    *operand = completed
                        .pop()
                        .ok_or(Error::from("mathematical clause lost a resolved operand"))?;
                }
                term
            }
            Pending::Visit(term) => match term {
                IntegerMathTerm::IntegerLiteral(_) => term,
                IntegerMathTerm::MathValue { source_type, value } => {
                    embedded(bindings.value(value, ScalarType::Integer(source_type))?)?
                }
                IntegerMathTerm::Embed(scalar) => {
                    embedded(bound_term(&scalar, bindings, computation_names)?)?
                }
                mut term => {
                    // Clone the tree once, then move every owned operand once.
                    // Re-cloning each mathematical subtree grows with depth.
                    let first = pending.len();
                    let operands = term.operands_mut();
                    let count = operands.len();
                    for operand in operands.into_iter().rev() {
                        pending.push(Pending::Visit(std::mem::replace(
                            operand,
                            IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(
                                0,
                            )),
                        )));
                    }
                    pending.insert(first, Pending::Complete(term, count));
                    continue;
                }
            },
        };
        completed.push(resolved);
    }
    if completed.len() != 1 {
        return Err(Error::from("mathematical clause did not produce one term"));
    }
    completed
        .pop()
        .ok_or(Error::from("mathematical clause did not produce one term"))
}

/// When two Boolean predicates agree, either both are true or both are
/// false. After the reader has bound each case test to its observation,
/// that proposition is the equality of the two observed Booleans.
fn equal_observations(alternatives: &[Proposition]) -> Option<Proposition> {
    let [
        Proposition::Conjunction(first),
        Proposition::Conjunction(second),
    ] = alternatives
    else {
        return None;
    };
    fn positive_term(proposition: &Proposition) -> Option<&ScalarTerm> {
        let Proposition::Equal(left, right) = proposition else {
            return None;
        };
        match (left, right) {
            (value, ScalarTerm::Boolean(true)) | (ScalarTerm::Boolean(true), value)
                if value.scalar_type() == ScalarType::Boolean =>
            {
                Some(value)
            }
            _ => None,
        }
    }
    for (positive, negative) in [(first, second), (second, first)] {
        let ([left, right], [negative_left, negative_right]) =
            (positive.as_slice(), negative.as_slice())
        else {
            continue;
        };
        let negates = |negative: &Proposition, positive: &Proposition| {
            matches!(negative, Proposition::Implication { premise, conclusion }
                if premise.as_ref() == positive && conclusion.as_ref() == &Proposition::Falsehood)
        };
        if (negates(negative_left, left) && negates(negative_right, right))
            || (negates(negative_left, right) && negates(negative_right, left))
        {
            return Some(Proposition::Equal(
                positive_term(left)?.clone(),
                positive_term(right)?.clone(),
            ));
        }
    }
    None
}

/// A conjunction (`conjunction`) or disjunction under substitution. The
/// deciding constant is `Falsehood` for a conjunction and `Truth` for a
/// disjunction: one part equal to it decides the whole, and then a part
/// that could not be stated does not matter. The other constant is the
/// connective's unit and is dropped.
fn connective<Error: From<&'static str>>(
    parts: &[Proposition],
    bindings: &mut dyn ClauseBindings<Error = Error>,
    computation_names: &[(ScalarTerm, ScalarTerm)],
    conjunction: bool,
) -> Result<Proposition, Error> {
    let (deciding, unit) = if conjunction {
        (Proposition::Falsehood, Proposition::Truth)
    } else {
        (Proposition::Truth, Proposition::Falsehood)
    };
    let mut kept = Vec::with_capacity(parts.len());
    let mut unstated = None;
    let mut decided = false;
    for part in parts {
        match substitute_clause_with_computation_names(part, bindings, computation_names) {
            Ok(part) if part == deciding => {
                if !bindings.requires_complete_terms() {
                    return Ok(deciding);
                }
                decided = true;
            }
            Ok(part) if part == unit => {}
            Ok(part) => kept.push(part),
            Err(unbound) => unstated = unstated.or(Some(unbound)),
        }
    }
    if let Some(unbound) = unstated {
        return Err(unbound);
    }
    if decided {
        return Ok(deciding);
    }
    Ok(match kept.len() {
        0 => unit,
        1 => kept.remove(0),
        _ if conjunction => Proposition::Conjunction(kept),
        _ if let Some(equal) = equal_observations(&kept) => equal,
        _ => Proposition::Disjunction(kept),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, StructuralFieldId};

    #[test]
    fn ieee_clauses_keep_the_predicate_and_exact_actuals() {
        use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
        let format = IeeeFloatFormat::Binary32;
        let value =
            |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format));
        for kind in [
            IeeeFloatComparisonKind::Equal,
            IeeeFloatComparisonKind::NotEqual,
            IeeeFloatComparisonKind::LessThan,
            IeeeFloatComparisonKind::NotLessThan,
            IeeeFloatComparisonKind::LessOrEqual,
            IeeeFloatComparisonKind::NotLessOrEqual,
        ] {
            let original = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: value(1),
                right: value(2),
            };
            let expected = if kind.is_symmetric() {
                (value(1), value(2))
            } else {
                (value(2), value(1))
            };
            assert_eq!(
                substitute_clause(&original, &mut Inputs).unwrap(),
                Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left: expected.0,
                    right: expected.1
                }
            );
        }
        for bits in [0x8000_0000, 0x7fc0_0042] {
            let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(bits));
            assert_eq!(
                substitute_clause_term(&literal, &mut Inputs).unwrap(),
                literal
            );
        }
    }

    struct Inputs;

    fn scalar_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
    }

    impl ClauseBindings for Inputs {
        type Error = &'static str;

        fn value(
            &mut self,
            formal: ValueId,
            carrier: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            match formal.get() {
                1 | 2 => Ok(ScalarTerm::value(
                    ValueId::new(3 - formal.get()).unwrap(),
                    carrier,
                )),
                _ => Err("unbound value"),
            }
        }

        fn field(
            &mut self,
            _: ContentPlaceVersion,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            carrier: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            if root.get() != 1 {
                return Err("unbound root");
            }
            match path {
                [CanonicalStructuralPathSegment::Field(field)] if field.get() == 2 => {
                    Ok(ScalarTerm::value(ValueId::new(7).unwrap(), carrier))
                }
                _ => Err("unbound field"),
            }
        }

        fn case(
            &mut self,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("unbound case")
        }
    }

    #[test]
    fn checked_clause_substitution_preserves_selected_fields_and_simultaneous_values() {
        let field = |selected| ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(selected).unwrap(),
            )],
            scalar_type: scalar_type().as_integer().unwrap(),
        };
        let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar_type());
        let clause = Proposition::LessThan(field(2), value(1));
        assert_eq!(
            substitute_clause(&clause, &mut Inputs),
            Ok(Proposition::LessThan(value(7), value(2)))
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(field(1), value(1)), &mut Inputs),
            Err("unbound field")
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(field(2), value(3)), &mut Inputs),
            Err("unbound value")
        );
        assert_eq!(
            substitute_clause(&Proposition::LessThan(value(1), value(2)), &mut Inputs),
            Ok(Proposition::LessThan(value(2), value(1)))
        );
    }

    #[test]
    fn mathematical_substitution_preserves_operand_order_and_simultaneous_names() {
        let integer = scalar_type().as_integer().unwrap();
        let value = |raw| IntegerMathTerm::MathValue {
            source_type: integer,
            value: ValueId::new(raw).unwrap(),
        };
        let expression = |left, right| {
            IntegerMathTerm::Subtract(
                Box::new(value(left)),
                Box::new(IntegerMathTerm::Embed(Box::new(
                    ScalarTerm::ExactIntegerAdd {
                        scalar_type: integer,
                        left: Box::new(ScalarTerm::value(
                            ValueId::new(right).unwrap(),
                            scalar_type(),
                        )),
                        right: Box::new(ScalarTerm::Integer {
                            scalar_type: integer,
                            value: IntegerValue::Unsigned(1),
                        }),
                    },
                ))),
            )
        };
        let clause = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
            expression(1, 2),
        );
        clause.validate().unwrap();
        assert_eq!(
            substitute_clause(&clause, &mut Inputs),
            Ok(Proposition::IntegerMathEqual(
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                expression(2, 1)
            ))
        );
        let foreign = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
            expression(1, 99),
        );
        assert_eq!(
            substitute_clause(&foreign, &mut Inputs),
            Err("unbound value")
        );
    }

    #[test]
    fn computed_bindings_receive_resolved_children_and_keep_their_failures() {
        struct Computations {
            pending: Vec<ScalarTerm>,
            refuse_child: bool,
        }

        impl ClauseBindings for Computations {
            type Error = &'static str;

            fn value(
                &mut self,
                id: ValueId,
                scalar: ScalarType,
            ) -> Result<ScalarTerm, Self::Error> {
                Inputs.value(id, scalar)
            }

            fn field(
                &mut self,
                version: ContentPlaceVersion,
                root: PlaceId,
                path: &[CanonicalStructuralPathSegment],
                scalar: ScalarType,
            ) -> Result<ScalarTerm, Self::Error> {
                Inputs.field(version, root, path, scalar)
            }

            fn case(
                &mut self,
                root: PlaceId,
                path: &[CanonicalStructuralPathSegment],
                case: StructuralCaseId,
            ) -> Result<CaseAnswer, Self::Error> {
                Inputs.case(root, path, case)
            }

            fn computed(&mut self, term: ScalarTerm) -> Result<ScalarTerm, Self::Error> {
                if self.refuse_child {
                    return Err("child formation refused");
                }
                assert!(
                    term.operands()
                        .iter()
                        .all(|term| term.operands().is_empty())
                );
                let result = ScalarTerm::value(
                    ValueId::new(10 + self.pending.len() as u64).unwrap(),
                    term.scalar_type(),
                );
                self.pending.push(term);
                Ok(result)
            }
        }

        let integer = scalar_type().as_integer().unwrap();
        let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar_type());
        let one = ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).unwrap();
        let field = ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(2).unwrap(),
            )],
            scalar_type: integer,
        };
        let child = ScalarTerm::exact_integer_subtract(integer, value(1), one.clone()).unwrap();
        let expression = ScalarTerm::exact_integer_add(integer, field, child).unwrap();
        let mut inputs = Computations {
            pending: Vec::new(),
            refuse_child: false,
        };
        assert_eq!(
            substitute_clause_term(&expression, &mut inputs),
            Ok(value(11))
        );
        assert_eq!(
            inputs.pending,
            [
                ScalarTerm::exact_integer_subtract(integer, value(2), one).unwrap(),
                ScalarTerm::exact_integer_add(integer, value(7), value(10)).unwrap(),
            ],
            "the parent keeps the resolved field and exact child correspondence",
        );
        let mut refused = Computations {
            pending: Vec::new(),
            refuse_child: true,
        };
        assert_eq!(
            substitute_clause_term(&expression, &mut refused),
            Err("child formation refused"),
        );
        assert!(
            refused.pending.is_empty(),
            "the parent must never be registered"
        );
    }

    #[test]
    fn implication_substitution_keeps_both_scoped_operands_and_refuses_unbound_names() {
        let predicate = |raw| {
            Proposition::Equal(
                ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Boolean),
                ScalarTerm::Boolean(true),
            )
        };
        let negated = Proposition::Implication {
            premise: Box::new(predicate(1)),
            conclusion: Box::new(Proposition::Falsehood),
        };
        assert_eq!(
            substitute_clause(&negated, &mut Inputs),
            Ok(Proposition::Implication {
                premise: Box::new(predicate(2)),
                conclusion: Box::new(Proposition::Falsehood),
            })
        );
        let both = Proposition::Implication {
            premise: Box::new(predicate(1)),
            conclusion: Box::new(predicate(2)),
        };
        assert_eq!(
            substitute_clause(&both, &mut Inputs),
            Ok(Proposition::Implication {
                premise: Box::new(predicate(2)),
                conclusion: Box::new(predicate(1)),
            })
        );
        let unknown_conclusion = Proposition::Implication {
            premise: Box::new(Proposition::Falsehood),
            conclusion: Box::new(predicate(3)),
        };
        assert_eq!(
            substitute_clause(&unknown_conclusion, &mut Inputs),
            Err("unbound value")
        );
        let unbound = Proposition::Implication {
            premise: Box::new(predicate(3)),
            conclusion: Box::new(Proposition::Truth),
        };
        assert_eq!(
            substitute_clause(&unbound, &mut Inputs),
            Err("unbound value")
        );
    }
}

#[cfg(test)]
mod meaning_template_tests {
    use super::*;
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use semantic_vocabulary::{ClauseIdentity, IeeeFloatFormat, StructuralFieldId};

    fn equation(right: ScalarTerm) -> Proposition {
        let f = IeeeFloatFormat::Binary32;
        let scalar = ScalarType::IeeeFloat(f);
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "subtract",
            &[Format, Meaning, Meaning],
            Meaning,
        )
        .unwrap();
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                value(3),
                operation.contract_identity(),
                f,
                [value(1), right],
            )
            .unwrap(),
        )
    }

    struct Actuals {
        wrong_format: bool,
        missing_result: bool,
    }
    impl ClauseBindings for Actuals {
        type Error = &'static str;
        fn value(&mut self, id: ValueId, scalar: ScalarType) -> Result<ScalarTerm, Self::Error> {
            let actual = match id.get() {
                1 => 2,
                2 => 1,
                3 if !self.missing_result => 30,
                _ => return Err("unmapped formal/result"),
            };
            Ok(ScalarTerm::value(
                ValueId::new(actual).unwrap(),
                if self.wrong_format {
                    ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)
                } else {
                    scalar
                },
            ))
        }
        fn field(
            &mut self,
            version: ContentPlaceVersion,
            _: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            scalar: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let ScalarType::IeeeFloat(format) = scalar else {
                return Err("not a float field");
            };
            Ok(ScalarTerm::IeeeFloatField {
                version,
                root: PlaceId::new(5).unwrap(),
                path: path.to_vec(),
                format,
            })
        }
        fn case(
            &mut self,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("not a case")
        }
        fn validate_float_meaning_source(&mut self, _: &ScalarTerm) -> Result<(), Self::Error> {
            // This test checks template substitution, not concrete projection admission.
            Ok(())
        }
    }

    #[test]
    fn float_meaning_templates_substitute_actuals_results_and_saved_field_versions() {
        let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar);
        let original = equation(value(2));
        let mapped = substitute_clause(
            &original,
            &mut Actuals {
                wrong_format: false,
                missing_result: false,
            },
        )
        .unwrap();
        let Proposition::DeclarationIdentity(clause) = mapped else {
            unreachable!()
        };
        let ids = clause
            .float_sources()
            .map(|source| match source {
                ScalarTerm::Value { id, .. } => id.get(),
                _ => panic!("an actual/result lost its scalar identity"),
            })
            .collect::<Vec<_>>();
        assert_eq!(ids, vec![30, 2, 1]);
        assert_eq!(clause.left, 0);
        assert_eq!(clause.right, 3);
        let semantic_vocabulary::FloatMeaningClauseValue::Application {
            contract,
            format,
            operands,
        } = clause.float_meaning_row(3).unwrap()
        else {
            panic!("semantic application was lost")
        };
        assert_eq!(*format, IeeeFloatFormat::Binary32);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "subtract",
            &[Format, Meaning, Meaning],
            Meaning,
        )
        .unwrap();
        assert_eq!(*contract, operation.contract_identity());
        assert_eq!(
            operands,
            &vec![
                semantic_vocabulary::FloatMeaningClauseOperand::Format(IeeeFloatFormat::Binary32),
                semantic_vocabulary::FloatMeaningClauseOperand::Meaning(
                    semantic_vocabulary::FloatMeaningSlot(1)
                ),
                semantic_vocabulary::FloatMeaningClauseOperand::Meaning(
                    semantic_vocabulary::FloatMeaningSlot(2)
                ),
            ]
        );
        assert!(
            substitute_clause(
                &original,
                &mut Actuals {
                    wrong_format: true,
                    missing_result: false
                }
            )
            .is_err()
        );
        assert!(
            substitute_clause(
                &original,
                &mut Actuals {
                    wrong_format: false,
                    missing_result: true
                }
            )
            .is_err()
        );
        for version in [ContentPlaceVersion::Current, ContentPlaceVersion::Entry] {
            let field = ScalarTerm::IeeeFloatField {
                version,
                root: PlaceId::new(1).unwrap(),
                path: vec![CanonicalStructuralPathSegment::Field(
                    StructuralFieldId::new(7).unwrap(),
                )],
                format: IeeeFloatFormat::Binary32,
            };
            let mapped = substitute_clause(
                &equation(field),
                &mut Actuals {
                    wrong_format: false,
                    missing_result: false,
                },
            )
            .unwrap();
            let Proposition::DeclarationIdentity(clause) = mapped else {
                unreachable!()
            };
            assert!(clause.float_sources().any(|source| matches!(source, ScalarTerm::IeeeFloatField { version: actual, root, .. } if *actual==version && root.get()==5)));
        }
    }
}

#[cfg(test)]
mod sufficient_goal_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    struct Alternatives;

    impl ClauseBindings for Alternatives {
        type Error = &'static str;
        fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
            Err("no scalar value")
        }
        fn field(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            Err("no single reaching identity")
        }
        fn field_alternatives(
            &mut self,
            _: ContentPlaceVersion,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: ScalarType,
        ) -> Result<Vec<ScalarTerm>, Self::Error> {
            Ok(vec![literal(1), literal(2)])
        }
        fn case(
            &mut self,
            _: PlaceId,
            _: &[CanonicalStructuralPathSegment],
            _: StructuralCaseId,
        ) -> Result<CaseAnswer, Self::Error> {
            Err("no case")
        }
    }

    fn byte() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    }
    fn literal(value: u128) -> ScalarTerm {
        ScalarTerm::integer(byte(), IntegerValue::Unsigned(value)).unwrap()
    }
    fn field(index: u64) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::FixedIndex(index)],
            scalar_type: byte(),
        }
    }

    #[test]
    fn sufficient_goals_require_every_alternative_without_creating_read_equations() {
        let goal = Proposition::LessOrEqual(field(0), literal(2));
        assert!(substitute_clause(&goal, &mut Alternatives).is_err());
        assert_eq!(
            substitute_sufficient_clause(&goal, &mut Alternatives).unwrap(),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(literal(1), literal(2)),
                Proposition::LessOrEqual(literal(2), literal(2)),
            ])
        );
        let unequal = Proposition::LessThan(field(0), field(0));
        assert_eq!(
            substitute_sufficient_clause(&unequal, &mut Alternatives).unwrap(),
            Proposition::Conjunction(vec![
                Proposition::LessThan(literal(1), literal(1)),
                Proposition::LessThan(literal(2), literal(2)),
            ])
        );
        let related_cells = Proposition::Disjunction(vec![
            Proposition::Equal(field(0), literal(1)),
            Proposition::Equal(field(1), literal(2)),
        ]);
        assert!(!holds(
            &substitute_sufficient_clause(&related_cells, &mut Alternatives).unwrap()
        ));
        let equality = Proposition::Equal(field(0), field(1));
        assert!(substitute_sufficient_clause(&equality, &mut Alternatives).is_err());
    }
    fn holds(goal: &Proposition) -> bool {
        let integer = |term: &ScalarTerm| match term {
            ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } => *value,
            other => panic!("expected a substituted literal: {other:?}"),
        };
        match goal {
            Proposition::Truth => true,
            Proposition::Falsehood => false,
            Proposition::Conjunction(parts) => parts.iter().all(holds),
            Proposition::Disjunction(parts) => parts.iter().any(holds),
            Proposition::Implication {
                premise,
                conclusion,
            } => !holds(premise) || holds(conclusion),
            Proposition::Equal(left, right) => integer(left) == integer(right),
            Proposition::LessThan(left, right) => integer(left) < integer(right),
            Proposition::LessOrEqual(left, right) => integer(left) <= integer(right),
            other => panic!("expected a closed scalar condition: {other:?}"),
        }
    }

    #[test]
    fn sufficient_disjunctions_preserve_whole_goals_and_uniform_branches() {
        let one_observation = Proposition::Disjunction(vec![
            Proposition::Equal(field(0), literal(1)),
            Proposition::Equal(field(0), literal(2)),
        ]);
        assert!(holds(
            &substitute_sufficient_clause(&one_observation, &mut Alternatives).unwrap()
        ));
        let uniform_branch = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(field(0), literal(2)),
                Proposition::LessOrEqual(field(1), literal(2)),
            ]),
            Proposition::Equal(field(0), literal(0)),
        ]);
        assert!(holds(
            &substitute_sufficient_clause(&uniform_branch, &mut Alternatives).unwrap()
        ));
        let mixed = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(field(0), literal(1)),
                Proposition::Equal(field(1), literal(1)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(field(0), literal(2)),
                Proposition::Equal(field(1), literal(2)),
            ]),
        ]);
        assert!(
            !holds(&substitute_sufficient_clause(&mixed, &mut Alternatives).unwrap()),
            "different alternatives cannot each choose a favorable branch"
        );
    }
    #[test]
    fn sufficient_implications_weaken_the_premise_and_keep_correlated_cases() {
        let vacuous = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(0))),
            conclusion: Box::new(Proposition::Equal(field(1), literal(0))),
        };
        assert!(holds(
            &substitute_sufficient_clause(&vacuous, &mut Alternatives).unwrap()
        ));
        let correlated = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(1))),
            conclusion: Box::new(Proposition::Equal(field(0), literal(1))),
        };
        assert!(holds(
            &substitute_sufficient_clause(&correlated, &mut Alternatives).unwrap()
        ));
        let unrelated = Proposition::Implication {
            premise: Box::new(Proposition::Equal(field(0), literal(1))),
            conclusion: Box::new(Proposition::Equal(field(1), literal(1))),
        };
        assert!(
            !holds(&substitute_sufficient_clause(&unrelated, &mut Alternatives).unwrap()),
            "strengthening the premise would hide the case where only it is true"
        );
    }
}
