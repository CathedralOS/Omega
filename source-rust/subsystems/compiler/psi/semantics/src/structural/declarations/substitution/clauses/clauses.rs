// Checked clause substitution shared by elaboration and proof checking.
// We rewrite a `Proposition` or `ScalarTerm` written over an owner's names
// (callee formals, callback relation slots, or data-type `requires` fields)
// into the consumer's exact program point through a `ClauseBindings`
// implementation.
//
// Missing names and unsupported proposition forms return errors rather than
// silently retaining callee IDs. Case tests simplify via `CaseAnswer`: when
// structure decides a case (`Holds(bool)`), enclosing conjunctions and
// disjunctions short-circuit so inactive sum payloads are never projected;
// when a sum is only known at a storage boundary (`Named(ValueId)`), the test
// becomes a Boolean equality over that boundary name. Callers may also pass a
// sorted `computation_names` table so whole compound terms cross a boundary
// even when their sub-operands do not.

// Scope boundary: `substitute_clause` performs exact substitution for both
// assumptions and goals. Conservative multi-alternative goal approximation
// lives in `sufficient_goal.rs` and must never be used to publish knowledge.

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
                ScalarTerm::value(
                    id,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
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
    version: ContentPlaceVersion,
    root: PlaceId,
    path: &[ScalarReadProjection],
    value_type: ScalarType,
) -> Result<ScalarTerm, B::Error> {
    if path.is_empty() {
        return bindings.field(version, root, &[], value_type);
    }
    let mut fixed = Vec::with_capacity(path.len());
    for step in path {
        let segment = match step {
            ScalarReadProjection::Referent => CanonicalStructuralPathSegment::Referent,
            ScalarReadProjection::Static(step) => *step,
            ScalarReadProjection::Index(index) => {
                let (_, literal) = index.integer_value().ok_or_else(|| {
                    B::Error::from("indexed clause needs an observation of its selected storage")
                })?;
                let index = match literal {
                    semantic_vocabulary::IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
                    semantic_vocabulary::IntegerValue::Signed(value) => u64::try_from(value).ok(),
                }
                .ok_or_else(|| {
                    B::Error::from(
                        "indexed clause needs a current observation of its selected storage",
                    )
                })?;
                CanonicalStructuralPathSegment::FixedIndex(index)
            }
            ScalarReadProjection::Extent | ScalarReadProjection::Alignment => {
                return Err(B::Error::from(
                    "indexed clause needs a current observation of its selected storage",
                ));
            }
        };
        fixed.push(segment);
    }
    bindings.field(version, root, &fixed, value_type)
}

/// An overapproximation for a goal only. For a single indexed store the
/// two alternatives are ordered by whether the selectors coincide.
pub struct GoalValues {
    values: Vec<ScalarTerm>,
    selectors: Option<Box<(ScalarTerm, ScalarTerm)>>,
}

impl GoalValues {
    pub fn choices(values: Vec<ScalarTerm>) -> Self {
        Self {
            values,
            selectors: None,
        }
    }

    pub fn single(value: ScalarTerm) -> Self {
        Self::choices(vec![value])
    }

    pub fn after_store(
        written: ScalarTerm,
        selected: ScalarTerm,
        stored: ScalarTerm,
        previous: ScalarTerm,
    ) -> Self {
        if stored == previous {
            return Self::single(stored);
        }
        Self {
            values: vec![stored, previous],
            selectors: Some(Box::new((written, selected))),
        }
    }

    /// Combining several possible addresses loses the selector correspondence.
    pub fn into_values(self) -> Vec<ScalarTerm> {
        self.values
    }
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
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        let subject = subject
            .static_subject()
            .ok_or_else(|| Self::Error::from("no indexed input correspondence"))?;
        self.identity_input(&subject).map(Into::into)
    }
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
    /// The term a scalar application (e.g. a layout observation) stands for.
    fn application(
        &mut self,
        application: semantic_vocabulary::ScalarApplicationId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::Application {
            application,
            scalar_type,
        })
    }
    /// Goal-only alternatives for an owner-local logical name. A join may
    /// bind a saved storage observation to the incoming actual's contents.
    fn value_alternatives(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Self::Error> {
        self.value(id, scalar_type).map(GoalValues::single)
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
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        bind_fixed_read(self, version, root, path, value_type)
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
    ) -> Result<GoalValues, Self::Error> {
        self.field(version, root, path, scalar_type)
            .map(GoalValues::single)
    }

    /// A conservative set of values a projected scalar read (such as a dynamic
    /// index into a fixed-size array) may observe. Used only by goal
    /// substitution, never for ordinary substitution or knowledge publication.
    fn structural_read_alternatives(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<GoalValues, Self::Error> {
        self.structural_read(version, root, path, value_type)
            .map(GoalValues::single)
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
    /// The portable byte-contents observation or concrete literal bytes
    /// corresponding to the byte sequence at `path` beneath `root` at `version`.
    fn byte_contents(
        &mut self,
        _version: ContentPlaceVersion,
        _root: PlaceId,
        _path: &[ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        Err(Self::Error::from(
            "clause byte-contents observation has no byte source correspondence",
        ))
    }
    /// Whether the sum at `path` beneath `root` is `case` where the clause is
    /// used: decided by structure, or named by the Boolean the consumer
    /// gives that sum's case at a storage boundary.
    fn case(
        &mut self,
        _version: ContentPlaceVersion,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _case: StructuralCaseId,
    ) -> Result<CaseAnswer, Self::Error> {
        Err(Self::Error::from(
            "clause sum case has no structural observation",
        ))
    }

    /// Resolve a case predicate, or retain its exact subject when only scalar
    /// names are being changed within the same machine.
    fn case_predicate(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        self.case(version, root, path, case)
            .map(CaseAnswer::proposition)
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

    fn computed_integer_math(
        &mut self,
        term: IntegerMathTerm,
    ) -> Result<IntegerMathTerm, Self::Error> {
        Ok(term)
    }

    /// Push a formed implication premise onto the formation scope while forming
    /// its conclusion, returning the number of premises added so the caller can
    /// pop them unconditionally afterward.
    fn push_implication_premise(&mut self, _premise: &Proposition) -> usize {
        0
    }

    /// Remove premises added by a matching `push_implication_premise`.
    fn pop_implication_premise(&mut self, _count: usize) {}

    /// True when already-formed operands of a conjunction (or negated operands
    /// of a disjunction) may supply premises to form sibling operands.
    /// Mathematical predicate definitions keep this false so a body cannot
    /// assume its own conjuncts to justify partial terms.
    fn connective_supplies_premises(&self) -> bool {
        false
    }
}

/// Substitute actual scalar and structural subjects from a callback result
/// relation application `F::ensures(a1, ..., an, r)` into the selected
/// callback's published `ensures` propositions.
pub fn substitute_callback_ensures(
    clauses: &[Proposition],
    scalars: &[ScalarTerm],
    places: &[semantic_vocabulary::ProjectedClauseInput],
) -> Result<Vec<Proposition>, &'static str> {
    struct CallbackRelationBindings<'a> {
        scalars: &'a [ScalarTerm],
        places: &'a [semantic_vocabulary::ProjectedClauseInput],
    }
    impl CallbackRelationBindings<'_> {
        fn resolve_static_subject(
            &self,
            root: PlaceId,
            suffix: &[CanonicalStructuralPathSegment],
        ) -> Result<(PlaceId, Vec<CanonicalStructuralPathSegment>), &'static str> {
            let actual = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            let actual = actual
                .static_subject()
                .ok_or("callback result relation needs a statically selected structural subject")?;
            let mut path = Vec::with_capacity(actual.path().len() + suffix.len());
            path.extend_from_slice(actual.path());
            path.extend_from_slice(suffix);
            Ok((actual.root(), path))
        }
    }
    impl ClauseBindings for CallbackRelationBindings<'_> {
        type Error = &'static str;
        fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
            let subject = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            if !subject.path.is_empty() {
                return Err("callback result relation nested structural subject");
            }
            Ok(subject.root)
        }
        fn identity_input(
            &mut self,
            subject: &semantic_vocabulary::StructuralCaseSubject,
        ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
            let (root, path) = self.resolve_static_subject(subject.root(), subject.path())?;
            Ok(semantic_vocabulary::StructuralCaseSubject::new(root, path))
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
            version: ContentPlaceVersion,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            scalar_type: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let supplied = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            if let Some(fixed) = supplied.static_subject() {
                let root = fixed.root();
                let path = [fixed.path(), path].concat();
                return Ok(match scalar_type {
                    ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                        version,
                        root,
                        path,
                        scalar_type,
                    },
                    ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                        version,
                        root,
                        path,
                        width,
                    },
                    ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                        version,
                        root,
                        path,
                        format,
                    },
                    ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                        return Err("callback relation cannot observe a callable field");
                    }
                });
            }
            if matches!(scalar_type, ScalarType::Callable(_)) {
                return Err("callback relation cannot observe a callable field");
            }
            let path = path
                .iter()
                .copied()
                .map(ScalarReadProjection::from)
                .collect::<Vec<_>>();
            self.structural_read(version, root, &path, scalar_type)
        }
        fn structural_read(
            &mut self,
            version: ContentPlaceVersion,
            root: PlaceId,
            path: &[ScalarReadProjection],
            ty: ScalarType,
        ) -> Result<ScalarTerm, Self::Error> {
            let actual = self
                .places
                .get(root.get().saturating_sub(1) as usize)
                .ok_or("callback result relation structural subject out of range")?;
            let mut combined = actual.path.clone();
            combined.extend_from_slice(path);
            Ok(ScalarTerm::StructuralRead {
                version,
                root: actual.root,
                path: combined,
                scalar_type: ty,
            })
        }
        fn extent(
            &mut self,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            scalar_type: semantic_vocabulary::IntegerType,
        ) -> Result<ScalarTerm, Self::Error> {
            let (root, path) = self.resolve_static_subject(root, path)?;
            Ok(ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type,
            })
        }
        fn byte_predicate(
            &mut self,
            predicate: semantic_vocabulary::ByteSequencePredicate,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
        ) -> Result<ScalarTerm, Self::Error> {
            let (root, path) = self.resolve_static_subject(root, path)?;
            Ok(ScalarTerm::ByteSequencePredicate {
                predicate,
                root,
                path,
            })
        }
        fn byte_contents(
            &mut self,
            version: ContentPlaceVersion,
            root: PlaceId,
            path: &[ScalarReadProjection],
        ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
            let subject = self.projected_identity(&semantic_vocabulary::ProjectedClauseInput {
                root,
                path: path.to_vec(),
            })?;
            Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                version,
                root: subject.root,
                path: subject.path,
            })
        }
        fn case_predicate(
            &mut self,
            version: ContentPlaceVersion,
            root: PlaceId,
            path: &[CanonicalStructuralPathSegment],
            case: StructuralCaseId,
        ) -> Result<Proposition, Self::Error> {
            let (root, path) = self.resolve_static_subject(root, path)?;
            Ok(Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::with_version(
                    version, root, path,
                ),
                case,
            })
        }
    }
    let mut bindings = CallbackRelationBindings { scalars, places };
    let mut substituted = Vec::with_capacity(clauses.len());
    for clause in clauses {
        substituted.push(substitute_clause(clause, &mut bindings)?);
    }
    Ok(substituted)
}

mod sufficient_goal;
mod terms;
#[cfg(test)]
mod tests;

pub use sufficient_goal::substitute_sufficient_clause;
pub use terms::substitute_clause_term;
use terms::{bound_mathematical, bound_term, connective};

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
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
) -> Result<Proposition, Error> {
    substitute_clause_with_computation_names(proposition, bindings, &[])
}

/// Substitute a clause after giving exact source computations names at the
/// destination. The caller establishes the correspondence and sorts the pairs
/// by source term. A whole computation can cross even when its operands cannot.
pub fn substitute_clause_with_computation_names<Error: From<&'static str>>(
    proposition: &Proposition,
    bindings: &mut (impl ClauseBindings<Error = Error> + ?Sized),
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
        Proposition::DeclarationIdentity(clause) if clause.is_byte_contents() => {
            let mut mapped = clause.clone();
            for value in &mut mapped.values {
                let semantic_vocabulary::ClauseOperand::ByteContents(contents) = &mut value.operand
                else {
                    return Err(Error::from(
                        "a non-byte-contents operand inside a ByteContents Identity",
                    ));
                };
                if let semantic_vocabulary::ByteContentsClauseValue::Observation {
                    version,
                    root,
                    path,
                } = contents
                {
                    let mut mapped_path = Vec::with_capacity(path.len());
                    for step in path.iter() {
                        mapped_path.push(match step {
                            ScalarReadProjection::Index(index) => ScalarReadProjection::Index(
                                Box::new(bound_term(index, bindings, computation_names)?),
                            ),
                            other => other.clone(),
                        });
                    }
                    *contents = bindings.byte_contents(*version, *root, &mapped_path)?;
                }
            }
            if let Some(equal) = mapped.byte_contents_literal_equality() {
                if equal {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                }
            } else {
                Proposition::DeclarationIdentity(mapped)
            }
        }
        Proposition::DeclarationIdentity(clause) => {
            let mut mapped = clause.clone();
            for value in &mut mapped.values {
                match &mut value.operand {
                    // The input that supplied the whole value supplied each
                    // of its fields, at the same path.
                    semantic_vocabulary::ClauseOperand::Input(subject) => {
                        value.operand = bindings
                            .projected_identity(&subject.clone().into())?
                            .operand();
                    }
                    semantic_vocabulary::ClauseOperand::ProjectedInput(subject) => {
                        let mut mapped = subject.clone();
                        for step in &mut mapped.path {
                            if let ScalarReadProjection::Index(index) = step {
                                **index = bound_term(index, bindings, computation_names)?;
                            }
                        }
                        value.operand = bindings.projected_identity(&mapped)?.operand();
                    }
                    semantic_vocabulary::ClauseOperand::Scalar(term) => {
                        *term = bound_term(term, bindings, computation_names)?
                    }
                    semantic_vocabulary::ClauseOperand::Formal(_) => {
                        return Err(Error::from("a schema formal has no applied value"));
                    }
                    // Arguments name earlier values, each substituted here.
                    semantic_vocabulary::ClauseOperand::Application { .. }
                    | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
                    | semantic_vocabulary::ClauseOperand::Construction { .. }
                    | semantic_vocabulary::ClauseOperand::CaseTest { .. } => {}
                    semantic_vocabulary::ClauseOperand::FloatMeaning(_) => {
                        return Err(Error::from(
                            "a float meaning outside a FloatMeaning Identity",
                        ));
                    }
                    semantic_vocabulary::ClauseOperand::ByteContents(_) => {
                        return Err(Error::from(
                            "a byte-contents operand outside a ByteContents Identity",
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
        Proposition::CpuSupports(feature) => Proposition::CpuSupports(*feature),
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
            bindings.case_predicate(subject.version(), subject.root(), subject.path(), *case)?
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let formed_premise =
                substitute_clause_with_computation_names(premise, bindings, computation_names)?;
            let pushed = bindings.push_implication_premise(&formed_premise);
            let formed_conclusion =
                substitute_clause_with_computation_names(conclusion, bindings, computation_names);
            bindings.pop_implication_premise(pushed);
            Proposition::Implication {
                premise: Box::new(formed_premise),
                conclusion: Box::new(formed_conclusion?),
            }
        }
        Proposition::Conjunction(parts) => connective(parts, bindings, computation_names, true)?,
        Proposition::Disjunction(parts) => connective(parts, bindings, computation_names, false)?,
        _ => {
            return Err(Error::from("clause form outside the scalar subset"));
        }
    })
}
