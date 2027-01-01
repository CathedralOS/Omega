// Builds and canonicalizes contract propositions, crash-route buckets, and formal-to-actual
// clause substitutions shared by lowering and checking.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, CrashCause, PlaceId, Proposition, ScalarReadProjection,
    ScalarTerm, ValueId,
};
use terminal_psi::{CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard};

#[derive(Clone, Copy)]
pub enum RepeatedClauses {
    Refuse,
    Merge,
}

pub fn equal(left: ScalarTerm, right: ScalarTerm) -> Result<Proposition, String> {
    // Reduce closed Boolean equality here so declared predicates match cast checks.
    if let (ScalarTerm::Boolean(left), ScalarTerm::Boolean(right)) = (&left, &right) {
        return Ok(if left == right {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        });
    }
    if left.scalar_type() == right.scalar_type()
        && [&left, &right]
            .into_iter()
            .any(|term| matches!(term, ScalarTerm::DeclarationApplication { .. }))
    {
        use semantic_vocabulary::{ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue};
        fn push_scalar(mut term: ScalarTerm, values: &mut Vec<ClauseValue>) -> Result<u32, String> {
            let carrier = ClauseCarrier::Scalar(term.scalar_type());
            let operand = if let ScalarTerm::DeclarationApplication {
                declaration,
                arguments,
                ..
            } = &mut term
            {
                let declaration = *declaration;
                let arguments = std::mem::take(arguments);
                let mut arg_indices = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    arg_indices.push(push_scalar(argument, values)?);
                }
                ClauseOperand::Application {
                    declaration,
                    arguments: arg_indices,
                }
            } else {
                ClauseOperand::Scalar(term)
            };
            let index = u32::try_from(values.len())
                .map_err(|_| String::from("clause term table overflow"))?;
            values.push(ClauseValue { carrier, operand });
            Ok(index)
        }
        let mut values = Vec::new();
        let left = push_scalar(left, &mut values)?;
        let right = push_scalar(right, &mut values)?;
        return Ok(Proposition::DeclarationIdentity(ClauseIdentity {
            values,
            left,
            right,
        }));
    }

    let key = |term: &ScalarTerm| {
        crate::canonical_scalar_term_order_key(term)
            .map_err(|error| format!("unencodable term: {error}"))
    };
    if key(&left)? <= key(&right)? {
        Ok(Proposition::Equal(left, right))
    } else {
        Ok(Proposition::Equal(right, left))
    }
}

pub fn clauses(
    propositions: Vec<Proposition>,
    repeated: RepeatedClauses,
) -> Result<Vec<Proposition>, String> {
    if propositions.is_empty() {
        return Ok(propositions);
    }
    if propositions.len() == 1 {
        let _ = crate::canonical_proposition_order_key(&propositions[0])
            .map_err(|error| format!("unencodable proposition: {error}"))?;
        return Ok(propositions);
    }
    let mut keyed = Vec::with_capacity(propositions.len());
    for proposition in propositions {
        let key = crate::canonical_proposition_order_key(&proposition)
            .map_err(|error| format!("unencodable proposition: {error}"))?;
        keyed.push((key, proposition));
    }
    keyed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    if matches!(repeated, RepeatedClauses::Refuse) {
        if keyed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("duplicate clause".into());
        }
    } else {
        keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    }
    Ok(keyed
        .into_iter()
        .map(|(_, proposition)| proposition)
        .collect())
}

pub fn conjunction(conjuncts: Vec<Proposition>) -> Result<Proposition, String> {
    if conjuncts.is_empty() {
        return Ok(Proposition::Truth);
    }
    let flat = if conjuncts
        .iter()
        .any(|conjunct| matches!(conjunct, Proposition::Conjunction(_)))
    {
        let mut flat = Vec::with_capacity(conjuncts.len());
        for mut conjunct in conjuncts {
            if let Proposition::Conjunction(inner) = &mut conjunct {
                flat.extend(std::mem::take(inner));
            } else {
                flat.push(conjunct);
            }
        }
        flat
    } else {
        conjuncts
    };
    let mut ordered = clauses(flat, RepeatedClauses::Merge)?;
    Ok(match ordered.len() {
        0 => Proposition::Truth,
        1 => ordered.pop().expect("single conjunct"),
        _ => Proposition::Conjunction(ordered),
    })
}

pub fn disjunction(alternatives: Vec<Proposition>) -> Result<Proposition, String> {
    if alternatives.is_empty() {
        return Ok(Proposition::Falsehood);
    }
    let mut ordered = clauses(alternatives, RepeatedClauses::Merge)?;
    Ok(match ordered.len() {
        0 => Proposition::Falsehood,
        1 => ordered.pop().expect("single alternative"),
        _ => Proposition::Disjunction(ordered),
    })
}

pub fn routes(
    alternatives: impl IntoIterator<Item = (CrashCause, CrashRouteGuard)>,
) -> Vec<CrashRouteBucket> {
    let mut alternatives: Vec<_> = alternatives.into_iter().collect();
    if alternatives.is_empty() {
        return Vec::new();
    }
    if alternatives.len() == 1 {
        let (cause, guard) = alternatives.pop().expect("single route alternative");
        return vec![CrashRouteBucket {
            cause,
            alternatives: vec![guard],
        }];
    }
    alternatives.sort_unstable();
    alternatives.dedup();
    let mut buckets: Vec<CrashRouteBucket> = Vec::new();
    for (cause, guard) in alternatives {
        match buckets.last_mut() {
            Some(bucket) if bucket.cause == cause => {
                // An unconditional `Truth` route subsumes every guarded alternative for the
                // same crash cause, so collapse the bucket to `[Truth]` in either order.
                if bucket.alternatives.first() == Some(&CrashRouteGuard::Truth) {
                    continue;
                }
                if guard == CrashRouteGuard::Truth {
                    bucket.alternatives.clear();
                    bucket.alternatives.push(CrashRouteGuard::Truth);
                } else {
                    bucket.alternatives.push(guard);
                }
            }
            Some(_) | None => buckets.push(CrashRouteBucket {
                cause,
                alternatives: vec![guard],
            }),
        }
    }
    buckets
}

/// Caller storage mapped to a structural parameter: root place plus projected path.
/// Whole arguments (`@items`) have an empty prefix; field (`@pair.items`) and
/// indexed (`@rows[row]`) arguments prepend their path to clause reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormalStorage {
    pub root: PlaceId,
    pub prefix: Vec<ScalarReadProjection>,
    /// True only for whole-storage renamings or readable borrows; copies or
    /// projections can change the layout that bounds observed alignment.
    same_location_view: bool,
}

impl FormalStorage {
    pub fn whole(root: PlaceId) -> Self {
        Self {
            root,
            prefix: Vec::new(),
            same_location_view: true,
        }
    }
}

/// Maps each structural call argument to its caller storage (`None` when the
/// argument has no canonical path; clauses referencing it are then rejected).
pub fn call_storage(
    types: &[terminal_psi::StructuralTypeDeclaration],
    root_type: impl Fn(PlaceId) -> Option<semantic_vocabulary::StructuralTypeId>,
    value_type: impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarType>,
    structural: &[terminal_psi::StructuralArgument],
) -> Vec<Option<FormalStorage>> {
    structural
        .iter()
        .map(|argument| {
            if argument.path.is_empty() {
                return Some(FormalStorage {
                    root: argument.place,
                    prefix: Vec::new(),
                    same_location_view: matches!(
                        argument.access,
                        terminal_psi::reading_borrow_pair_pattern!()
                    ),
                });
            }
            let (prefix, _) = terminal_semantics::canonical_read_projection(
                types.iter(),
                root_type(argument.place)?,
                &argument.path,
                &value_type,
            )?;
            Some(FormalStorage {
                root: argument.place,
                same_location_view: false,
                prefix,
            })
        })
        .collect()
}

/// Substitutes actual arguments into published crash routes without dropping
/// any route. Rejects guards over structural parameters whose actuals have no
/// canonical path (calls_and_outcomes.md, "Call contracts").
pub fn substituted_routes(
    routes: &[CrashRouteBucket],
    actuals: &[ValueId],
    places: &[Option<FormalStorage>],
) -> Result<Vec<CrashRouteBucket>, String> {
    if routes.is_empty() {
        return Ok(Vec::new());
    }
    let total: usize = routes.iter().map(|bucket| bucket.alternatives.len()).sum();
    let mut alternatives = Vec::with_capacity(total);
    for bucket in routes {
        for guard in &bucket.alternatives {
            let guard = match guard {
                CrashRouteGuard::Truth => CrashRouteGuard::Truth,
                CrashRouteGuard::Predicate(predicate) => {
                    CrashRouteGuard::Predicate(CrashPredicateTerm::new(substitute_formals(
                        predicate.proposition(),
                        actuals,
                        places,
                        &mut CallActuals,
                    )?))
                }
            };
            alternatives.push((bucket.cause, guard));
        }
    }
    Ok(self::routes(alternatives))
}

pub fn substitute(proposition: &Proposition, actuals: &[ValueId]) -> Result<Proposition, String> {
    substitute_formals(proposition, actuals, &[], &mut CallActuals)
}

/// Policy for extra sources a restated clause may keep; defaults reject
/// anything the caller cannot trace.
pub trait RestatedSources {
    /// Validates the source of `float_conversion_roundtrip(x, ..)` after renaming.
    fn float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), &'static str> {
        Err("float meaning projection has no actual owner correspondence")
    }

    /// Returns true if the caller can re-check byte predicates on renamed places
    /// (false for call crash continuations).
    fn keeps_byte_predicates(&self) -> bool {
        false
    }
}

/// Call crash-continuation policy: renames parameters and traces nothing else.
struct CallActuals;

impl RestatedSources for CallActuals {}

/// Substitutes scalar and structural parameters together and restores canonical
/// wire order. Shared by crash continuations, loop headers, and record casts.
pub fn substitute_formals(
    proposition: &Proposition,
    actuals: &[ValueId],
    places: &[Option<FormalStorage>],
    sources: &mut impl RestatedSources,
) -> Result<Proposition, String> {
    let substituted = terminal_semantics::substitution::clauses::substitute_clause(
        proposition,
        &mut ScalarFormals {
            values: actuals,
            places,
            sources,
        },
    )
    .map_err(str::to_owned)?;
    canonical_clause(substituted)
}

/// Restores canonical wire order and deduplicates connectives after substitution.
pub fn canonical_clause(mut proposition: Proposition) -> Result<Proposition, String> {
    match &mut proposition {
        Proposition::Equal(left, right) => {
            let left = std::mem::replace(left, ScalarTerm::Boolean(false));
            let right = std::mem::replace(right, ScalarTerm::Boolean(false));
            equal(left, right)
        }
        Proposition::IntegerMathEqual(left, right) => {
            if *left > *right {
                std::mem::swap(left, right);
            }
            Ok(proposition)
        }
        Proposition::Conjunction(parts) => conjunction(
            std::mem::take(parts)
                .into_iter()
                .map(canonical_clause)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Proposition::Disjunction(parts) => disjunction(
            std::mem::take(parts)
                .into_iter()
                .map(canonical_clause)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let premise = std::mem::replace(premise.as_mut(), Proposition::Truth);
            let conclusion = std::mem::replace(conclusion.as_mut(), Proposition::Truth);
            Ok(Proposition::Implication {
                premise: Box::new(canonical_clause(premise)?),
                conclusion: Box::new(canonical_clause(conclusion)?),
            })
        }
        Proposition::IsMere(inner) => {
            let inner = std::mem::replace(inner.as_mut(), Proposition::Truth);
            Ok(Proposition::IsMere(Box::new(canonical_clause(inner)?)))
        }
        Proposition::Squash(inner) => {
            let inner = std::mem::replace(inner.as_mut(), Proposition::Truth);
            Ok(Proposition::Squash(Box::new(canonical_clause(inner)?)))
        }
        Proposition::Boxed(inner) => {
            let inner = std::mem::replace(inner.as_mut(), Proposition::Truth);
            Ok(Proposition::Boxed(Box::new(canonical_clause(inner)?)))
        }
        Proposition::Universal {
            carrier,
            binder,
            body,
        } => {
            let carrier = *carrier;
            let binder = *binder;
            let body = std::mem::replace(body.as_mut(), Proposition::Truth);
            Ok(Proposition::Universal {
                carrier,
                binder,
                body: Box::new(canonical_clause(body)?),
            })
        }
        Proposition::IeeeFloatComparison {
            kind, left, right, ..
        } => {
            if kind.is_symmetric() && *left > *right {
                std::mem::swap(left, right);
            }
            Ok(proposition)
        }
        Proposition::ScalarIeeeFloatComparison {
            kind, left, right, ..
        } => {
            if kind.is_symmetric() && *left > *right {
                std::mem::swap(left, right);
            }
            Ok(proposition)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(_, _)
        | Proposition::LessOrEqual(_, _)
        | Proposition::IntegerMathLessThan(_, _)
        | Proposition::IntegerMathLessOrEqual(_, _)
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => Ok(proposition),
    }
}

struct ScalarFormals<'a, S> {
    values: &'a [ValueId],
    /// Storage for each structural parameter, or `None` if unmappable.
    places: &'a [Option<FormalStorage>],
    sources: &'a mut S,
}

impl<S> ScalarFormals<'_, S> {
    fn place(&self, formal: PlaceId) -> Result<&FormalStorage, &'static str> {
        usize::try_from(formal.get())
            .ok()
            .and_then(|position| position.checked_sub(1))
            .and_then(|position| self.places.get(position))
            .ok_or("clause names storage that is not a structural formal")?
            .as_ref()
            .ok_or("clause names a structural formal whose actual has no canonical path")
    }

    /// Prepends the argument's storage prefix to a structural read path.
    fn read_path(
        &self,
        formal: PlaceId,
        path: &[ScalarReadProjection],
    ) -> Result<(PlaceId, Vec<ScalarReadProjection>), &'static str> {
        let storage = self.place(formal)?;
        let mut restated = Vec::with_capacity(storage.prefix.len() + path.len());
        restated.extend_from_slice(&storage.prefix);
        restated.extend_from_slice(path);
        Ok((storage.root, restated))
    }

    /// Prepends the argument's static prefix; returns `None` if it uses a runtime index.
    fn static_path(
        &self,
        formal: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Option<(PlaceId, Vec<CanonicalStructuralPathSegment>)>, &'static str> {
        let storage = self.place(formal)?;
        if !storage
            .prefix
            .iter()
            .all(|step| matches!(step, ScalarReadProjection::Static(_)))
        {
            return Ok(None);
        }
        let mut restated = Vec::with_capacity(storage.prefix.len() + path.len());
        for step in &storage.prefix {
            if let ScalarReadProjection::Static(segment) = step {
                restated.push(*segment);
            }
        }
        restated.extend_from_slice(path);
        Ok(Some((storage.root, restated)))
    }
}

impl<S: RestatedSources> terminal_semantics::substitution::clauses::ClauseBindings
    for ScalarFormals<'_, S>
{
    type Error = &'static str;

    fn value(
        &mut self,
        formal: ValueId,
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let actual = usize::try_from(formal.get())
            .ok()
            .and_then(|position| position.checked_sub(1))
            .and_then(|position| self.values.get(position))
            .ok_or("clause names a value that is not a formal")?;
        Ok(ScalarTerm::value(*actual, scalar_type))
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err("a restated clause cannot name a prior invocation's storage snapshot");
        }
        let Some((root, path)) = self.static_path(root, path)? else {
            // Below a runtime-indexed element, lower field reads to `StructuralRead`
            // (`rows[row].a`) in a single exact-capacity allocation.
            let storage = self.place(root)?;
            let mut restated = Vec::with_capacity(storage.prefix.len() + path.len());
            restated.extend_from_slice(&storage.prefix);
            restated.extend(path.iter().copied().map(ScalarReadProjection::from));
            return Ok(ScalarTerm::StructuralRead {
                version,
                root: storage.root,
                path: restated,
                scalar_type,
            });
        };
        Ok(match scalar_type {
            semantic_vocabulary::ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            semantic_vocabulary::ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            },
            semantic_vocabulary::ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
            semantic_vocabulary::ScalarType::UnsizedBoolean
            | semantic_vocabulary::ScalarType::Callable(_) => {
                return Err("a non-storable field has no scalar contract term");
            }
        })
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: semantic_vocabulary::PlaceId,
        path: &[ScalarReadProjection],
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err("a restated clause cannot name a prior invocation's storage snapshot");
        }
        // Selectors are already renamed; the checker reads the storage at the call or arrival.
        if matches!(path.last(), Some(ScalarReadProjection::Alignment))
            && !self.place(root)?.same_location_view
        {
            return Err("restated alignment requires the same storage and declared geometry");
        }
        let (root, path) = self.read_path(root, path)?;
        Ok(ScalarTerm::StructuralRead {
            version,
            root,
            path,
            scalar_type,
        })
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.sources.float_meaning_source(source)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        if !self.sources.keeps_byte_predicates() {
            return Err("clause byte predicate has no byte source observation");
        }
        let (root, path) = self
            .static_path(root, path)?
            .ok_or("a byte predicate names storage below an element chosen at run time")?;
        Ok(ScalarTerm::byte_sequence_predicate(predicate, root, path))
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: semantic_vocabulary::PlaceId,
        path: &[ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err("a restated clause cannot name a prior invocation's storage snapshot");
        }
        if !self.sources.keeps_byte_predicates() {
            return Err("clause byte-contents observation has no byte source correspondence");
        }
        let (root, path) = self.read_path(root, path)?;
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version,
            root,
            path,
        })
    }

    /// An identity operand names a formal's value at a path; the actual's
    /// storage supplied that value, so the restated operand reads the same
    /// path beneath the argument's storage (`main.left` over a formal lent
    /// `@pair.main` becomes `pair.main.left`).
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        let (root, path) = self.read_path(subject.root, &subject.path)?;
        Ok(semantic_vocabulary::ProjectedClauseInput { root, path })
    }

    fn extent(
        &mut self,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        let (root, path) = self
            .static_path(root, path)?
            .ok_or("an extent names storage below an element chosen at run time")?;
        Ok(ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        })
    }

    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<terminal_semantics::substitution::clauses::CaseAnswer, Self::Error> {
        Err("clause restatement has no captured structural entry case")
    }

    fn case_predicate(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        let (root, path) = self
            .static_path(root, path)?
            .ok_or("a case test names storage below an element chosen at run time")?;
        Ok(Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::with_version(version, root, path),
            case,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use psi_declaration_encoding::terms::order::validate_canonical_proposition;
    use semantic_vocabulary::ScalarType;

    #[test]
    fn closed_boolean_equality_agrees_before_and_after_formal_substitution() {
        for (right, expected) in [(true, Proposition::Truth), (false, Proposition::Falsehood)] {
            let left = ScalarTerm::Boolean(true);
            let right = ScalarTerm::Boolean(right);
            let original = Proposition::Equal(left.clone(), right.clone());
            assert_eq!(equal(left, right).unwrap(), expected);
            assert_eq!(substitute(&original, &[]).unwrap(), expected);
        }
    }

    #[test]
    fn restating_location_alignment_requires_the_same_storage_view() {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        use terminal_psi::{StructuralAccess, StructuralArgument};
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar = ScalarType::Integer(integer);
        let source = PlaceId::new(1).unwrap();
        let target = PlaceId::new(9).unwrap();
        let clause = Proposition::Equal(
            ScalarTerm::structural_read(source, vec![ScalarReadProjection::Alignment], scalar)
                .unwrap(),
            ScalarTerm::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(8),
            },
        );
        for (access, shares_home) in [
            (StructuralAccess::SharedBorrow, true),
            (StructuralAccess::MutableBorrow, true),
            (StructuralAccess::WriteOnlyBorrow, false),
            (StructuralAccess::Owned, false),
        ] {
            let places = call_storage(
                &[],
                |_| None,
                |_| None,
                &[StructuralArgument {
                    place: target,
                    path: Vec::new().into(),
                    access,
                }],
            );
            let result = substitute_formals(&clause, &[], &places, &mut CallActuals);
            assert_eq!(result.is_ok(), shares_home, "{access:?}: {result:?}");
        }
    }

    /// Restating `x == y -> x == y` with reversed IDs restores canonical wire
    /// order inside implications.
    #[test]
    fn substitution_restores_equality_order_inside_an_implication() {
        let value = |id| {
            ScalarTerm::value(
                ValueId::new(id).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )
        };
        let implication = |left, right| Proposition::Implication {
            premise: Box::new(Proposition::Equal(value(left), value(right))),
            conclusion: Box::new(Proposition::Equal(value(left), value(right))),
        };
        let formal = implication(1, 2);
        validate_canonical_proposition(&formal).unwrap();
        let actuals = [ValueId::new(9).unwrap(), ValueId::new(3).unwrap()];
        let restated = substitute(&formal, &actuals).unwrap();
        validate_canonical_proposition(&restated).unwrap();
        assert_eq!(restated, implication(3, 9));
    }

    /// A projected argument (`@pair.items`) prefixes its field segment (`pair.items[i]`).
    #[test]
    fn a_projected_actual_prefixes_its_static_path() {
        use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), integer_type);
        let index = |id| ScalarReadProjection::Index(Box::new(value(id)));
        let guard = |root, path: Vec<ScalarReadProjection>, selector| {
            Proposition::Equal(
                ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: PlaceId::new(root).unwrap(),
                    path,
                    scalar_type: integer_type,
                },
                value(selector),
            )
        };
        let field = CanonicalStructuralPathSegment::Field(StructuralFieldId::new(2).unwrap());
        let places = [Some(FormalStorage {
            same_location_view: false,
            root: PlaceId::new(5).unwrap(),
            prefix: vec![ScalarReadProjection::Static(field)],
        })];
        let actuals = [ValueId::new(9).unwrap()];
        let formal = guard(1, vec![index(1)], 1);
        let restated = substitute_formals(&formal, &actuals, &places, &mut CallActuals).unwrap();
        assert_eq!(
            restated,
            canonical_clause(guard(
                5,
                vec![ScalarReadProjection::Static(field), index(9)],
                9
            ))
            .unwrap()
        );
        assert!(
            substitute_formals(&formal, &actuals, &[None], &mut CallActuals)
                .unwrap_err()
                .contains("no canonical path")
        );
    }

    /// A runtime-indexed argument (`@rows[row]`) prefixes its selector and turns
    /// nested field reads (`p.a == 0`) into `StructuralRead` (`rows[row].a`).
    #[test]
    fn a_runtime_selected_actual_prefixes_its_selector() {
        use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
        let integer_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), integer_type);
        let index = |id| ScalarReadProjection::Index(Box::new(value(id)));
        let read = |root, path: Vec<ScalarReadProjection>| ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: PlaceId::new(root).unwrap(),
            path,
            scalar_type: integer_type,
        };
        let places = [Some(FormalStorage {
            same_location_view: false,
            root: PlaceId::new(5).unwrap(),
            prefix: vec![index(7)],
        })];
        let actuals = [ValueId::new(9).unwrap()];
        let element = Proposition::Equal(read(1, vec![index(1)]), value(1));
        assert_eq!(
            substitute_formals(&element, &actuals, &places, &mut CallActuals).unwrap(),
            canonical_clause(Proposition::Equal(
                read(5, vec![index(7), index(9)]),
                value(9)
            ))
            .unwrap()
        );
        let field = CanonicalStructuralPathSegment::Field(StructuralFieldId::new(2).unwrap());
        let zero = ScalarTerm::integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            semantic_vocabulary::IntegerValue::Unsigned(0),
        )
        .unwrap();
        let field_guard = Proposition::Equal(
            ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root: PlaceId::new(1).unwrap(),
                path: vec![field],
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            },
            zero.clone(),
        );
        assert_eq!(
            substitute_formals(&field_guard, &actuals, &places, &mut CallActuals).unwrap(),
            canonical_clause(Proposition::Equal(
                read(5, vec![index(7), ScalarReadProjection::Static(field)]),
                zero
            ))
            .unwrap()
        );
    }

    /// A crash ceiling `Identity(main.left, main.right)` over a formal lent
    /// `@pair.main` restates both operands beneath the actual's storage
    /// (`pair.main.left`), and refuses a formal whose actual has no path.
    #[test]
    fn an_identity_operand_reads_beneath_the_actual_storage() {
        use semantic_vocabulary::{
            ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, StructuralCaseSubject,
            StructuralFieldId, StructuralTypeId,
        };
        let field = |id| CanonicalStructuralPathSegment::Field(StructuralFieldId::new(id).unwrap());
        let identity = |root, prefix: &[CanonicalStructuralPathSegment]| {
            let operand = |last| {
                let mut path = prefix.to_vec();
                path.push(field(last));
                ClauseValue {
                    carrier: ClauseCarrier::Structural(StructuralTypeId::new(3).unwrap()),
                    operand: ClauseOperand::Input(StructuralCaseSubject::new(
                        PlaceId::new(root).unwrap(),
                        path,
                    )),
                }
            };
            Proposition::DeclarationIdentity(ClauseIdentity {
                values: vec![operand(1), operand(2)],
                left: 0,
                right: 1,
            })
        };
        let places = [Some(FormalStorage {
            same_location_view: false,
            root: PlaceId::new(5).unwrap(),
            prefix: vec![ScalarReadProjection::Static(field(4))],
        })];
        assert_eq!(
            substitute_formals(&identity(1, &[]), &[], &places, &mut CallActuals).unwrap(),
            identity(5, &[field(4)])
        );
        assert!(
            substitute_formals(&identity(1, &[]), &[], &[None], &mut CallActuals)
                .unwrap_err()
                .contains("no canonical path")
        );
    }

    #[test]
    fn equal_flattens_declaration_applications_for_portable_publication() {
        use semantic_vocabulary::{
            ClauseDeclaration, ClauseOperand, IntegerSign, IntegerType, ScalarType,
        };
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let val = |id| ScalarTerm::value(ValueId::new(id).unwrap(), u64_ty);
        let selected_add = ClauseDeclaration::selected("Canonical", "add", "Canonical::add");
        let selected_mul =
            ClauseDeclaration::selected("Canonical", "multiply", "Canonical::multiply");
        let left_operand = ScalarTerm::DeclarationApplication {
            declaration: selected_mul,
            arguments: vec![
                val(1),
                ScalarTerm::DeclarationApplication {
                    declaration: selected_add,
                    arguments: vec![val(2), val(3)],
                    scalar_type: u64_ty,
                },
            ],
            scalar_type: u64_ty,
        };
        let right_operand = ScalarTerm::DeclarationApplication {
            declaration: selected_add,
            arguments: vec![
                ScalarTerm::DeclarationApplication {
                    declaration: selected_mul,
                    arguments: vec![val(1), val(2)],
                    scalar_type: u64_ty,
                },
                ScalarTerm::DeclarationApplication {
                    declaration: selected_mul,
                    arguments: vec![val(1), val(3)],
                    scalar_type: u64_ty,
                },
            ],
            scalar_type: u64_ty,
        };
        let proposition = equal(left_operand, right_operand).unwrap();
        let Proposition::DeclarationIdentity(identity) = &proposition else {
            panic!("expected DeclarationIdentity, got {proposition:?}");
        };
        assert!(identity.is_portable());
        assert!(identity.values.iter().all(|value| !matches!(
            value.operand,
            ClauseOperand::Scalar(ScalarTerm::DeclarationApplication { .. })
        )));
        let mut writer = crate::Writer::default();
        crate::encode_proposition(&mut writer, &proposition).unwrap();
        let bytes = writer.finish();
        let mut reader = crate::Reader::new(&bytes);
        assert_eq!(crate::decode_proposition(&mut reader).unwrap(), proposition);

        let unportable = equal(
            ScalarTerm::DeclarationApplication {
                declaration: ClauseDeclaration::Source {
                    supplier: None,
                    member: (1, 1),
                },
                arguments: vec![val(1)],
                scalar_type: u64_ty,
            },
            val(1),
        )
        .unwrap();
        let Proposition::DeclarationIdentity(source_identity) = &unportable else {
            panic!("expected DeclarationIdentity, got {unportable:?}");
        };
        assert!(!source_identity.is_portable());
        let mut writer = crate::Writer::default();
        assert!(crate::encode_proposition(&mut writer, &unportable).is_err());
    }

    #[test]
    fn canonical_clause_canonicalizes_nested_modal_universal_and_symmetric_float_propositions() {
        use semantic_vocabulary::{
            IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatStructuralField, IntegerSign,
            IntegerType, PlaceId, ScalarType, StructuralTypeId,
        };
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let v1 = ScalarTerm::value(ValueId::new(1).unwrap(), u64_ty);
        let v2 = ScalarTerm::value(ValueId::new(2).unwrap(), u64_ty);
        assert!(v2 > v1);
        let reversed_eq = Proposition::Equal(v2, v1);

        for wrapped in [
            Proposition::IsMere(Box::new(reversed_eq.clone())),
            Proposition::Squash(Box::new(reversed_eq.clone())),
            Proposition::Boxed(Box::new(reversed_eq.clone())),
            Proposition::Universal {
                carrier: StructuralTypeId::new(1).unwrap(),
                binder: PlaceId::new(1).unwrap(),
                body: Box::new(reversed_eq),
            },
        ] {
            assert!(validate_canonical_proposition(&wrapped).is_err());
            let canonical = canonical_clause(wrapped).unwrap();
            validate_canonical_proposition(&canonical).unwrap();
        }

        let f1 = ScalarTerm::value(ValueId::new(1).unwrap(), f64_ty);
        let f2 = ScalarTerm::value(ValueId::new(2).unwrap(), f64_ty);
        assert!(f2 > f1);
        let reversed_scalar_float = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format: IeeeFloatFormat::Binary64,
            left: f2,
            right: f1,
        };
        assert!(validate_canonical_proposition(&reversed_scalar_float).is_err());
        validate_canonical_proposition(&canonical_clause(reversed_scalar_float).unwrap()).unwrap();

        let field_path = vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
            semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        )];
        let field1 =
            IeeeFloatStructuralField::new(PlaceId::new(1).unwrap(), field_path.clone()).unwrap();
        let field2 = IeeeFloatStructuralField::new(PlaceId::new(2).unwrap(), field_path).unwrap();
        assert!(field2 > field1);
        let reversed_field_float = Proposition::IeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format: IeeeFloatFormat::Binary64,
            left: field2,
            right: field1,
        };
        assert!(validate_canonical_proposition(&reversed_field_float).is_err());
        validate_canonical_proposition(&canonical_clause(reversed_field_float).unwrap()).unwrap();
    }
}
