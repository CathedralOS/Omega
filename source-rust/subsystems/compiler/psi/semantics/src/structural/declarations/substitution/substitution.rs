// Capture-avoiding substitution of scalar values and structural places across
// propositions, scalar/mathematical terms, and content conservation clauses.
// We expose lookup-generic entry points (`SubstitutionLookup`) so callers can
// pass a `FlatIdMap` or small slice without copying into a new
// map. When rebasing structural places, `substitute_scalar_term_places` and
// `substitute_content_term_places` prepend the replacement prefix onto each
// path and re-canonicalize separated `ContentTerm::Separate` terms (refusing
// aliased actuals). `substitute_bound_scalar_term` pre-checks expanded depth
// (`SCALAR_EXPRESSION_DEPTH`) and node count (`SCALAR_EXPRESSION_NODES`) before
// cloning arguments, and marks substituted caller terms as non-rebindable so
// colliding caller/callee `ValueId`s never capture.

// Scope boundary: this file handles structural/value renaming where unbound
// IDs stay untouched (except `substitute_bound_scalar_term`, which requires
// every referenced callee value to bind). Checked, fail-closed clause
// substitution with case-test short-circuiting and storage-boundary
// observations lives in `clauses/`.

#[path = "clauses/clauses.rs"]
pub mod clauses;

use semantic_vocabulary::ScalarReadProjection;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentConservation, ContentStructuralPlace, ContentTerm,
    IntegerMathTerm, PlaceId, Proposition, ScalarTerm, ValueId,
};

pub trait SubstitutionLookup<K, V> {
    fn lookup(&self, key: &K) -> Option<&V>;
}

impl<K: Ord, V> SubstitutionLookup<K, V>
    for crate::descriptors::descriptor_results::FlatIdMap<K, V>
{
    fn lookup(&self, key: &K) -> Option<&V> {
        self.get(key)
    }
}

impl<K: Eq, V> SubstitutionLookup<K, V> for [(K, V)] {
    fn lookup(&self, key: &K) -> Option<&V> {
        self.iter()
            .find_map(|(entry, value)| (entry == key).then_some(value))
    }
}

pub fn substitute_proposition_values(
    proposition: &Proposition,
    substitutions: &(impl SubstitutionLookup<ValueId, ScalarTerm> + ?Sized),
) -> Result<Proposition, &'static str> {
    substitute_proposition_values_with(proposition, &|identity| substitutions.lookup(&identity))
}

pub fn substitute_proposition_values_with<'input>(
    proposition: &Proposition,
    substitutions: &(impl Fn(ValueId) -> Option<&'input ScalarTerm> + ?Sized),
) -> Result<Proposition, &'static str> {
    Ok(match proposition {
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            Proposition::DeclarationIdentity(clause.map_float_sources::<&'static str>(
                |source| Ok(substitute_scalar_term_values_with(source, substitutions)),
            )?)
        }
        Proposition::FloatIntegerConversion(clause) => {
            let mut mapped = clause.clone();
            mapped.source = substitute_scalar_term_values_with(&clause.source, substitutions);
            mapped.result = substitute_scalar_term_values_with(&clause.result, substitutions);
            Proposition::FloatIntegerConversion(mapped)
        }
        Proposition::IeeeFloatIntegerExact { source, target } => {
            Proposition::IeeeFloatIntegerExact {
                source: substitute_scalar_term_values_with(source, substitutions),
                target: *target,
            }
        }
        Proposition::IntegerIeeeFloatExact { source, target } => {
            Proposition::IntegerIeeeFloatExact {
                source: substitute_scalar_term_values_with(source, substitutions),
                target: *target,
            }
        }
        Proposition::Truth => Proposition::Truth,
        Proposition::Falsehood => Proposition::Falsehood,
        Proposition::CpuSupports(feature) => Proposition::CpuSupports(*feature),
        Proposition::Atom(atom) => Proposition::Atom(*atom),
        Proposition::Equal(left, right) => Proposition::Equal(
            substitute_scalar_term_values_with(left, substitutions),
            substitute_scalar_term_values_with(right, substitutions),
        ),
        Proposition::LessThan(left, right) => Proposition::LessThan(
            substitute_scalar_term_values_with(left, substitutions),
            substitute_scalar_term_values_with(right, substitutions),
        ),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(
            substitute_scalar_term_values_with(left, substitutions),
            substitute_scalar_term_values_with(right, substitutions),
        ),
        Proposition::IntegerMathEqual(left, right) => Proposition::IntegerMathEqual(
            substitute_integer_math_term_values(left, substitutions),
            substitute_integer_math_term_values(right, substitutions),
        ),
        Proposition::IntegerMathLessThan(left, right) => Proposition::IntegerMathLessThan(
            substitute_integer_math_term_values(left, substitutions),
            substitute_integer_math_term_values(right, substitutions),
        ),
        Proposition::IntegerMathLessOrEqual(left, right) => Proposition::IntegerMathLessOrEqual(
            substitute_integer_math_term_values(left, substitutions),
            substitute_integer_math_term_values(right, substitutions),
        ),
        Proposition::IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => Proposition::IeeeFloatComparison {
            kind: *kind,
            format: *format,
            left: left.clone(),
            right: right.clone(),
        },
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            let mut left = substitute_scalar_term_values_with(left, substitutions);
            let mut right = substitute_scalar_term_values_with(right, substitutions);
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
        Proposition::DeclarationIdentity(clause) => {
            let mut mapped = clause.clone();
            for value in &mut mapped.values {
                for term in value.operand.scalar_inputs_mut() {
                    *term = substitute_scalar_term_values_with(term, substitutions);
                }
            }
            Proposition::DeclarationIdentity(mapped)
        }
        Proposition::IsMere(inner) => Proposition::IsMere(Box::new(
            substitute_proposition_values_with(inner, substitutions)?,
        )),
        Proposition::Boxed(inner) => Proposition::Boxed(Box::new(
            substitute_proposition_values_with(inner, substitutions)?,
        )),
        Proposition::Squash(inner) => Proposition::Squash(Box::new(
            substitute_proposition_values_with(inner, substitutions)?,
        )),
        Proposition::Universal {
            carrier,
            binder,
            body,
        } => Proposition::Universal {
            carrier: *carrier,
            binder: *binder,
            body: Box::new(substitute_proposition_values_with(body, substitutions)?),
        },
        Proposition::PortWritten { port, byte } => Proposition::PortWritten {
            port: substitute_scalar_term_values_with(port, substitutions),
            byte: substitute_scalar_term_values_with(byte, substitutions),
        },
        Proposition::ModelSpecificWritten { index, value } => Proposition::ModelSpecificWritten {
            index: substitute_scalar_term_values_with(index, substitutions),
            value: substitute_scalar_term_values_with(value, substitutions),
        },
        Proposition::StructuralCaseMembership { subject, case } => {
            Proposition::StructuralCaseMembership {
                subject: subject.clone(),
                case: *case,
            }
        }
        Proposition::Conjunction(conjuncts) => Proposition::Conjunction(
            conjuncts
                .iter()
                .map(|conjunct| substitute_proposition_values_with(conjunct, substitutions))
                .collect::<Result<_, _>>()?,
        ),
        Proposition::Disjunction(disjuncts) => Proposition::Disjunction(
            disjuncts
                .iter()
                .map(|disjunct| substitute_proposition_values_with(disjunct, substitutions))
                .collect::<Result<_, _>>()?,
        ),
        Proposition::Implication {
            premise,
            conclusion,
        } => Proposition::Implication {
            premise: Box::new(substitute_proposition_values_with(premise, substitutions)?),
            conclusion: Box::new(substitute_proposition_values_with(
                conclusion,
                substitutions,
            )?),
        },
        Proposition::ContentConservation(conservation) => {
            Proposition::ContentConservation(conservation.clone())
        }
    })
}

pub fn substitute_proposition_structural_places(
    proposition: &Proposition,
    substitutions: &(
         impl SubstitutionLookup<PlaceId, (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
) -> Result<Proposition, &'static str> {
    substitute_proposition_structural_places_with(proposition, &|identity| {
        substitutions.lookup(&identity)
    })
}

pub fn substitute_proposition_structural_places_with<'input>(
    proposition: &Proposition,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
) -> Result<Proposition, &'static str> {
    substitute_structural_places(proposition, substitutions, &|path| {
        path.iter()
            .map(|step| match step {
                CanonicalStructuralPathSegment::FixedIndex(index) => {
                    Some(semantic_vocabulary::ContentPlaceSegment::FixedIndex(*index))
                }
                _ => None,
            })
            .collect()
    })
}

pub fn substitute_scalar_term_structural_places_with<'input>(
    term: &ScalarTerm,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
) -> ScalarTerm {
    substitute_scalar_term_places(term, substitutions)
}

/// A result membership has its actual carrier and declarations, so field and case
/// IDs can be resolved to the identities retained in a content proposition.
pub(crate) fn substitute_result_place(
    module: &terminal_psi::TerminalModule,
    carrier: semantic_vocabulary::StructuralTypeId,
    proposition: &Proposition,
    formal: PlaceId,
    actual: &(PlaceId, Vec<CanonicalStructuralPathSegment>),
) -> Result<Proposition, &'static str> {
    substitute_structural_places(
        proposition,
        &|id| (id == formal).then_some(actual),
        &|path| {
            let types = &module.types.structural_types;
            let storage = crate::canonical_structural_storage_path(types.iter(), carrier, path)?;
            crate::content_transformations::content_path(
                types.iter(),
                &module.identities,
                carrier,
                &storage,
            )
        },
    )
}

fn substitute_structural_places<'input>(
    proposition: &Proposition,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
    content_prefix: &(
         impl Fn(
        &[CanonicalStructuralPathSegment],
    ) -> Option<Vec<semantic_vocabulary::ContentPlaceSegment>>
         + ?Sized
     ),
) -> Result<Proposition, &'static str> {
    Ok(match proposition {
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            Proposition::DeclarationIdentity(clause.map_float_sources::<&'static str>(
                |source| Ok(substitute_scalar_term_places(source, substitutions)),
            )?)
        }
        Proposition::FloatIntegerConversion(clause) => {
            let mut mapped = clause.clone();
            mapped.source = substitute_scalar_term_places(&clause.source, substitutions);
            mapped.result = substitute_scalar_term_places(&clause.result, substitutions);
            Proposition::FloatIntegerConversion(mapped)
        }
        Proposition::IeeeFloatIntegerExact { source, target } => {
            Proposition::IeeeFloatIntegerExact {
                source: substitute_scalar_term_places(source, substitutions),
                target: *target,
            }
        }
        Proposition::IntegerIeeeFloatExact { source, target } => {
            Proposition::IntegerIeeeFloatExact {
                source: substitute_scalar_term_places(source, substitutions),
                target: *target,
            }
        }
        Proposition::Truth => Proposition::Truth,
        Proposition::Falsehood => Proposition::Falsehood,
        Proposition::CpuSupports(feature) => Proposition::CpuSupports(*feature),
        Proposition::Atom(atom) => Proposition::Atom(*atom),
        Proposition::Equal(left, right) => Proposition::Equal(
            substitute_scalar_term_places(left, substitutions),
            substitute_scalar_term_places(right, substitutions),
        ),
        Proposition::LessThan(left, right) => Proposition::LessThan(
            substitute_scalar_term_places(left, substitutions),
            substitute_scalar_term_places(right, substitutions),
        ),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(
            substitute_scalar_term_places(left, substitutions),
            substitute_scalar_term_places(right, substitutions),
        ),
        Proposition::IntegerMathEqual(left, right) => Proposition::IntegerMathEqual(
            substitute_integer_math_term_places(left, substitutions),
            substitute_integer_math_term_places(right, substitutions),
        ),
        Proposition::IntegerMathLessThan(left, right) => Proposition::IntegerMathLessThan(
            substitute_integer_math_term_places(left, substitutions),
            substitute_integer_math_term_places(right, substitutions),
        ),
        Proposition::IntegerMathLessOrEqual(left, right) => Proposition::IntegerMathLessOrEqual(
            substitute_integer_math_term_places(left, substitutions),
            substitute_integer_math_term_places(right, substitutions),
        ),
        Proposition::IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            let rebase = |field: &semantic_vocabulary::IeeeFloatStructuralField| {
                substitutions(field.root())
                    .map(|(root, prefix)| field.rebase(*root, prefix))
                    .unwrap_or_else(|| field.clone())
            };
            Proposition::IeeeFloatComparison {
                kind: *kind,
                format: *format,
                left: rebase(left),
                right: rebase(right),
            }
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            let mut left = substitute_scalar_term_places(left, substitutions);
            let mut right = substitute_scalar_term_places(right, substitutions);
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
            Proposition::StructuralCaseMembership {
                subject: substitutions(subject.root())
                    .map(|(root, prefix)| subject.rebase(*root, prefix))
                    .unwrap_or_else(|| subject.clone()),
                case: *case,
            }
        }
        Proposition::DeclarationIdentity(clause) => {
            let mut mapped = clause.clone();
            for value in &mut mapped.values {
                match &mut value.operand {
                    semantic_vocabulary::ClauseOperand::Scalar(term) => {
                        *term = substitute_scalar_term_places(term, substitutions)
                    }
                    semantic_vocabulary::ClauseOperand::ProjectedInput(subject) => {
                        for step in &mut subject.path {
                            if let semantic_vocabulary::ScalarReadProjection::Index(index) = step {
                                **index = substitute_scalar_term_places(index, substitutions);
                            }
                        }
                        if let Some((root, prefix)) = substitutions(subject.root) {
                            let mut path: Vec<_> = prefix.iter().copied().map(Into::into).collect();
                            path.append(&mut subject.path);
                            subject.root = *root;
                            subject.path = path;
                        }
                    }
                    semantic_vocabulary::ClauseOperand::Input(subject) => {
                        if let Some((next, prefix)) = substitutions(subject.root()) {
                            let mut path = prefix.to_vec();
                            path.extend_from_slice(subject.path());
                            *subject = semantic_vocabulary::StructuralCaseSubject::new(*next, path);
                        }
                    }
                    semantic_vocabulary::ClauseOperand::ByteContents(contents) => {
                        if let semantic_vocabulary::ByteContentsClauseValue::Observation {
                            root,
                            path,
                            ..
                        } = contents
                        {
                            for step in path.iter_mut() {
                                if let semantic_vocabulary::ScalarReadProjection::Index(index) =
                                    step
                                {
                                    **index = substitute_scalar_term_places(index, substitutions);
                                }
                            }
                            if let Some((next, prefix)) = substitutions(*root) {
                                let mut full_path: Vec<_> =
                                    prefix.iter().copied().map(Into::into).collect();
                                full_path.append(path);
                                *root = *next;
                                *path = full_path;
                            }
                        }
                    }
                    semantic_vocabulary::ClauseOperand::Formal(_)
                    | semantic_vocabulary::ClauseOperand::Application { .. }
                    | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
                    | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
                    | semantic_vocabulary::ClauseOperand::Construction { .. }
                    | semantic_vocabulary::ClauseOperand::CaseTest { .. } => {}
                }
            }
            Proposition::DeclarationIdentity(mapped)
        }
        Proposition::IsMere(inner) => Proposition::IsMere(Box::new(substitute_structural_places(
            inner,
            substitutions,
            content_prefix,
        )?)),
        Proposition::Boxed(inner) => Proposition::Boxed(Box::new(substitute_structural_places(
            inner,
            substitutions,
            content_prefix,
        )?)),
        Proposition::Squash(inner) => Proposition::Squash(Box::new(substitute_structural_places(
            inner,
            substitutions,
            content_prefix,
        )?)),
        Proposition::Universal {
            carrier,
            binder,
            body,
        } => Proposition::Universal {
            carrier: *carrier,
            binder: *binder,
            body: Box::new(substitute_structural_places(
                body,
                substitutions,
                content_prefix,
            )?),
        },
        Proposition::PortWritten { port, byte } => Proposition::PortWritten {
            port: substitute_scalar_term_places(port, substitutions),
            byte: substitute_scalar_term_places(byte, substitutions),
        },
        Proposition::ModelSpecificWritten { index, value } => Proposition::ModelSpecificWritten {
            index: substitute_scalar_term_places(index, substitutions),
            value: substitute_scalar_term_places(value, substitutions),
        },
        Proposition::Conjunction(conjuncts) => Proposition::Conjunction(
            conjuncts
                .iter()
                .map(|conjunct| {
                    substitute_structural_places(conjunct, substitutions, content_prefix)
                })
                .collect::<Result<_, _>>()?,
        ),
        Proposition::Disjunction(disjuncts) => Proposition::Disjunction(
            disjuncts
                .iter()
                .map(|disjunct| {
                    substitute_structural_places(disjunct, substitutions, content_prefix)
                })
                .collect::<Result<_, _>>()?,
        ),
        Proposition::Implication {
            premise,
            conclusion,
        } => Proposition::Implication {
            premise: Box::new(substitute_structural_places(
                premise,
                substitutions,
                content_prefix,
            )?),
            conclusion: Box::new(substitute_structural_places(
                conclusion,
                substitutions,
                content_prefix,
            )?),
        },
        Proposition::ContentConservation(conservation) => {
            Proposition::ContentConservation(ContentConservation::new(
                conservation.algebra().clone(),
                substitute_content_term_places(conservation.left(), substitutions, content_prefix)?,
                substitute_content_term_places(
                    conservation.right(),
                    substitutions,
                    content_prefix,
                )?,
            ))
        }
    })
}

fn substitute_integer_math_term_values<'input>(
    term: &IntegerMathTerm,
    substitutions: &(impl Fn(ValueId) -> Option<&'input ScalarTerm> + ?Sized),
) -> IntegerMathTerm {
    match term {
        IntegerMathTerm::Embed(scalar) => {
            IntegerMathTerm::embed(substitute_scalar_term_values_with(scalar, substitutions))
                .unwrap_or_else(|| term.clone())
        }
        IntegerMathTerm::MathValue { source_type, value } => substitutions(*value)
            .and_then(|replacement| {
                (replacement.scalar_type().as_integer() == Some(*source_type))
                    .then(|| IntegerMathTerm::embed(replacement.clone()))
                    .flatten()
            })
            .unwrap_or_else(|| term.clone()),
        IntegerMathTerm::IntegerLiteral(_) => term.clone(),
        IntegerMathTerm::Add(left, right) => IntegerMathTerm::Add(
            Box::new(substitute_integer_math_term_values(left, substitutions)),
            Box::new(substitute_integer_math_term_values(right, substitutions)),
        ),
        IntegerMathTerm::Subtract(left, right) => IntegerMathTerm::Subtract(
            Box::new(substitute_integer_math_term_values(left, substitutions)),
            Box::new(substitute_integer_math_term_values(right, substitutions)),
        ),
        IntegerMathTerm::Multiply(left, right) => IntegerMathTerm::Multiply(
            Box::new(substitute_integer_math_term_values(left, substitutions)),
            Box::new(substitute_integer_math_term_values(right, substitutions)),
        ),
        IntegerMathTerm::ShiftLeft { value, count } => IntegerMathTerm::ShiftLeft {
            value: Box::new(substitute_integer_math_term_values(value, substitutions)),
            count: Box::new(substitute_integer_math_term_values(count, substitutions)),
        },
        IntegerMathTerm::Quotient(left, right) => IntegerMathTerm::Quotient(
            Box::new(substitute_integer_math_term_values(left, substitutions)),
            Box::new(substitute_integer_math_term_values(right, substitutions)),
        ),
        IntegerMathTerm::Remainder(left, right) => IntegerMathTerm::Remainder(
            Box::new(substitute_integer_math_term_values(left, substitutions)),
            Box::new(substitute_integer_math_term_values(right, substitutions)),
        ),
    }
}

fn substitute_integer_math_term_places<'input>(
    term: &IntegerMathTerm,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
) -> IntegerMathTerm {
    match term {
        IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => {
            return term.clone();
        }
        IntegerMathTerm::Embed(scalar) => {
            return IntegerMathTerm::Embed(Box::new(substitute_scalar_term_places(
                scalar,
                substitutions,
            )));
        }
        IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => {}
    }
    let mut term = term.clone();
    let mut pending = vec![&mut term];
    while let Some(term) = pending.pop() {
        if let IntegerMathTerm::Embed(scalar) = term {
            **scalar = substitute_scalar_term_places(scalar, substitutions);
        } else {
            term.append_operands_mut(&mut pending);
        }
    }
    term
}

fn substitute_scalar_term_places<'input>(
    term: &ScalarTerm,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
) -> ScalarTerm {
    let mut term = term.clone();
    fn substitute<'input>(
        term: &mut ScalarTerm,
        substitutions: &(
             impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
         ),
    ) {
        match term {
            ScalarTerm::StructuralRead { root, path, .. } => {
                if let Some((replacement, prefix)) = substitutions(*root) {
                    *root = *replacement;
                    if !prefix.is_empty() {
                        let mut rebased = Vec::with_capacity(prefix.len() + path.len());
                        rebased.extend(prefix.iter().copied().map(ScalarReadProjection::from));
                        rebased.append(path);
                        *path = rebased;
                    }
                }
                for projection in path {
                    if let ScalarReadProjection::Index(index) = projection {
                        substitute(index, substitutions);
                    }
                }
            }
            semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, path, ..) => {
                if let Some((replacement, prefix)) = substitutions(*root) {
                    *root = *replacement;
                    if !prefix.is_empty() {
                        let mut rebased = Vec::with_capacity(prefix.len() + path.len());
                        rebased.extend(prefix);
                        rebased.append(path);
                        *path = rebased;
                    }
                }
            }
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                substitute(operand, substitutions)
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                substitute(left, substitutions);
                substitute(right, substitutions);
            }
            ScalarTerm::Value { .. }
            | ScalarTerm::Boolean(_)
            | semantic_vocabulary::scalar_integer_literal!()
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Application { .. } => {}
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    substitute(argument, substitutions);
                }
            }
        }
    }
    substitute(&mut term, substitutions);
    term
}

fn substitute_content_term_places<'input>(
    term: &ContentTerm,
    substitutions: &(
         impl Fn(PlaceId) -> Option<&'input (PlaceId, Vec<CanonicalStructuralPathSegment>)> + ?Sized
     ),
    content_prefix: &(
         impl Fn(
        &[CanonicalStructuralPathSegment],
    ) -> Option<Vec<semantic_vocabulary::ContentPlaceSegment>>
         + ?Sized
     ),
) -> Result<ContentTerm, &'static str> {
    match term {
        ContentTerm::Projection {
            projection,
            subject,
        } => {
            let Some((root, prefix)) = substitutions(subject.root) else {
                return Ok(term.clone());
            };
            let mut segments = if prefix.is_empty() {
                Vec::new()
            } else {
                content_prefix(prefix)
                    .ok_or("content substitution cannot resolve the actual structural path")?
            };
            segments.extend_from_slice(&subject.segments);
            Ok(ContentTerm::Projection {
                projection: *projection,
                subject: ContentStructuralPlace {
                    version: subject.version,
                    root: *root,
                    segments,
                },
            })
        }
        ContentTerm::Separate(terms) => {
            let terms = terms
                .iter()
                .map(|term| substitute_content_term_places(term, substitutions, content_prefix))
                .collect::<Result<Vec<_>, _>>()?;
            ContentTerm::separate(terms)
                .map_err(|_| "content substitution repeats a separated projection")
        }
    }
}

pub(crate) const SCALAR_EXPRESSION_DEPTH: usize = 64;
pub(crate) const SCALAR_EXPRESSION_NODES: usize = 4096;

/// Substitutes arguments sorted by value ID. Each referenced value needs a
/// matching type, and the expanded expression must fit the scalar term limits.
pub fn substitute_bound_scalar_term(
    term: &ScalarTerm,
    arguments: &[(ValueId, ScalarTerm)],
) -> Option<ScalarTerm> {
    match term {
        semantic_vocabulary::scalar_term_predicate_quint_pattern!(..)
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Application { .. } => return Some(term.clone()),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::Value { .. }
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
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::IeeeFloatBits { .. } => {}
    }
    let argument = |id| {
        let position = arguments
            .binary_search_by_key(&id, |(value, _)| *value)
            .ok()?;
        Some(&arguments[position].1)
    };
    // Bound composition before cloning an argument at every occurrence.
    // Arguments belong to the caller, so their own ValueIds are not bound
    // again, even when they have the same number as a callee ValueId.
    let mut remaining = SCALAR_EXPRESSION_NODES;
    let mut pending = vec![(term, true, 0)];
    while let Some((mut term, mut bind, depth)) = pending.pop() {
        if depth > SCALAR_EXPRESSION_DEPTH {
            return None;
        }
        remaining = remaining.checked_sub(1)?;
        if let ScalarTerm::Value { id, scalar_type } = term
            && bind
        {
            term = argument(*id)?;
            if term.scalar_type() != *scalar_type {
                return None;
            }
            bind = false;
        }
        pending.extend(
            term.operands()
                .into_iter()
                .map(|term| (term, bind, depth + 1)),
        );
    }
    Some(substitute_scalar_term_values_with(term, &argument))
}

pub(crate) fn substitute_scalar_term_values(
    term: &ScalarTerm,
    substitutions: &(impl SubstitutionLookup<ValueId, ScalarTerm> + ?Sized),
) -> ScalarTerm {
    substitute_scalar_term_values_with(term, &|identity| substitutions.lookup(&identity))
}

pub(crate) fn substitute_scalar_term_values_with<'input>(
    term: &ScalarTerm,
    substitutions: &(impl Fn(ValueId) -> Option<&'input ScalarTerm> + ?Sized),
) -> ScalarTerm {
    let recurse = |term: &ScalarTerm| substitute_scalar_term_values_with(term, substitutions);
    macro_rules! typed_binary_body {
        ($variant:ident, $scalar_type:ident, $left:ident, $right:ident) => {
            ScalarTerm::$variant {
                scalar_type: *$scalar_type,
                left: Box::new(recurse($left)),
                right: Box::new(recurse($right)),
            }
        };
    }
    macro_rules! typed_unary_body {
        ($variant:ident, $scalar_type:ident, $operand:ident) => {
            ScalarTerm::$variant {
                scalar_type: *$scalar_type,
                operand: Box::new(recurse($operand)),
            }
        };
    }
    macro_rules! shift_body {
        ($variant:ident, $value_type:ident, $count_type:ident, $value:ident, $count:ident) => {
            ScalarTerm::$variant {
                value_type: *$value_type,
                count_type: *$count_type,
                value: Box::new(recurse($value)),
                count: Box::new(recurse($count)),
            }
        };
    }
    macro_rules! cast_body {
        ($variant:ident, $source_type:ident, $target_type:ident, $operand:ident) => {
            ScalarTerm::$variant {
                source_type: *$source_type,
                target_type: *$target_type,
                operand: Box::new(recurse($operand)),
            }
        };
    }
    match term {
        ScalarTerm::Value { id, .. } => substitutions(*id).cloned().unwrap_or_else(|| term.clone()),
        ScalarTerm::StructuralRead {
            version,
            root,
            path,
            scalar_type,
        } => ScalarTerm::StructuralRead {
            version: *version,
            root: *root,
            path: path
                .iter()
                .map(|projection| match projection {
                    ScalarReadProjection::Referent => ScalarReadProjection::Referent,
                    ScalarReadProjection::Extent => ScalarReadProjection::Extent,
                    ScalarReadProjection::Alignment => ScalarReadProjection::Alignment,
                    ScalarReadProjection::Static(segment) => ScalarReadProjection::Static(*segment),
                    ScalarReadProjection::Index(index) => {
                        ScalarReadProjection::Index(Box::new(recurse(index)))
                    }
                })
                .collect(),
            scalar_type: *scalar_type,
        },
        semantic_vocabulary::scalar_term_predicate_quint_pattern!(..)
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Application { .. } => term.clone(),
        ScalarTerm::DeclarationApplication {
            declaration,
            arguments,
            scalar_type,
        } => ScalarTerm::DeclarationApplication {
            declaration: *declaration,
            arguments: arguments.iter().map(recurse).collect(),
            scalar_type: *scalar_type,
        },
        ScalarTerm::BooleanNot { operand } => ScalarTerm::BooleanNot {
            operand: Box::new(recurse(operand)),
        },
        ScalarTerm::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => typed_unary_body!(IntegerBitwiseNot, scalar_type, operand),
        ScalarTerm::IeeeFloatBits { format, operand } => ScalarTerm::IeeeFloatBits {
            format: *format,
            operand: Box::new(recurse(operand)),
        },
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            operand,
        } => cast_body!(IntegerWiden, source_type, target_type, operand),
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => cast_body!(IntegerExactCast, source_type, target_type, operand),
        ScalarTerm::BooleanEqual { left, right } => ScalarTerm::BooleanEqual {
            left: Box::new(recurse(left)),
            right: Box::new(recurse(right)),
        },
        ScalarTerm::IntegerEqual {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerEqual, scalar_type, left, right),
        ScalarTerm::IntegerLessThan {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerLessThan, scalar_type, left, right),
        ScalarTerm::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerLessOrEqual, scalar_type, left, right),
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerBitwiseAnd, scalar_type, left, right),
        ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerBitwiseOr, scalar_type, left, right),
        ScalarTerm::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(IntegerBitwiseXor, scalar_type, left, right),
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => shift_body!(
            WrappingIntegerShiftLeft,
            value_type,
            count_type,
            value,
            count
        ),
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => shift_body!(
            WrappingIntegerShiftRight,
            value_type,
            count_type,
            value,
            count
        ),
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => shift_body!(ExactIntegerShiftRight, value_type, count_type, value, count),
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => shift_body!(ExactIntegerShiftLeft, value_type, count_type, value, count),
        ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(ExactIntegerAdd, scalar_type, left, right),
        ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(ExactIntegerSubtract, scalar_type, left, right),
        ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(ExactIntegerMultiply, scalar_type, left, right),
        ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(ExactIntegerDivide, scalar_type, left, right),
        ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(ExactIntegerRemainder, scalar_type, left, right),
        ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(WrappingIntegerDivide, scalar_type, left, right),
        ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(WrappingIntegerRemainder, scalar_type, left, right),
        ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(SaturatingIntegerDivide, scalar_type, left, right),
        ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(SaturatingIntegerRemainder, scalar_type, left, right),
        ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(WrappingIntegerAdd, scalar_type, left, right),
        ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(SaturatingIntegerAdd, scalar_type, left, right),
        ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(WrappingIntegerSubtract, scalar_type, left, right),
        ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(SaturatingIntegerSubtract, scalar_type, left, right),
        ScalarTerm::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(WrappingIntegerMultiply, scalar_type, left, right),
        ScalarTerm::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => typed_binary_body!(SaturatingIntegerMultiply, scalar_type, left, right),
    }
}

#[cfg(test)]
mod content_tests;
