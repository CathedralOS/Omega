// Abstraction of bounded proofs and implication types over scalar subjects, data subjects, carrier bounds, and closed hypotheses.

use super::{
    BoundedDenotation, BoundedDenotationError, Budget, DataSubject, Denotation, Elaboration,
    ProofNode, Proposition, PropositionContext, ScalarTerm, ScalarType, Term, ValueId,
};
use mathematical_kernel::{
    Declaration, DeclarationKind, MathematicalJudgmentType, ProofEvidenceAbstractionError,
    StrictAndAbstractError, StrictProofEvidenceError, TermArena, TermHandle,
    abstract_judgment_type, strict_and_abstract_proof_evidence,
};

pub struct BoundedImplicationType {
    pub arena: TermArena,
    pub signature: Vec<Declaration>,
    pub ty: TermHandle,
}

pub struct BoundedTheorem {
    pub denotation: BoundedDenotation,
    pub retained_declarations: Vec<Option<u32>>, // Maps each source signature slot to its surviving slot after input abstraction.
    pub subjects: Vec<(ValueId, ScalarType)>,
}

#[derive(Debug)]
pub enum BoundedTheoremError {
    Denotation(BoundedDenotationError),
    Strict(StrictProofEvidenceError),
    Abstraction(ProofEvidenceAbstractionError),
    DuplicateSubject(ValueId),
    UnsupportedSubject(ScalarType),
    UnboundSubject,
    /// A hypothesis's type is not closed over its own declarations.
    OpenHypothesis,
}

crate::debug_display!(BoundedTheoremError);
impl std::error::Error for BoundedTheoremError {}

impl From<BoundedDenotationError> for BoundedTheoremError {
    fn from(error: BoundedDenotationError) -> Self {
        Self::Denotation(error)
    }
}

fn subject_context(
    subjects: &[(ValueId, ScalarType)],
    data_subjects: &[DataSubject],
) -> Result<PropositionContext, BoundedTheoremError> {
    match subjects {
        [] | [_] => {}
        [(first, _), (second, _)] => {
            if first == second {
                return Err(BoundedTheoremError::DuplicateSubject(*first));
            }
        }
        _ => {
            if !subjects.windows(2).all(|pair| pair[0].0 < pair[1].0) {
                let mut ordered: Vec<ValueId> = subjects.iter().map(|&(value, _)| value).collect();
                ordered.sort_unstable();
                if let Some(pair) = ordered.windows(2).find(|pair| pair[0] == pair[1]) {
                    return Err(BoundedTheoremError::DuplicateSubject(pair[0]));
                }
            }
        }
    }
    let places = data_subjects.iter().zip(0..).map(|(subject, position)| {
        (
            subject.place,
            semantic_vocabulary::StructuralPlaceKind::Parameter { position },
        )
    });
    PropositionContext::from_value_types_and_places(subjects.iter().copied(), places).map_err(
        |error| {
            BoundedDenotationError::ProofEvidence(super::ProofError::MalformedProposition(error))
                .into()
        },
    )
}

fn prepare_subjects(
    denotation: &mut Denotation,
    subjects: &[(ValueId, ScalarType)],
) -> Result<(Vec<u32>, Vec<u32>), BoundedTheoremError> {
    let mut selected = Vec::with_capacity(subjects.len());
    let mut carrier_bounds = Vec::with_capacity(subjects.len());
    for (value, scalar_type) in subjects {
        let subject = ScalarTerm::value(*value, *scalar_type);
        let term = match scalar_type {
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => {
                denotation.scalar_term(&subject)?
            }
            ScalarType::Integer(_) => denotation.fixed_scalar_term(&subject)?,
            ScalarType::Callable(_) => {
                return Err(BoundedTheoremError::UnsupportedSubject(*scalar_type));
            }
        };
        let Term::Constant { declaration, .. } = denotation.arena.get(term) else {
            return Err(BoundedTheoremError::UnboundSubject);
        };
        selected.push(declaration);
        if let ScalarType::Integer(integer) = scalar_type {
            bind_carrier_bounds(
                denotation,
                &subject,
                *integer,
                &mut selected,
                &mut carrier_bounds,
            )?;
        }
    }
    Ok((selected, carrier_bounds))
}

/// Bind only endpoints implied by the operand's original type. A plain
/// unsigned integer and an address both supply a zero lower bound.
fn bind_carrier_bounds(
    denotation: &mut Denotation,
    subject: &ScalarTerm,
    integer: semantic_vocabulary::IntegerType,
    selected: &mut Vec<u32>,
    carrier_bounds: &mut Vec<u32>,
) -> Result<(), BoundedTheoremError> {
    for lower in [true, false] {
        let endpoint = if lower {
            integer.minimum_value()
        } else {
            integer.maximum_value()
        };
        if endpoint.is_none() || (!lower && integer.is_address()) {
            continue;
        }
        let (_, evidence) = denotation.carrier_bound(subject, lower, &integer)?;
        let Term::Constant { declaration, .. } = denotation.arena.get(evidence) else {
            return Err(BoundedTheoremError::UnboundSubject);
        };
        selected.push(declaration);
        carrier_bounds.push(declaration);
    }
    Ok(())
}

/// Each sum input, then the carrier bounds of each of its numeric integer
/// payloads, in declared case and field order. A payload read denotes the
/// carrier's zero outside its case, so each bound holds of every value.
fn prepare_data_subjects(
    denotation: &mut Denotation,
    data_subjects: &[DataSubject],
    data_inputs: &[u32],
    selected: &mut Vec<u32>,
    carrier_bounds: &mut Vec<u32>,
) -> Result<(), BoundedTheoremError> {
    use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarReadProjection};
    if data_subjects.is_empty() {
        return Ok(());
    }
    selected.reserve(data_inputs.len());
    for (subject, &input) in data_subjects.iter().zip(data_inputs) {
        selected.push(input);
        for (case, fields) in &subject.shape.cases {
            for &(field, shape) in fields {
                let super::DataFieldShape::Scalar(ScalarType::Integer(integer)) = shape else {
                    continue;
                };
                if integer.is_address() {
                    continue;
                }
                let read = ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: subject.place,
                    path: vec![
                        ScalarReadProjection::Static(CanonicalStructuralPathSegment::Case(*case)),
                        ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(field)),
                    ],
                    scalar_type: ScalarType::Integer(integer),
                };
                bind_carrier_bounds(denotation, &read, integer, selected, carrier_bounds)?;
            }
        }
    }
    Ok(())
}

/// Append each closed hypothesis type, with the declarations it names, to the
/// end of `declarations`, and return its type in `arena`. Each hypothesis's
/// declarations name only each other, so they keep their meaning as a block.
/// Both the expected type and a proof of it append them at the same point,
/// right after their subjects, so both name the same declarations.
fn append_hypotheses(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    hypotheses: &[BoundedImplicationType],
) -> Result<Vec<TermHandle>, BoundedTheoremError> {
    if hypotheses.is_empty() {
        return Ok(Vec::new());
    }
    let mut types = Vec::with_capacity(hypotheses.len());
    let mut pending = Vec::new();
    let mut children_buf = Vec::new();
    for hypothesis in hypotheses {
        let offset =
            u32::try_from(declarations.len()).map_err(|_| BoundedTheoremError::OpenHypothesis)?;
        let signature_length = u32::try_from(hypothesis.signature.len())
            .map_err(|_| BoundedTheoremError::OpenHypothesis)?;
        offset
            .checked_add(signature_length)
            .ok_or(BoundedTheoremError::OpenHypothesis)?;
        declarations.reserve(hypothesis.signature.len());
        // Each source slot's copy, indexed by the slot.
        let mut copied = vec![None; hypothesis.arena.len() + 1];
        for declaration in &hypothesis.signature {
            let ty = copy_term(
                &hypothesis.arena,
                declaration.ty,
                arena,
                offset,
                signature_length,
                &mut copied,
                &mut pending,
                &mut children_buf,
            )?;
            let body = declaration
                .body
                .map(|body| {
                    copy_term(
                        &hypothesis.arena,
                        body,
                        arena,
                        offset,
                        signature_length,
                        &mut copied,
                        &mut pending,
                        &mut children_buf,
                    )
                })
                .transpose()?;
            let kind = match declaration.kind {
                DeclarationKind::Ordinary => DeclarationKind::Ordinary,
                DeclarationKind::Inductive {
                    num_mutual,
                    mutual_index,
                    num_params,
                    num_constructors,
                } => DeclarationKind::Inductive {
                    num_mutual,
                    mutual_index,
                    num_params,
                    num_constructors,
                },
                DeclarationKind::Constructor {
                    inductive,
                    constructor_index,
                } => DeclarationKind::Constructor {
                    inductive: inductive
                        .checked_add(offset)
                        .ok_or(BoundedTheoremError::OpenHypothesis)?,
                    constructor_index,
                },
                DeclarationKind::Recursor { inductive } => DeclarationKind::Recursor {
                    inductive: inductive
                        .checked_add(offset)
                        .ok_or(BoundedTheoremError::OpenHypothesis)?,
                },
            };
            declarations.push(Declaration {
                level_arity: declaration.level_arity,
                ty,
                body,
                kind,
            });
        }
        types.push(copy_term(
            &hypothesis.arena,
            hypothesis.ty,
            arena,
            offset,
            signature_length,
            &mut copied,
            &mut pending,
            &mut children_buf,
        )?);
    }
    Ok(types)
}

/// The same term in another arena, each constant moved `offset` places later.
/// Every copied constant must belong to `[0, sig_len)` so the hypothesis stays
/// closed over its own declaration block.
fn copy_term(
    source: &TermArena,
    root: TermHandle,
    target: &mut TermArena,
    offset: u32,
    signature_length: u32,
    copied: &mut [Option<TermHandle>],
    pending: &mut Vec<(TermHandle, bool)>,
    children_buf: &mut Vec<TermHandle>,
) -> Result<TermHandle, BoundedTheoremError> {
    let slot = |handle: TermHandle| handle.arena_index() as usize;
    pending.clear();
    pending.push((root, false));
    while let Some((handle, finished)) = pending.pop() {
        if copied
            .get(slot(handle))
            .ok_or(BoundedTheoremError::OpenHypothesis)?
            .is_some()
        {
            continue;
        }
        let node = source.get(handle);
        if !finished {
            pending.push((handle, true));
            pending.extend(node.children().map(|child| (child, false)));
            continue;
        }
        let node = match node {
            Term::Constant {
                declaration,
                levels,
            } => {
                if declaration >= signature_length {
                    return Err(BoundedTheoremError::OpenHypothesis);
                }
                Term::Constant {
                    declaration: declaration
                        .checked_add(offset)
                        .ok_or(BoundedTheoremError::OpenHypothesis)?,
                    levels,
                }
            }
            Term::Dummy => return Err(BoundedTheoremError::OpenHypothesis),
            other @ Term::Variable(_)
            | other @ Term::Sort(_)
            | other @ Term::Pi { .. }
            | other @ Term::Lambda { .. }
            | other @ Term::Apply { .. }
            | other @ Term::Sigma { .. }
            | other @ Term::Pair { .. }
            | other @ Term::Fst { .. }
            | other @ Term::Snd { .. }
            | other @ Term::Two
            | other @ Term::TwoZero
            | other @ Term::TwoOne
            | other @ Term::CaseTwo { .. }
            | other @ Term::Id { .. }
            | other @ Term::Refl { .. }
            | other @ Term::IdEliminate { .. }
            | other @ Term::Empty
            | other @ Term::EmptyEliminate { .. }
            | other @ Term::Squash { .. }
            | other @ Term::SquashIntro { .. }
            | other @ Term::SquashEliminate { .. }
            | other @ Term::Box { .. }
            | other @ Term::BoxIntro { .. }
            | other @ Term::BoxEliminate { .. } => {
                children_buf.clear();
                for child in other.children() {
                    children_buf
                        .push(copied[slot(child)].ok_or(BoundedTheoremError::OpenHypothesis)?);
                }
                other.rebuilt(children_buf)
            }
        };
        copied[slot(handle)] = Some(target.insert(node));
    }
    copied[slot(root)].ok_or(BoundedTheoremError::OpenHypothesis)
}

/// Form the complete expected implication independently of a supplied proof.
/// Even an uninhabited conclusion has a type; accepting its evidence remains
/// the proof evidence checker's separate job.
///
/// Each of `hypotheses` is a closed implication the theorem receives before
/// its premises, such as the proof `Inner` given to a contract declared as
/// `machine<Inner: NonzeroIsPositive>(n: u8)`. The type is then
/// `Π subjects. Π hypotheses. Π premises. conclusion`.
///
/// Each of `data_subjects` is a sum input, bound after the scalar subjects as
/// one value of its sum's inductive declaration. The declaration is in the
/// type's signature, so two contracts over different sums never share a type.
pub fn denote_bounded_implication_type(
    subjects: &[(ValueId, ScalarType)],
    data_subjects: &[DataSubject],
    hypotheses: &[BoundedImplicationType],
    premises: &[Proposition],
    conclusion: &Proposition,
    budget: &mut Budget,
) -> Result<BoundedImplicationType, BoundedTheoremError> {
    let context = subject_context(subjects, data_subjects)?;
    for proposition in premises.iter().chain(std::iter::once(conclusion)) {
        context.validate(proposition).map_err(|error| {
            BoundedDenotationError::ProofEvidence(super::ProofError::MalformedProposition(error))
        })?;
    }
    let mut denotation = Denotation::new();
    // Each sum is declared before any clause reads it.
    let data_inputs = data_subjects
        .iter()
        .map(|subject| denotation.declare_data_subject(subject))
        .collect::<Result<Vec<_>, _>>()?;
    let mut bindings = Vec::with_capacity(premises.len());
    for premise in premises {
        let ty = denotation.denote(premise)?;
        bindings.push(denotation.arena.insert(Term::Squash { ty }));
    }
    let ty = denotation.denote(conclusion)?;
    let ty = denotation.arena.insert(Term::Squash { ty });
    let (mut selected, mut carrier_bounds) = prepare_subjects(&mut denotation, subjects)?;
    prepare_data_subjects(
        &mut denotation,
        data_subjects,
        &data_inputs,
        &mut selected,
        &mut carrier_bounds,
    )?;
    let context = if hypotheses.is_empty() {
        bindings
    } else {
        let mut context = append_hypotheses(
            &mut denotation.arena,
            denotation.declarations.materialize_mut(),
            hypotheses,
        )?;
        context.extend(bindings);
        context
    };
    let abstracted = abstract_judgment_type(
        &mut denotation.arena,
        MathematicalJudgmentType {
            signature: denotation.declarations.materialize_mut(),
            level_arity: 0,
            context: &context,
            ty,
        },
        &selected,
        budget,
    )
    .map_err(BoundedTheoremError::Abstraction)?;
    Ok(BoundedImplicationType {
        arena: denotation.arena,
        signature: abstracted.signature,
        ty: abstracted.ty,
    })
}

/// The supplied subject order is the theorem's complete input telescope.
/// Every premise remains explicit, including premises unused by this proof.
/// This operation checks evidence; it neither searches for a missing proof nor
/// grants any retained signature assumption to the eventual receiver.
///
/// `data_subjects` and `hypotheses` are bound as in
/// `denote_bounded_implication_type`. The proof
/// does not use them: it establishes the conclusion from the premises alone.
pub fn verify_bounded_theorem(
    subjects: &[(ValueId, ScalarType)],
    data_subjects: &[DataSubject],
    hypotheses: &[BoundedImplicationType],
    goal: &Proposition,
    assumptions: &[Proposition],
    semantic_axioms: &[Proposition],
    proof: &ProofNode,
    budget: &mut Budget,
) -> Result<BoundedTheorem, BoundedTheoremError> {
    let context = subject_context(subjects, data_subjects)?;
    // Each sum is declared before any clause reads it, as in the type.
    let mut denotation = Denotation::new();
    let data_inputs = data_subjects
        .iter()
        .map(|subject| denotation.declare_data_subject(subject))
        .collect::<Result<Vec<_>, _>>()?;
    let mut elaboration = Elaboration::new(
        denotation,
        &context,
        goal,
        assumptions,
        semantic_axioms,
        &[],
        false,
    )?;
    let (mut selected, mut carrier_bounds) =
        prepare_subjects(&mut elaboration.denotation, subjects)?;
    prepare_data_subjects(
        &mut elaboration.denotation,
        data_subjects,
        &data_inputs,
        &mut selected,
        &mut carrier_bounds,
    )?;
    let hypotheses = append_hypotheses(
        &mut elaboration.denotation.arena,
        elaboration.denotation.declarations.materialize_mut(),
        hypotheses,
    )?;
    let term = elaboration.theorem_node(proof, &selected, budget)?;
    if proof.conclusion != *goal {
        return Err(BoundedDenotationError::ProofEvidence(
            super::ProofError::ProofEvidenceConclusionMismatch(crate::StatementMismatch::between(
                goal,
                &proof.conclusion,
            )),
        )
        .into());
    }
    // These exact carrier proofs become input binders below. When the
    // primitive checker already cited their type, reuse that proof as a
    // definition instead of leaving a second, unbound assumption.
    for bound in carrier_bounds {
        let denotation = &mut elaboration.denotation;
        let value_type = denotation.declarations[bound as usize].ty;
        let Some(decision) = denotation.decisions.get(&value_type).copied() else {
            continue;
        };
        if decision <= bound || denotation.declarations[decision as usize].body.is_some() {
            return Err(BoundedTheoremError::UnboundSubject);
        }
        let evidence = denotation.constant(bound);
        denotation.declarations.materialize_mut()[decision as usize].body = Some(evidence);
    }
    let mut denotation = elaboration.finish(term);
    // The hypotheses bind outside the premises, so the proof's own references
    // to its premises keep their indices.
    let abstracted = strict_and_abstract_proof_evidence(
        &mut denotation.arena,
        &denotation.proof_evidence,
        &hypotheses,
        &selected,
        budget,
    )
    .map_err(|error| match error {
        StrictAndAbstractError::Strict(error) => BoundedTheoremError::Strict(error),
        StrictAndAbstractError::Abstraction(error) => BoundedTheoremError::Abstraction(error),
    })?;
    denotation.proof_evidence = abstracted.proof_evidence;
    // The proof's premise/rule provenance remains the original bounded
    // derivation, including the difference between ambient and semantic facts.
    Ok(BoundedTheorem {
        denotation,
        retained_declarations: abstracted.retained_declarations,
        subjects: subjects.to_vec(),
    })
}
