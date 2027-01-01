// Proves laws over indexed data families (`prove_family`) and pure integer laws
// (`prove_integers`) via source-integer search and rewrite fallback, plus
// induction frame and variable-renaming helpers.

use super::*;

/// Proves a law over an indexed data family by induction on the indexed value.
///
/// Each case of the data is a goal about integers: for arbitrary indices
/// and payload values of the case, from what the data's declaration
/// requires of the case and the theorem at each child the body cites, the
/// theorem at this index. The integer search finds a proof of each, the
/// kernel's builder assembles them into the induction, and the kernel
/// checks the whole once.
///
/// The search states a goal about named unknowns, so each case declares its
/// indices and payload values as unknown integers, proves the goal about
/// them, and then turns them into the binders of the case's lemma.
pub(super) fn prove_family(
    arena: &mut TermArena,
    checked_prefix: &CheckedSignaturePrefix,
    declarations: &[Declaration],
    entries: &[SignatureEntry],
    extras: &Extras<'_>,
    law: &Law,
    family: u32,
    invariant: TermHandle,
    cases: &[FamilyLawCase],
) -> Result<LawJudgment, Failure> {
    let checked_signature = checked_prefix.signature();
    let refused = |case: Option<usize>, detail: String| Failure {
        case,
        cause: UnprovedCause::KernelRefused,
        detail: std::sync::Arc::from(detail),
        call: None,
    };
    let Some(declared) = extras.families.get(family as usize) else {
        return Err(refused(
            None,
            "theorem over indexed data without its declarations".to_owned(),
        ));
    };
    let positions = extras.integers.map(source_positions);
    let mut local = declarations[..law.statement as usize].to_vec();
    let statement = declarations[law.statement as usize].ty;
    let indices = law.formals.len();
    let instance = declared
        .at(arena, &[])
        .map_err(|error| refused(None, format!("indexed data: {error}")))?;
    // A goal about integers is proved with the integer search, from the
    // hypotheses about integers. A goal that is an Identity over data (a
    // derivation indexed by a context) is proved by rewriting with every
    // hypothesis. A family may mix the two.
    let integer = positions.map(|positions| constant(arena, positions.vocabulary.carrier));
    let over_data = |arena: &TermArena, proposition: TermHandle| match arena.get(proposition) {
        Term::Id { ty, .. } => {
            !integer.is_some_and(|integer| arena.structurally_equal(ty, integer))
        }
        Term::Dummy
        | Term::Variable(_)
        | Term::Sort(_)
        | Term::Pi { .. }
        | Term::Lambda { .. }
        | Term::Apply { .. }
        | Term::Sigma { .. }
        | Term::Pair { .. }
        | Term::Fst { .. }
        | Term::Snd { .. }
        | Term::Two
        | Term::TwoZero
        | Term::TwoOne
        | Term::CaseTwo { .. }
        | Term::Refl { .. }
        | Term::IdEliminate { .. }
        | Term::Empty
        | Term::EmptyEliminate { .. }
        | Term::Squash { .. }
        | Term::SquashIntro { .. }
        | Term::SquashEliminate { .. }
        | Term::Box { .. }
        | Term::BoxIntro { .. }
        | Term::BoxEliminate { .. }
        | Term::Constant { .. } => false,
    };
    let checked = checked_signature.prefix(law.statement as usize);
    let definitions = Definitions::of_signature(
        arena,
        &declarations[..law.statement as usize],
        &entries[..law.statement as usize],
        None,
    );
    let mut lemmas = Vec::with_capacity(cases.len());
    for (position, case) in cases.iter().enumerate() {
        let here = Some(position);
        let searched = |error: proof_admission::BoundedDenotationError| {
            refused(here, format!("integer search: {error:?}"))
        };
        // The laws a search appends belong to one case: the unknowns below
        // are removed again, which renumbers what follows them.
        let mut theory = match positions {
            Some(positions) => Some(
                proof_admission::SourceIntegerTheory::resume(arena, &mut local, positions)
                    .map_err(searched)?,
            ),
            _ => None,
        };
        let first = local.len() as u32;
        let total = indices + case.payload as usize;
        if case.payload_domains.len() != case.payload as usize {
            return Err(refused(
                here,
                "case of indexed data without the type of each payload value".to_owned(),
            ));
        }
        let mut unknowns = Vec::with_capacity(total);
        for (unknown, &domain) in law.formals.iter().chain(&case.payload_domains).enumerate() {
            local.push(Declaration::assumption(0, domain));
            unknowns.push(constant(arena, first + unknown as u32));
        }
        // One case's proof of `goal` from `hypotheses`, as a function of
        // them.
        let mut derive = |arena: &mut TermArena,
                          local: &mut Vec<Declaration>,
                          goal: TermHandle,
                          hypotheses: &[TermHandle]|
         -> Result<Option<TermHandle>, Failure> {
            let theory = match theory.as_mut() {
                Some(theory) if !over_data(arena, goal) => theory,
                _ => {
                    return rewritten(arena, &checked, &definitions, local, goal, hypotheses)
                        .map_err(|detail| refused(here, detail));
                }
            };
            let about: Vec<usize> = (0..hypotheses.len())
                .filter(|&hypothesis| !over_data(arena, hypotheses[hypothesis]))
                .collect();
            if about.len() == hypotheses.len() {
                return theory
                    .predicate_from_assumptions(arena, local, goal, hypotheses, 0)
                    .map_err(searched);
            }
            // The search sees only the hypotheses about integers; its proof
            // is a function of those, taken here as a function of all.
            let held: Vec<_> = about.iter().map(|&at| hypotheses[at]).collect();
            let Some(proof) = theory
                .predicate_from_assumptions(arena, local, goal, &held, 0)
                .map_err(searched)?
            else {
                return Ok(None);
            };
            let count = hypotheses.len();
            let proof = shift(arena, proof, 0, count as u32);
            let arguments: Vec<_> = about
                .iter()
                .map(|&at| variable(arena, count - 1 - at))
                .collect();
            let mut proof = arena.apply_arguments(proof, &arguments);
            for &hypothesis in hypotheses.iter().rev() {
                proof = arena.insert(Term::Lambda {
                    domain: hypothesis,
                    body: proof,
                });
            }
            Ok(Some(proof))
        };
        let constraints: Vec<_> = case
            .constraints
            .iter()
            .map(|&constraint| instantiate(arena, constraint, &unknowns))
            .collect();
        for &owed in &case.owed {
            let goal = instantiate(arena, owed, &unknowns);
            if derive(arena, &mut local, goal, &constraints)?.is_none() {
                return Err(Failure {
                    case: here,
                    cause: UnprovedCause::NoDerivation,
                    detail: std::sync::Arc::from(
                        "what the step of this case requires does not follow from what the \
                         data requires of the case",
                    ),
                    call: None,
                });
            }
        }
        // The theorem's rank is smaller at each child the body cites. An
        // index or payload value of an unsigned type is not negative, which
        // the family's integers do not say; it is a hypothesis here only.
        let mut counted = constraints.clone();
        counted.extend(
            case.natural
                .iter()
                .map(|&natural| instantiate(arena, natural, &unknowns)),
        );
        for &descent in &case.descent {
            let goal = instantiate(arena, descent, &unknowns);
            if derive(arena, &mut local, goal, &counted)?.is_none() {
                return Err(Failure {
                    case: here,
                    cause: UnprovedCause::NoDerivation,
                    detail: std::sync::Arc::from(
                        "the index the theorem is ranked on is not shown to be smaller at a \
                         child this case cites the theorem at",
                    ),
                    call: None,
                });
            }
        }
        // The theorem at each child, and as a hypothesis where it is cited.
        let mut hypotheses = constraints.clone();
        let mut held = Vec::with_capacity(case.children.len());
        for (at, &cited) in case.children.iter().zip(&case.cited) {
            let at: Vec<_> = at
                .iter()
                .map(|&component| instantiate(arena, component, &unknowns))
                .collect();
            let theorem = instantiate(arena, law.goal, &at);
            held.push(theorem);
            if cited {
                hypotheses.push(theorem);
            }
        }
        let goal = instantiate(arena, law.goal, &unknowns[..indices]);
        let Some(proof) = derive(arena, &mut local, goal, &hypotheses)? else {
            return Err(Failure {
                case: here,
                cause: UnprovedCause::NoDerivation,
                detail: std::sync::Arc::from(
                    "no proof of this case from what the data requires of it and the theorem \
                     at the children the body cites",
                ),
                call: None,
            });
        };
        // The case's lemma for these unknowns: given one proof of all the
        // constraints and the theorem at every child, the goal.
        let children = held.len();
        let mut arguments = Vec::with_capacity(hypotheses.len());
        let all = variable(arena, children);
        for constraint in 0..constraints.len() {
            arguments.push(arena.tuple_component(all, constraint, constraints.len()));
        }
        for (child, &cited) in case.cited.iter().enumerate() {
            if cited {
                arguments.push(variable(arena, children - 1 - child));
            }
        }
        let mut lemma = arena.apply_arguments(proof, &arguments);
        let mut lemma_type = goal;
        for &theorem in held.iter().rev() {
            lemma = arena.insert(Term::Lambda {
                domain: theorem,
                body: lemma,
            });
            lemma_type = arena.insert(Term::Pi {
                domain: theorem,
                codomain: lemma_type,
            });
        }
        let Some((&last, before)) = constraints.split_last() else {
            return Err(refused(
                here,
                "case of indexed data with no constraint".to_owned(),
            ));
        };
        let mut all = last;
        for &constraint in before.iter().rev() {
            all = arena.insert(Term::Sigma {
                domain: constraint,
                codomain: all,
            });
        }
        lemma = arena.insert(Term::Lambda {
            domain: all,
            body: lemma,
        });
        lemma_type = arena.insert(Term::Pi {
            domain: all,
            codomain: lemma_type,
        });
        let proof_evidence =
            MathematicalProofEvidence::with_signature(local, Vec::new(), lemma, lemma_type);
        let selected: Vec<u32> = (first..first + total as u32).collect();
        let abstracted = mathematical_kernel::abstract_proof_evidence_assumptions(
            arena,
            &proof_evidence,
            &selected,
            &mut Budget::default(),
        )
        .map_err(|error| refused(here, format!("case lemma: {error:?}")))?;
        local = abstracted.proof_evidence.signature;
        lemmas.push(abstracted.proof_evidence.term);
    }
    let induction = instance
        .induction(arena, &local, invariant, &lemmas)
        .map_err(|error| refused(None, format!("indexed induction: {error}")))?;
    let mut check = Budget::default();
    let proof_evidence =
        MathematicalProofEvidence::with_signature(local, Vec::new(), induction.theorem, statement);
    let receipt = MathematicalJudgmentReceipt::verify_under_prefix(
        checked_prefix,
        arena,
        &proof_evidence,
        &mut check,
    )
    .map_err(kernel)?;
    judged(
        arena,
        law,
        &proof_evidence,
        receipt,
        &check,
        Some(law.machine),
    )
}

/// A proof of `goal` from `hypotheses` by rewriting with them, as a function
/// of them: each is assumed after `local`, cited, and abstracted again.
/// `None` when the search finds none.
pub(super) fn rewritten(
    arena: &mut TermArena,
    checked: &Signature,
    definitions: &Definitions,
    local: &[Declaration],
    goal: TermHandle,
    hypotheses: &[TermHandle],
) -> Result<Option<TermHandle>, String> {
    let mut added = local[checked.len()..].to_vec();
    let first = local.len() as u32;
    added.extend(
        hypotheses
            .iter()
            .map(|&hypothesis| Declaration::assumption(0, hypothesis)),
    );
    let signature = proof_admission::extend_signature(
        arena,
        checked,
        &added,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .map_err(|refused| format!("case hypotheses: {:?}", refused.error))?;
    let context = Context::empty().with_signature(signature);
    let held: Vec<_> = (0..hypotheses.len() as u32)
        .map(|hypothesis| constant(arena, first + hypothesis))
        .collect();
    let mut budget = Budget::new(SEARCH_COMPUTING);
    let mut env = crate::equality::EqualitySearchEnv {
        arena,
        context: &context,
        definitions,
        conversion: &mut budget,
    };
    let proof = match prove_licensed(
        &mut env,
        goal,
        &held,
        Licenses {
            operations: &[],
            distributions: &[],
            index_expansion_terms: 0,
        },
        SEARCH_STEPS,
    ) {
        Ok(proof) => proof,
        Err(SearchError::NoProof | SearchError::Budget(_)) => return Ok(None),
        Err(error) => return Err(format!("proof rewrite failed: {error:?}")),
    };
    // Innermost the last hypothesis, as the caller applies them in order.
    let mut proof = proof;
    for (&hypothesis, &named) in hypotheses.iter().zip(&held).rev() {
        let body = abstracted(arena, proof, named);
        proof = arena.insert(Term::Lambda {
            domain: hypothesis,
            body,
        });
    }
    Ok(Some(proof))
}

/// The judgment for `law` once the kernel accepted `proof_evidence`: its
/// encoded bytes and the conversion steps `check` spent finding and checking
/// it.
pub(super) fn judged(
    arena: &TermArena,
    law: &Law,
    proof_evidence: &MathematicalProofEvidence,
    receipt: MathematicalJudgmentReceipt,
    check: &Budget,
    theorem: Option<symbols::SymbolHandle>,
) -> Result<LawJudgment, Failure> {
    let bytes = terminal_codec::encode_mathematical_proof_evidence(arena, proof_evidence).map_err(
        |_| Failure {
            case: None,
            cause: UnprovedCause::KernelRefused,
            detail: std::sync::Arc::from("could not encode the judged mathematical term"),
            call: None,
        },
    )?;
    Ok(LawJudgment {
        machine: std::sync::Arc::from(law.machine_name.as_ref()),
        clause: law.clause,
        decision: MathematicalCoreDecision::Judged(receipt),
        proof_evidence: bytes,
        conversion_steps: DEFAULT_CONVERSION_STEPS - check.remaining(),
        theorem,
    })
}

/// Proves a goal about integers from the law's premises with the integer
/// search: what a case of indexed data requires of a value a machine builds,
/// from what that machine requires of its value parameters.
pub(super) fn prove_integers(
    arena: &mut TermArena,
    checked_prefix: &CheckedSignaturePrefix,
    declarations: &[Declaration],
    extras: &Extras<'_>,
    law: &Law,
) -> Result<LawJudgment, Failure> {
    let refused = |detail: String| Failure {
        case: None,
        cause: UnprovedCause::KernelRefused,
        detail: std::sync::Arc::from(detail),
        call: None,
    };
    let Some(positions) = extras.integers else {
        return Err(refused(
            "goal about integers without the integer vocabulary".to_owned(),
        ));
    };
    let positions = source_positions(positions);
    let mut local = declarations[..law.statement as usize].to_vec();
    let statement = declarations[law.statement as usize].ty;
    let searched = |error: proof_admission::BoundedDenotationError| {
        refused(format!("integer search: {error:?}"))
    };
    let mut theory = proof_admission::SourceIntegerTheory::resume(arena, &mut local, positions)
        .map_err(searched)?;
    let integer = constant(arena, positions.vocabulary.carrier);
    let first = local.len() as u32;
    let total = law.formals.len();
    let mut unknowns = Vec::with_capacity(total);
    for unknown in 0..total {
        local.push(Declaration::assumption(0, integer));
        unknowns.push(constant(arena, first + unknown as u32));
    }
    let hypotheses: Vec<_> = law
        .premises
        .iter()
        .map(|&premise| instantiate(arena, premise, &unknowns))
        .collect();
    let goal = instantiate(arena, law.goal, &unknowns);
    let Some(proof) = theory
        .predicate_from_assumptions(arena, &mut local, goal, &hypotheses, 0)
        .map_err(searched)?
    else {
        return Err(Failure {
            case: None,
            cause: UnprovedCause::NoDerivation,
            detail: std::sync::Arc::from(
                "no proof from what the machine requires of its value parameters",
            ),
            call: None,
        });
    };
    let mut proved = goal;
    for &hypothesis in hypotheses.iter().rev() {
        proved = arena.insert(Term::Pi {
            domain: hypothesis,
            codomain: proved,
        });
    }
    let proof_evidence =
        MathematicalProofEvidence::with_signature(local, Vec::new(), proof, proved);
    let selected: Vec<u32> = (first..first + total as u32).collect();
    let abstracted = mathematical_kernel::abstract_proof_evidence_assumptions(
        arena,
        &proof_evidence,
        &selected,
        &mut Budget::default(),
    )
    .map_err(|error| refused(format!("integer goal: {error:?}")))?;
    let mut check = Budget::default();
    let proof_evidence = MathematicalProofEvidence::with_signature(
        abstracted.proof_evidence.signature,
        Vec::new(),
        abstracted.proof_evidence.term,
        statement,
    );
    let receipt = MathematicalJudgmentReceipt::verify_under_prefix(
        checked_prefix,
        arena,
        &proof_evidence,
        &mut check,
    )
    .map_err(kernel)?;
    judged(arena, law, &proof_evidence, receipt, &check, None)
}

pub(super) fn source_positions(
    positions: IntegerPositions,
) -> proof_admission::SourceIntegerPositions {
    proof_admission::SourceIntegerPositions {
        vocabulary: proof_admission::SourceIntegerVocabulary {
            carrier: positions.carrier,
            less_than: positions.less_than,
            less_or_equal: positions.less_or_equal,
            add: positions.add,
            subtract: positions.subtract,
            multiply: positions.multiply,
        },
        numeral_zero: positions.numeral_zero,
        numeral_double: positions.numeral_double,
        numeral_odd: positions.numeral_odd,
        numeral_negate: positions.numeral_negate,
    }
}

/// What a law over indexed data needs beside the declarations: where the
/// integer vocabulary is, and each indexed family as it was declared.
pub(super) struct Extras<'s> {
    pub(super) integers: Option<IntegerPositions>,
    pub(super) quotients: Option<proof_admission::QuotientScheme>,
    pub(super) families: &'s [mathematical_kernel::DeclaredIndexedData],
}

/// The first `upto` variables of a frame of `count` as an induction's new
/// binders name them. `between` binders stand between the frame and the
/// variables bound again (`others`): the motive's one, or a case's fields
/// and hypotheses. The subject, at `place`, is `value`, which is told how
/// many of the variables bound again are beneath it; each of those is its
/// own new binder; a variable kept is itself, further out.
pub(super) fn rename<F: Fn(&mut TermArena, u32) -> TermHandle>(
    arena: &mut TermArena,
    others: &[usize],
    count: usize,
    place: usize,
    upto: usize,
    between: usize,
    value: &F,
) -> Vec<TermHandle> {
    let inner = others.iter().filter(|&&other| other < upto).count();
    (0..upto)
        .map(
            |entry| match others.iter().position(|&other| other == entry) {
                Some(position) => variable(arena, inner - 1 - position),
                None if entry == place => value(arena, inner as u32),
                None => variable(arena, inner + between + count - 1 - entry),
            },
        )
        .collect()
}

/// Where a law's proof starts: under its formals and a proof of each
/// premise, bound after the formals, innermost last.
pub(super) fn law_frame(arena: &mut TermArena, law: &Law) -> Frame {
    let count = law.formals.len();
    let held = law.premises.len() as u32;
    let mut telescope = law.formals.clone();
    for (position, &premise) in law.premises.iter().enumerate() {
        telescope.push(shift(arena, premise, 0, position as u32));
    }
    Frame {
        goal: shift(arena, law.goal, 0, held),
        names: (0..count)
            .map(|formal| variable(arena, count - 1 - formal + held as usize))
            .collect(),
        evidence: (0..held)
            .map(|premise| variable(arena, (held - 1 - premise) as usize))
            .collect(),
        hypotheses: Vec::new(),
        companions: Vec::new(),
        telescope,
    }
}

/// How many binders, up to `wanted`, the arrow inside `goal`'s boxes and
/// squashes binds.
pub(super) fn arrow_binders(
    arena: &mut TermArena,
    context: &Context,
    goal: TermHandle,
    wanted: u32,
) -> Result<u32, Failure> {
    let mut budget = Budget::new(SEARCH_COMPUTING);
    let mut term = goal;
    let mut found = 0;
    while found < wanted {
        term = proof_admission::weak_head_normalize(arena, context.signature(), term, &mut budget)
            .map_err(kernel)?;
        term = match arena.get(term) {
            Term::Box { ty } | Term::Squash { ty } => ty,
            Term::Pi { codomain, .. } => {
                found += 1;
                codomain
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdEliminate { .. }
            | Term::Empty
            | Term::EmptyEliminate { .. }
            | Term::SquashIntro { .. }
            | Term::SquashEliminate { .. }
            | Term::BoxIntro { .. }
            | Term::BoxEliminate { .. }
            | Term::Constant { .. } => break,
        };
    }
    Ok(found)
}
