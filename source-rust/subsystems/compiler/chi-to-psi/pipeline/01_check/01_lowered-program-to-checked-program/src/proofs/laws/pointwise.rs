// Top-level law proving dispatch, pointwise theorem citation construction, and diagnostic term rendering.

use super::*;

/// What [`pointwise`] proves: `goal`, from `hypotheses` and the law `row`
/// applied at the formals, which still takes `binders` values of the
/// goal's arrow and then its own premises.
pub(super) struct Pointwise {
    pub(super) goal: TermHandle, // Target conclusion under the current context.
    pub(super) hypotheses: Vec<TermHandle>, // Available proofs in scope; strict ones are opened only toward a squash.
    pub(super) row: TermHandle, // Cited law partially applied to its fixed formal arguments.
    pub(super) binders: u32, // Remaining trailing arrow binders to introduce before discharging premises.
}

// Pointwise theorem citation (`wiki/spec/proofs/mathematical_bindings.md`,
// "Pointwise theorem citations"). We introduce the needed conclusion from the
// outside in: a box from its strict content, a squash from a proof of its
// proposition once every strict hypothesis has been opened toward it, and each
// binder of its arrow as an arbitrary value. Then we apply `row` at those
// values and meet each of its premises from a matching hypothesis or equality
// search. We open strict hypotheses only toward a squash so their witnesses
// can satisfy the row's premises without ever escaping the squash; the kernel
// checks the resulting term against the needed statement.
pub(super) fn pointwise(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    licenses: Licenses<'_>,
    at: Pointwise,
) -> Result<TermHandle, SearchError> {
    let mut budget = Budget::new(SEARCH_COMPUTING);
    let goal =
        proof_admission::weak_head_normalize(arena, context.signature(), at.goal, &mut budget)?;
    match arena.get(goal) {
        Term::Box { ty } => {
            let value = pointwise(
                arena,
                context,
                definitions,
                licenses,
                Pointwise { goal: ty, ..at },
            )?;
            return Ok(arena.insert(Term::BoxIntro { ty, value }));
        }
        Term::Squash { ty } => {
            let mut opened = None;
            for (position, &hypothesis) in at.hypotheses.iter().enumerate() {
                let found = proof_admission::infer_type(arena, context, hypothesis, &mut budget)?;
                let found = proof_admission::weak_head_normalize(
                    arena,
                    context.signature(),
                    found,
                    &mut budget,
                )?;
                if matches!(arena.get(found), Term::Squash { .. } | Term::Box { .. }) {
                    opened = Some((position, found));
                    break;
                }
            }
            let Some((position, found)) = opened else {
                let value = pointwise(
                    arena,
                    context,
                    definitions,
                    licenses,
                    Pointwise { goal: ty, ..at },
                )?;
                return Ok(arena.insert(Term::SquashIntro { ty, value }));
            };
            let (Term::Squash { ty: inner } | Term::Box { ty: inner }) = arena.get(found) else {
                unreachable!("the opened hypothesis is strict");
            };
            let scrutinee = at.hypotheses[position];
            let mut hypotheses: Vec<TermHandle> = at
                .hypotheses
                .iter()
                .enumerate()
                .filter(|&(other, _)| other != position)
                .map(|(_, &hypothesis)| shift(arena, hypothesis, 0, 1))
                .collect();
            hypotheses.push(arena.insert(Term::Variable(0)));
            let lifted = shift(arena, goal, 0, 1);
            let row = shift(arena, at.row, 0, 1);
            let witness = pointwise(
                arena,
                &context.extend(inner),
                definitions,
                licenses,
                Pointwise {
                    goal: lifted,
                    hypotheses,
                    row,
                    binders: at.binders,
                },
            )?;
            let function = arena.insert(Term::Lambda {
                domain: inner,
                body: witness,
            });
            return Ok(match arena.get(found) {
                Term::Squash { .. } => arena.insert(Term::SquashEliminate {
                    proposition: goal,
                    function,
                    scrutinee,
                }),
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
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdEliminate { .. }
                | Term::Empty
                | Term::EmptyEliminate { .. }
                | Term::SquashIntro { .. }
                | Term::SquashEliminate { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxEliminate { .. }
                | Term::Constant { .. } => {
                    let motive = arena.insert(Term::Lambda {
                        domain: found,
                        body: lifted,
                    });
                    arena.insert(Term::BoxEliminate {
                        motive,
                        body: function,
                        scrutinee,
                    })
                }
            });
        }
        Term::Pi { domain, codomain } if at.binders > 0 => {
            let hypotheses: Vec<TermHandle> = at
                .hypotheses
                .iter()
                .map(|&hypothesis| shift(arena, hypothesis, 0, 1))
                .collect();
            let lifted = shift(arena, at.row, 0, 1);
            let value = arena.insert(Term::Variable(0));
            let row = arena.insert(Term::Apply {
                function: lifted,
                argument: value,
            });
            let body = pointwise(
                arena,
                &context.extend(domain),
                definitions,
                licenses,
                Pointwise {
                    goal: codomain,
                    hypotheses,
                    row,
                    binders: at.binders - 1,
                },
            )?;
            return Ok(arena.insert(Term::Lambda { domain, body }));
        }
        _ if at.binders == 0 => {}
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
        | Term::Id { .. }
        | Term::Refl { .. }
        | Term::IdEliminate { .. }
        | Term::Empty
        | Term::EmptyEliminate { .. }
        | Term::SquashIntro { .. }
        | Term::SquashEliminate { .. }
        | Term::BoxIntro { .. }
        | Term::BoxEliminate { .. }
        | Term::Constant { .. } => return Err(SearchError::NoProof),
    }
    // Every binder is introduced: apply the row to a proof of each premise.
    let mut row = at.row;
    loop {
        let ty = proof_admission::infer_type(arena, context, row, &mut budget)?;
        let ty = proof_admission::weak_head_normalize(arena, context.signature(), ty, &mut budget)?;
        let Term::Pi { domain, .. } = arena.get(ty) else {
            break;
        };
        let universe = proof_admission::infer_type(arena, context, domain, &mut budget)?;
        let mut met = None;
        for &hypothesis in &at.hypotheses {
            let found = proof_admission::infer_type(arena, context, hypothesis, &mut budget)?;
            if convertible(arena, context, found, domain, universe, &mut budget).unwrap_or(false) {
                met = Some(hypothesis);
                break;
            }
        }
        let argument = match met {
            Some(hypothesis) => hypothesis,
            None => {
                let mut search_budget = Budget::new(SEARCH_COMPUTING);
                let mut env = crate::equality::EqualitySearchEnv {
                    arena,
                    context,
                    definitions,
                    conversion: &mut search_budget,
                };
                prove_licensed(&mut env, domain, &at.hypotheses, licenses, SEARCH_STEPS)?
            }
        };
        row = arena.insert(Term::Apply {
            function: row,
            argument,
        });
    }
    // The row must prove the needed conclusion at these values.
    let proved = proof_admission::infer_type(arena, context, row, &mut budget)?;
    let universe = proof_admission::infer_type(arena, context, goal, &mut budget)?;
    if !convertible(arena, context, proved, goal, universe, &mut budget).unwrap_or(false) {
        return Err(SearchError::NoProof);
    }
    Ok(row)
}

pub(super) fn prove_law(
    arena: &mut TermArena,
    checked_prefix: &CheckedSignaturePrefix,
    declarations: &[Declaration],
    entries: &[SignatureEntry],
    laws: &[Law],
    granted: &[OperandLicense],
    quotients: Option<proof_admission::QuotientScheme>,
    policy: crate::ProofWorkPolicy,
    law: &Law,
) -> Result<LawJudgment, Failure> {
    let checked_signature = checked_prefix.signature();
    let (operations, distributions) = licenses(arena, declarations, granted, law);
    let licenses = Licenses {
        operations: &operations,
        distributions: &distributions,
        index_expansion_terms: if policy.floor_only() {
            0
        } else {
            policy.index_expansion_terms
        },
    };
    let definitions = Definitions::of_signature(
        arena,
        &declarations[..law.statement as usize],
        &entries[..law.statement as usize],
        quotients,
    );
    let prefix = declarations[..law.statement as usize].to_vec();
    let level_arity = declarations[law.statement as usize].level_arity;
    let closed = Context::with_level_arity(level_arity)
        .with_signature(checked_signature.prefix(law.statement as usize));
    let statement = declarations[law.statement as usize].ty;
    let count = law.formals.len();
    let held = law.premises.len() as u32;
    let mut frame = law_frame(arena, law);
    // A later requirement can use an earlier witness. Read each domain
    // under its preceding binders, as the checked declaration supplies it.
    if matches!(law.proof, LawProof::UnderPremises { .. }) {
        let mut tail = statement;
        for domain in &mut frame.telescope {
            let Term::Pi {
                domain: required,
                codomain,
            } = arena.get(tail)
            else {
                return Err(failure(None, SearchError::NoProof));
            };
            *domain = required;
            tail = codomain;
        }
    }
    let proof_domains = frame.telescope.clone();
    let mut proving = Proving {
        arena,
        closed: &closed,
        definitions: &definitions,
        licenses,
        entries,
        laws,
        quotients,
        law,
    };
    let body = match &law.proof {
        // `judge` sends a theorem over indexed data to `prove_family` and a
        // goal about integers to `prove_integers`.
        LawProof::Family { .. } | LawProof::Integers => {
            return Err(Failure {
                case: None,
                cause: UnprovedCause::KernelRefused,
                detail: std::sync::Arc::from("theorem over indexed data read as a plain law"),
                call: None,
            });
        }
        // `judge` proves no admission claim: its statement is an assumption.
        LawProof::Assumed => {
            return Err(Failure {
                case: None,
                cause: UnprovedCause::KernelRefused,
                detail: std::sync::Arc::from("admission claim read as a law to prove"),
                call: None,
            });
        }
        LawProof::Direct(direct) => proving.case(frame, direct, None)?,
        LawProof::UnderPremises { body, script } => proving.case(
            Frame {
                goal: *body,
                ..frame
            },
            script,
            None,
        )?,
        LawProof::AppliedCases {
            eliminator,
            subject,
            cases,
        } => {
            let mut arguments = Vec::with_capacity(cases.len() + 1);
            for (index, case) in cases.iter().enumerate() {
                let mut telescope = frame.telescope.clone();
                telescope.extend_from_slice(&case.domains);
                let mut branch = proving.case(
                    Frame {
                        telescope,
                        goal: case.goal,
                        names: case.operands.clone(),
                        evidence: Vec::new(),
                        hypotheses: case.hypotheses.clone(),
                        companions: Vec::new(),
                    },
                    &case.script,
                    Some(index),
                )?;
                for &domain in case.domains.iter().rev() {
                    branch = proving.arena.insert(Term::Lambda {
                        domain,
                        body: branch,
                    });
                }
                arguments.push(branch);
            }
            arguments.push(*subject);
            proving.arena.apply_arguments(*eliminator, &arguments)
        }
        LawProof::Pointwise { row, binders } => {
            let mut context = closed.clone();
            for &ty in &frame.telescope {
                context = context.extend(ty);
            }
            if arrow_binders(proving.arena, &context, frame.goal, *binders)? < *binders {
                return Err(Failure {
                    case: None,
                    cause: UnprovedCause::NoDerivation,
                    detail: std::sync::Arc::from(format!(
                        "the theorem takes {binders} value(s) after the ones it is cited at, \
                         but the needed conclusion is not a statement for every value of \
                         that many binders"
                    )),
                    call: None,
                });
            }
            let row = constant(proving.arena, *row);
            let row = proving.arena.apply_arguments(row, &frame.names);
            let hypotheses = proving.held(&frame);
            pointwise(
                proving.arena,
                &context,
                &definitions,
                licenses,
                Pointwise {
                    goal: frame.goal,
                    hypotheses,
                    row,
                    binders: *binders,
                },
            )
            .map_err(|error| failure(None, error))?
        }
        LawProof::Cases {
            formal,
            data,
            cases,
            ..
        } => proving.split(
            frame,
            *formal as usize,
            *data,
            cases,
            Split::Induction,
            None,
        )?,
        // The law for every amount of fuel, then at the machine's own: its
        // ranked formal. The fuel is one more variable, bound first; every
        // case of it runs the same script, a unit of fuel after the split
        // on its guard.
        LawProof::Fuel {
            data,
            formal,
            order,
            goal,
            script,
        } => {
            let Some(SignatureEntryKind::Data { shape, .. }) =
                entries.get(*data as usize).map(|entry| &entry.kind)
            else {
                return Err(failure(None, SearchError::NoProof));
            };
            let ranked = *formal as usize;
            if ranked >= count {
                return Err(failure(None, SearchError::NoProof));
            }
            let fuel = constant(proving.arena, *data);
            let mut telescope = vec![fuel];
            telescope.extend(frame.telescope.iter().copied());
            let over_fuel = Frame {
                goal: shift(proving.arena, *goal, 0, held),
                telescope,
                ..frame
            };
            let scripts = vec![script.clone(); shape.cases()];
            let how = Split::Fuel {
                order: *order,
                ranked: *formal,
            };
            let general = proving.split(over_fuel, 0, *data, &scripts, how, None)?;
            // `general` is stated under the fuel, the formals and the
            // premises. Here the fuel is the ranked formal.
            let mut actuals = vec![variable(proving.arena, count - 1 - ranked + held as usize)];
            actuals.extend(
                (0..count + held as usize)
                    .map(|entry| variable(proving.arena, count + held as usize - 1 - entry)),
            );
            instantiate(proving.arena, general, &actuals)
        }
        LawProof::QuotientInduction { positions, script } => {
            proving.quotient_induction(frame, positions, script, None)?
        }
    };
    let mut proof = body;
    for &domain in proof_domains.iter().rev() {
        proof = arena.insert(Term::Lambda {
            domain,
            body: proof,
        });
    }
    // The kernel checks the proof once, as the proof evidence it will publish.
    // That check has the whole of a law's budget. Each search for a proof
    // or a premise had one of its own, so what a search computed on the way
    // is no part of what the law costs to check.
    let mut check = Budget::default();
    let mut proof_evidence =
        MathematicalProofEvidence::with_signature(prefix, Vec::new(), proof, statement);
    proof_evidence.level_arity = level_arity;
    let receipt = MathematicalJudgmentReceipt::verify_under_prefix(
        checked_prefix,
        arena,
        &proof_evidence,
        &mut check,
    )
    .map_err(kernel)?;
    if let Some(declared) = &law.declared {
        // Something other than the machine decides what it must prove: the
        // requirement it satisfies, or the declaration that selects it. The
        // statement it proved must be that one, up to the kernel's own
        // computation: the same equality from the same premises, in any
        // order.
        let mut under = closed.clone();
        for &formal in &law.formals {
            under = under.extend(formal);
        }
        let differs = |cause| Failure {
            case: None,
            cause,
            detail: std::sync::Arc::from(declared.refusal.as_ref()),
            call: None,
        };
        let mut same = |arena: &mut TermArena, proved, required| {
            let comparison = proof_admission::infer_sort(arena, &under, required, &mut check)
                .and_then(|sort| {
                    let universe = arena.insert(Term::Sort(sort));
                    convertible(arena, &under, proved, required, universe, &mut check)
                });
            match comparison {
                Ok(same) => Ok(same),
                Err(CoreError::StepCeiling) => Err(differs(UnprovedCause::BudgetExhausted)),
                Err(_) => Ok(false),
            }
        };
        let mut unmatched = law.premises.clone();
        let mut agrees =
            unmatched.len() == declared.premises.len() && same(arena, law.goal, declared.goal)?;
        for &required in &declared.premises {
            if !agrees {
                break;
            }
            let mut found = None;
            for (position, &proved) in unmatched.iter().enumerate() {
                if same(arena, proved, required)? {
                    found = Some(position);
                    break;
                }
            }
            match found {
                Some(position) => {
                    unmatched.swap_remove(position);
                }
                None => agrees = false,
            }
        }
        if !agrees {
            return Err(differs(UnprovedCause::NoDerivation));
        }
    }
    // A selected row states this guarantee for its running machine. A separate
    // pointwise citation has different binders and cannot discharge that exit.
    let selected_row = law.declared.is_some() && entries.iter().any(|entry| {
        matches!(&entry.kind, SignatureEntryKind::Quotient { laws, .. } if laws.contains(&law.statement))
    });
    let body_guarantee = entries
        .get(law.statement as usize)
        .is_some_and(|entry| matches!(entry.kind, SignatureEntryKind::BodyGuarantee { .. }));
    judged(
        arena,
        law,
        &proof_evidence,
        receipt,
        &check,
        (selected_row || body_guarantee).then_some(law.machine),
    )
}

/// What was left unproved, with the dispatched formal replaced by the case
/// that failed.
pub(super) fn statement(
    arena: &mut TermArena,
    entries: &[SignatureEntry],
    law: &Law,
    case: Option<usize>,
) -> String {
    // What a literal of indexed data owes is named by its case.
    if matches!(law.proof, LawProof::Integers) {
        return format!("cannot prove {} in `{}`", law.text, law.machine_name);
    }
    // A theorem over indexed data states an order of integers, which the
    // clause as written says best.
    if let LawProof::Family { cases, .. } = &law.proof {
        let within = case
            .and_then(|case| cases.get(case))
            .map(|case| format!(" in the case `{}`", case.name))
            .unwrap_or_default();
        return format!(
            "cannot prove ensures contract for `{}`{within}: {}",
            law.machine_name, law.text
        );
    }
    let count = law.formals.len();
    let mut names = law.formal_names.clone();
    names.resize(count, Box::from("?"));
    let mut within = String::new();
    let mut goal = law.goal;
    if let (
        Some(case),
        LawProof::Cases {
            formal,
            data,
            cases,
            ..
        },
    ) = (case, &law.proof)
        && let Some(script) = cases.get(case)
    {
        let arity = script.field_names.len();
        let constructor = match entries.get(*data as usize).map(|entry| &entry.kind) {
            Some(SignatureEntryKind::Data { shape, .. }) => shape.constructor_entry(*data, case),
            _ => *data + 1 + case as u32,
        };
        let head = constant(arena, constructor);
        let fields: Vec<_> = (0..arity)
            .map(|field| variable(arena, arity - 1 - field))
            .collect();
        let value = arena.apply_arguments(head, &fields);
        let actuals: Vec<_> = (0..count)
            .map(|position| {
                if position == *formal as usize {
                    value
                } else {
                    variable(arena, count - 1 - position + arity)
                }
            })
            .collect();
        goal = instantiate(arena, law.goal, &actuals);
        names.extend(script.field_names.iter().cloned());
        within = format!(
            " in the case `{}`",
            entries
                .get(constructor as usize)
                .map_or("?", |entry| entry.name.as_ref())
        );
    }
    if let (Some(case), LawProof::AppliedCases { cases, .. }) = (case, &law.proof)
        && let Some(branch) = cases.get(case)
    {
        goal = branch.goal;
        names.extend(branch.script.field_names.iter().cloned());
        within = format!(" in the case `{}`", branch.name);
    }
    let mut equality = render(arena, entries, goal, &names);
    // A field of a record is a projection of a tuple, which carries no name
    // to print, and an abstract type-parameter law states its goal over a
    // generic carrier. The clause as written says it, where there is one to quote.
    let abstract_carrier = matches!(
        arena.get(goal),
        Term::Id { ty, .. }
            if matches!(
                arena.get(ty),
                Term::Constant { declaration, .. }
                    if matches!(
                        entries.get(declaration as usize).map(|entry| &entry.kind),
                        Some(SignatureEntryKind::TypeParameter { .. })
                    )
            )
    );
    if (equality.contains('?') || abstract_carrier) && case.is_none() && !law.text.is_empty() {
        equality = law.text.to_string();
    }
    if law.text.is_empty() {
        format!(
            "cannot prove the law `{}` inherits from the requirement it satisfies{within}: {equality}",
            law.machine_name
        )
    } else {
        format!(
            "cannot prove ensures contract for `{}`{within}: {equality}",
            law.machine_name
        )
    }
}

/// A term of the signature in source spelling: a formal or field by name, a
/// declaration by name and its arguments, an equality as `core\Identity`.
pub(super) fn render(
    arena: &TermArena,
    entries: &[SignatureEntry],
    term: TermHandle,
    names: &[Box<str>],
) -> String {
    match arena.get(term) {
        Term::Variable(index) => names
            .len()
            .checked_sub(index as usize + 1)
            .and_then(|position| names.get(position))
            .map(ToString::to_string)
            .unwrap_or_else(|| "?".to_owned()),
        Term::Constant { declaration, .. } => entries
            .get(declaration as usize)
            .map_or_else(|| "?".to_owned(), |entry| entry.name.to_string()),
        Term::Apply { .. } => {
            let mut head = term;
            let mut arguments = Vec::new();
            while let Term::Apply { function, argument } = arena.get(head) {
                arguments.push(render(arena, entries, argument, names));
                head = function;
            }
            arguments.reverse();
            format!(
                "{}({})",
                render(arena, entries, head, names),
                arguments.join(", ")
            )
        }
        Term::Id { ty, left, right } => format!(
            "core\\Identity::<{}>({}, {})",
            render(arena, entries, ty, names),
            render(arena, entries, left, names),
            render(arena, entries, right, names)
        ),
        Term::Dummy
        | Term::Sort(_)
        | Term::Pi { .. }
        | Term::Lambda { .. }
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
        | Term::BoxEliminate { .. } => "?".to_owned(),
    }
}

impl Proving<'_> {
    /// A standalone pointwise proof can meet its premises under a strict goal.
    /// In a larger script each citation first meets its premises at the call.
    /// For an arrow conclusion, try its *statement* again with fresh inputs
    /// in place of trailing variables. The instance alone proves nothing
    /// about other inputs. Induction hypotheses stay at their smaller values.
    pub(super) fn cited_arrow(
        &mut self,
        context: &Context,
        frame: &Frame,
        evidence: &[TermHandle],
        citations: &[Citation],
    ) -> Option<TermHandle> {
        if matches!(self.arena.get(frame.goal), Term::Id { .. }) {
            return None;
        }
        let maximum = citations
            .iter()
            .map(|citation| citation.arguments.len())
            .max()?;
        let binders =
            arrow_binders(self.arena, context, frame.goal, maximum.try_into().ok()?).ok()?;
        if binders == 0 {
            return None;
        }
        for citation in citations {
            let Evidence::Statement(statement) = citation.evidence else {
                continue;
            };
            let Some(prefix) = citation.arguments.len().checked_sub(binders as usize) else {
                continue;
            };
            let (fixed, inputs) = citation.arguments.split_at(prefix);
            if !inputs
                .iter()
                .all(|&input| matches!(self.arena.get(input), Term::Variable(_)))
            {
                continue;
            }
            let arguments: Vec<_> = fixed
                .iter()
                .map(|&value| instantiate(self.arena, value, &frame.names))
                .collect();
            let head = constant(self.arena, statement);
            let row = self.arena.apply_arguments(head, &arguments);
            if let Ok(proof) = pointwise(
                self.arena,
                context,
                self.definitions,
                self.licenses,
                Pointwise {
                    goal: frame.goal,
                    hypotheses: evidence.to_vec(),
                    row,
                    binders,
                },
            ) {
                return Some(proof);
            }
        }
        None
    }
}
