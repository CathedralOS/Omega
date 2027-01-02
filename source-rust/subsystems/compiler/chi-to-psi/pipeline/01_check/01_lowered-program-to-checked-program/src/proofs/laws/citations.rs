// Extracts quotient projections, collects prior operand licenses (`licenses`),
// and iteratively discharges cited law premises (`Cited::evidence`) within a
// case proof.

use super::*;

/// Extract the checked `QuotientFamily` (carrier, relation, levels) for a
/// declared quotient constant.
pub(crate) fn quotient_family(
    arena: &mut TermArena,
    signature: &Signature,
    scheme: proof_admission::QuotientScheme,
    quotient: TermHandle,
) -> Option<proof_admission::QuotientFamily> {
    let Term::Constant {
        declaration,
        levels,
    } = arena.get(quotient)
    else {
        return None;
    };
    let definition = signature.get(declaration)?;
    if levels.len() != definition.level_arity as usize {
        return None;
    }
    let mut body = definition.body?;
    if !levels.is_empty() {
        body = proof_admission::instantiate_levels(arena, body, &levels).ok()?;
    }
    let (head, arguments) = super::super::equality::spine(arena, body);
    let Term::Constant {
        declaration: head_declaration,
        levels,
    } = arena.get(head)
    else {
        return None;
    };
    if head_declaration != scheme.quotient {
        return None;
    }
    let [carrier, relation] = arguments.as_slice() else {
        return None;
    };
    Some(proof_admission::QuotientFamily {
        scheme,
        levels: levels.try_into().ok()?,
        carrier: *carrier,
        relation: *relation,
    })
}

/// If `side` weak-head-normalizes to `family.project(rep)`, return `rep`.
pub(crate) fn projected_representative(
    arena: &mut TermArena,
    signature: &Signature,
    family: &proof_admission::QuotientFamily,
    side: TermHandle,
) -> Option<TermHandle> {
    // A named projection can construct its checked representative before
    // taking the class. Unfold just to that projection's head.
    let side = proof_admission::weak_head_normalize(
        arena,
        signature,
        side,
        &mut Budget::new(SEARCH_COMPUTING),
    )
    .ok()?;
    let Term::Apply { argument, .. } = arena.get(side) else {
        return None;
    };
    let projected = family.project(arena, argument);
    arena
        .structurally_equal(projected, side)
        .then_some(argument)
}

/// Read both projections at the carrier, relation and levels of the checked
/// quotient definition. Unfolding the relation would lose its selected name.
pub(crate) fn projected_representatives(
    arena: &mut TermArena,
    signature: &Signature,
    scheme: proof_admission::QuotientScheme,
    quotient: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> Option<(proof_admission::QuotientFamily, [TermHandle; 2])> {
    let family = quotient_family(arena, signature, scheme, quotient)?;
    let pair = [
        projected_representative(arena, signature, &family, left)?,
        projected_representative(arena, signature, &family, right)?,
    ];
    Some((family, pair))
}

/// The operations whose operands this law's proof may regroup or reorder,
/// each with the laws that say so, and the distributivity laws it may expand
/// products under: the licenses stated before the law. That keeps a law out
/// of its own proof and keeps two laws from resting on each other. The search
/// puts each law it uses into the proof term, so a wrong license fails the
/// kernel's check and the proof evidence names every law the proof relied on.
pub(super) fn licenses(
    arena: &mut TermArena,
    declarations: &[Declaration],
    granted: &[OperandLicense],
    law: &Law,
) -> (Vec<License>, Vec<Distribution>) {
    let mut found: Vec<License> = Vec::new();
    let mut license_ops: Vec<u32> = Vec::new();
    let mut op_slots: Vec<u32> = if granted.len() > 8 && declarations.len() < u32::MAX as usize {
        vec![u32::MAX; declarations.len()]
    } else {
        Vec::new()
    };
    let mut distributions: Vec<Distribution> = Vec::new();
    let mut dist_keys: Vec<(u32, u32, bool)> = Vec::new();
    for grant in granted
        .iter()
        .filter(|grant| grant.statement < law.statement)
    {
        let Term::Pi {
            domain: carrier, ..
        } = arena.get(declarations[grant.statement as usize].ty)
        else {
            continue;
        };
        let proved = constant(arena, grant.statement);
        if let OperandLaw::Distributes {
            over,
            from_left,
            product_first,
        } = grant.law
        {
            // The first law stated for each pair of operations and side.
            let key = (grant.operation, over, from_left);
            if !dist_keys.contains(&key) {
                let outer = constant(arena, grant.operation);
                let inner = constant(arena, over);
                dist_keys.push(key);
                distributions.push(Distribution {
                    outer,
                    inner,
                    carrier,
                    law: proved,
                    from_left,
                    product_first,
                });
            }
            continue;
        }
        let existing = if let Some(&slot) = op_slots.get(grant.operation as usize) {
            (slot != u32::MAX).then_some(slot as usize)
        } else {
            license_ops
                .iter()
                .position(|&licensed_operation| licensed_operation == grant.operation)
        };
        let at = match existing {
            Some(at) => at,
            None => {
                let index = found.len();
                let operation = constant(arena, grant.operation);
                found.push(License {
                    operation,
                    carrier,
                    associates: None,
                    commutes: None,
                });
                if let Some(slot) = op_slots.get_mut(grant.operation as usize) {
                    *slot = index as u32;
                } else {
                    license_ops.push(grant.operation);
                }
                index
            }
        };
        let license = &mut found[at];
        match grant.law {
            OperandLaw::Commutes => {
                license.commutes.get_or_insert(proved);
            }
            OperandLaw::Associates { left_nested_first } => {
                license
                    .associates
                    .get_or_insert((proved, left_nested_first));
            }
            OperandLaw::Distributes { .. } => {}
        }
    }
    (found, distributions)
}

/// What a case of a law may cite, as kernel terms of that case's context.
pub(super) struct Cited<'c, H: Fn(u32) -> Option<TermHandle>> {
    pub(super) arena: &'c mut TermArena,
    pub(super) context: &'c Context,
    pub(super) definitions: &'c Definitions,
    pub(super) licenses: Licenses<'c>,
    pub(super) laws: &'c [Law],
    pub(super) law: &'c Law,
    /// Each formal of the law and then each field of the enclosing cases, as
    /// the context names them: what a citation's arguments are written over.
    pub(super) names: &'c [TermHandle],
    /// The proofs the case already has: the law's premises and what the
    /// enclosing cases cited.
    pub(super) held: Vec<TermHandle>,
    /// The induction hypothesis for a field, when the case has one.
    pub(super) hypothesis: &'c H,
    /// The machine whose law each field's hypothesis is, when it is not
    /// `law` (`Frame::companions`).
    pub(super) companions: &'c [Option<symbols::SymbolHandle>],
}

impl<H: Fn(u32) -> Option<TermHandle>> Cited<'_, H> {
    /// The equalities the case has: the law's premises as its hypotheses,
    /// then each citation. A cited law's premises are proved here, at the
    /// cited arguments, from the case's other evidence, in whatever order
    /// the body wrote its citations. A citation whose premise cannot be
    /// proved refuses the case: its law was cited where it does not apply.
    pub(super) fn evidence(
        self,
        citations: &[terminal_check_tables::mathematics::Citation],
    ) -> Result<Vec<TermHandle>, Uncited> {
        let mut evidence = self.held;
        let mut waiting = Vec::new();
        for citation in citations {
            let arguments: Vec<_> = citation
                .arguments
                .iter()
                .map(|&argument| instantiate(self.arena, argument, self.names))
                .collect();
            let (head, premises, actuals) = match citation.evidence {
                Evidence::Statement(cited) => {
                    let premises = self
                        .laws
                        .iter()
                        .find(|law| law.statement == cited)
                        .map_or(&[][..], |law| law.premises.as_slice());
                    (constant(self.arena, cited), premises, arguments.clone())
                }
                Evidence::Hypothesis { field, at: None }
                    if matches!(self.law.proof, LawProof::AppliedCases { .. })
                        && arguments.is_empty() =>
                {
                    let proof =
                        (self.hypothesis)(field).ok_or(Uncited::Search(SearchError::NoProof))?;
                    (proof, &[][..], Vec::new())
                }
                Evidence::Hypothesis { field, at } => {
                    // The law at a field: the field in the dispatched
                    // formal's place, the citation's arguments in the others'.
                    // At a field holding a function to the data, the law at
                    // the child `at` names: the field applied there. In a
                    // mutual block's induction it is the law of the member
                    // the field holds.
                    let cited = match self.companions.get(field as usize).copied().flatten() {
                        Some(machine) => self
                            .laws
                            .iter()
                            .find(|law| law.machine == machine)
                            .ok_or(Uncited::Search(SearchError::NoProof))?,
                        None => self.law,
                    };
                    let LawProof::Cases { formal, .. } = &cited.proof else {
                        return Err(Uncited::Search(SearchError::NoProof));
                    };
                    let count = self.law.formals.len();
                    let at = at.map(|at| instantiate(self.arena, at, self.names));
                    let child =
                        self.names
                            .get(count + field as usize)
                            .copied()
                            .map(|value| match at {
                                Some(argument) => self.arena.insert(Term::Apply {
                                    function: value,
                                    argument,
                                }),
                                None => value,
                            });
                    let mut others = arguments.iter().copied();
                    let actuals: Vec<_> = (0..cited.formals.len())
                        .map(|position| {
                            if position == *formal as usize {
                                child
                            } else {
                                others.next()
                            }
                        })
                        .collect::<Option<_>>()
                        .ok_or(Uncited::Search(SearchError::NoProof))?;
                    let mut hypothesis =
                        (self.hypothesis)(field).ok_or(Uncited::Search(SearchError::NoProof))?;
                    if let Some(argument) = at {
                        hypothesis = self.arena.insert(Term::Apply {
                            function: hypothesis,
                            argument,
                        });
                    }
                    (hypothesis, cited.premises.as_slice(), actuals)
                }
                // The law with one unit of fuel less, at any arguments. The
                // case with no fuel left has no such hypothesis: the goal
                // there must follow without it.
                Evidence::Fuel => match (self.hypothesis)(0) {
                    Some(hypothesis) => {
                        (hypothesis, self.law.premises.as_slice(), arguments.clone())
                    }
                    None => continue,
                },
            };
            let term = self.arena.apply_arguments(head, &arguments);
            let goals: Vec<_> = premises
                .iter()
                .map(|&premise| instantiate(self.arena, premise, &actuals))
                .collect();
            if goals.is_empty() {
                evidence.push(term);
            } else {
                waiting.push((term, goals, citation.descent));
            }
        }
        /// Fast first-pass budget for waiting-citation admission rounds so a
        /// citation waiting on a later citation fails fast instead of burning
        /// the full `SEARCH_STEPS` / `SEARCH_COMPUTING` budget on every
        /// intermediate round.
        const FAST_CITATION_STEPS: usize = 256;
        const FAST_CITATION_COMPUTING: u32 = 16_384;

        let mut waiting = waiting
            .into_iter()
            .map(|(term, goals, descent)| {
                let capacity = goals.len();
                (term, goals, Vec::with_capacity(capacity), descent)
            })
            .collect::<Vec<_>>();
        // Drain citations provable under a small budget first; only escalate
        // to the full search budget when a fast round makes no progress, and
        // reset to fast rounds whenever new evidence unlocks waiting entries.
        let mut full_budget_pass = false;
        while !waiting.is_empty() {
            let mut refused = Vec::new();
            let before = evidence.len();
            let mut exhausted: Option<BudgetLimit> = None;
            let (step_limit, computing_limit) = if full_budget_pass {
                (SEARCH_STEPS, SEARCH_COMPUTING)
            } else {
                (FAST_CITATION_STEPS, FAST_CITATION_COMPUTING)
            };
            for (mut term, goals, mut proofs, descent) in waiting {
                let mut spent = None;
                for &goal in &goals[proofs.len()..] {
                    // A premise that waits on a later citation may run out
                    // of budget before it runs out of rewrites. Each search
                    // has a budget of its own, so that one cannot starve the
                    // premises after it.
                    let mut budget = Budget::new(computing_limit);
                    let mut env = crate::equality::EqualitySearchEnv {
                        arena: self.arena,
                        context: self.context,
                        definitions: self.definitions,
                        conversion: &mut budget,
                    };
                    match prove_licensed(&mut env, goal, &evidence, self.licenses, step_limit) {
                        Ok(proof) => proofs.push(proof),
                        Err(SearchError::NoProof) => break,
                        Err(SearchError::Budget(limit)) => {
                            exhausted.get_or_insert(limit);
                            spent = Some(limit);
                            break;
                        }
                        Err(error) => return Err(Uncited::Search(error)),
                    }
                }
                if proofs.len() < goals.len() {
                    refused.push((term, goals, proofs, descent.map(|call| (call, spent))));
                    continue;
                }
                for proof in proofs {
                    term = self.arena.insert(Term::Apply {
                        function: term,
                        argument: proof,
                    });
                }
                evidence.push(term);
            }
            if evidence.len() == before {
                if !full_budget_pass {
                    full_budget_pass = true;
                    waiting = refused
                        .into_iter()
                        .map(|(term, goals, proofs, descent)| {
                            (term, goals, proofs, descent.map(|(call, _)| call))
                        })
                        .collect();
                    continue;
                }
                // A refused descent is reported at its call, ahead of any
                // other citation it leaves waiting.
                if let Some((call, spent)) = refused.iter().find_map(|(.., descent)| *descent) {
                    return Err(Uncited::Descent { call, spent });
                }
                return Err(match exhausted {
                    Some(limit) => Uncited::Search(SearchError::Budget(limit)),
                    None => Uncited::Premise,
                });
            }
            full_budget_pass = false;
            waiting = refused
                .into_iter()
                .map(|(term, goals, proofs, descent)| {
                    (term, goals, proofs, descent.map(|(call, _)| call))
                })
                .collect();
        }
        Ok(evidence)
    }
}
