use super::*;

/// Read both projections at the carrier, relation and levels of the checked
/// quotient definition. Unfolding the relation would lose its selected name.
pub(crate) fn projected_representatives(
    arena: &mut TermArena,
    signature: &Signature,
    quotient: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> Option<(proof_admission::QuotientFamily, [TermHandle; 2])> {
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
        declaration: proof_admission::QUOTIENT,
        levels,
    } = arena.get(head)
    else {
        return None;
    };
    let [carrier, relation] = arguments.as_slice() else {
        return None;
    };
    let family = proof_admission::QuotientFamily {
        levels: levels.try_into().ok()?,
        carrier: *carrier,
        relation: *relation,
    };
    let mut representative = |side| {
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
    };
    let pair = [representative(left)?, representative(right)?];
    Some((family, pair))
}

/// The operations whose operands this law's proof may regroup or reorder,
/// each with the laws that say so, and the distributivity laws it may expand
/// products under: the licenses stated before the law. That keeps a law out
/// of its own proof and keeps two laws from resting on each other. The search
/// puts each law it uses into the proof term, so a wrong license fails the
/// kernel's check and the certificate names every law the proof relied on.
pub(super) fn licenses(
    arena: &mut TermArena,
    declarations: &[Declaration],
    granted: &[OperandLicense],
    law: &Law,
) -> (Vec<License>, Vec<Distribution>, Vec<ConstantAlias>) {
    let mut found: Vec<(u32, License)> = Vec::new();
    let mut distributions: Vec<(u32, u32, bool, Distribution)> = Vec::new();
    let mut aliases: Vec<ConstantAlias> = Vec::new();
    for grant in granted
        .iter()
        .filter(|grant| grant.statement < law.statement)
    {
        let mut body = declarations[grant.statement as usize].ty;
        while let Term::Pi { codomain, .. } = arena.get(body) {
            body = codomain;
        }
        let Term::Id { ty: carrier, .. } = arena.get(body) else {
            continue;
        };
        let proved = constant(arena, grant.statement);
        if let OperandLaw::ConstantAlias {
            other,
            dummy_formals,
        } = grant.law
        {
            let from = constant(arena, grant.operation);
            if !aliases.iter().any(|known| {
                (arena.structurally_equal(known.from, from)
                    && arena.structurally_equal(known.to, other))
                    || (arena.structurally_equal(known.from, other)
                        && arena.structurally_equal(known.to, from))
            }) {
                aliases.push(ConstantAlias {
                    carrier,
                    from,
                    to: other,
                    law: proved,
                    dummy_formals,
                });
            }
            continue;
        }
        if let OperandLaw::Distributes {
            over,
            from_left,
            product_first,
        } = grant.law
        {
            // The first law stated for each pair of operations and side.
            if !distributions
                .iter()
                .any(|known| (known.0, known.1, known.2) == (grant.operation, over, from_left))
            {
                let outer = constant(arena, grant.operation);
                let inner = constant(arena, over);
                distributions.push((
                    grant.operation,
                    over,
                    from_left,
                    Distribution {
                        outer,
                        inner,
                        carrier,
                        law: proved,
                        from_left,
                        product_first,
                    },
                ));
            }
            continue;
        }
        let at = match found
            .iter()
            .position(|(operation, _)| *operation == grant.operation)
        {
            Some(at) => at,
            None => {
                let operation = constant(arena, grant.operation);
                found.push((
                    grant.operation,
                    License {
                        operation,
                        carrier,
                        associates: None,
                        commutes: None,
                        left_identity: None,
                        right_identity: None,
                    },
                ));
                found.len() - 1
            }
        };
        let license = &mut found[at].1;
        match grant.law {
            OperandLaw::Commutes => {
                license.commutes.get_or_insert(proved);
            }
            OperandLaw::Associates { left_nested_first } => {
                license
                    .associates
                    .get_or_insert((proved, left_nested_first));
            }
            OperandLaw::Identity {
                unit,
                from_left,
                applied_first,
            } => {
                let slot = if from_left {
                    &mut license.left_identity
                } else {
                    &mut license.right_identity
                };
                slot.get_or_insert(UnitLaw {
                    unit,
                    law: proved,
                    applied_first,
                });
            }
            OperandLaw::Distributes { .. } | OperandLaw::ConstantAlias { .. } => {}
        }
    }
    (
        found.into_iter().map(|(_, license)| license).collect(),
        distributions.into_iter().map(|(.., law)| law).collect(),
        aliases,
    )
}

/// What a case of a law may cite, as kernel terms of that case's context.
pub(super) struct Cited<'c> {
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
    pub(super) hypothesis: &'c dyn Fn(u32) -> Option<TermHandle>,
    /// The machine whose law each field's hypothesis is, when it is not
    /// `law` (`Frame::companions`).
    pub(super) companions: &'c [Option<symbols::SymbolHandle>],
}

impl Cited<'_> {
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
                        (self.hypothesis)(field).unwrap_or_else(|| self.arena.insert(Term::Dummy));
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
        // Each round admits every waiting citation whose premises the
        // evidence so far proves, until none waits or a round admits none.
        while !waiting.is_empty() {
            let mut refused = Vec::new();
            let before = evidence.len();
            let mut exhausted: Option<BudgetLimit> = None;
            for (mut term, goals, descent) in waiting {
                let mut proofs = Vec::with_capacity(goals.len());
                let mut spent = None;
                for &goal in &goals {
                    // A premise that waits on a later citation may run out
                    // of budget before it runs out of rewrites. Each search
                    // has a budget of its own, so that one cannot starve the
                    // premises after it.
                    match prove_licensed(
                        self.arena,
                        self.context,
                        self.definitions,
                        goal,
                        &evidence,
                        self.licenses,
                        SEARCH_STEPS,
                        &mut Budget::new(SEARCH_COMPUTING),
                    ) {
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
                    refused.push((term, goals, descent.map(|call| (call, spent))));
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
            waiting = refused
                .into_iter()
                .map(|(term, goals, descent)| (term, goals, descent.map(|(call, _)| call)))
                .collect();
        }
        Ok(evidence)
    }
}
