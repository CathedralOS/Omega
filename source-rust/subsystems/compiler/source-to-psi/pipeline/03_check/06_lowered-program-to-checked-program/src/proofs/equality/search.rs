use super::*;

/// Citations are instantiated terms from the checked signature. Inferring
/// their types keeps both endpoints tied to the actual evidence supplied.
pub(crate) fn prove(
    arena: &mut TermArena,
    context: &Context,
    goal: TermHandle,
    citations: &[TermHandle],
    search_steps: usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let definitions = Definitions::plain(context);
    prove_under(
        arena,
        context,
        &definitions,
        goal,
        citations,
        &[],
        search_steps,
        conversion,
    )
}

/// [`prove_licensed`] with no distributivity law.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_under(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: &[License],
    search_steps: usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    prove_licensed(
        arena,
        context,
        definitions,
        goal,
        citations,
        Licenses {
            operations: licenses,
            distributions: &[],
            index_expansion_terms: MAX_SUMMANDS,
        },
        search_steps,
        conversion,
    )
}

/// The distributivity laws each attempt may expand products under, in the
/// order they are tried. The first attempt expands nothing, so a goal that
/// regrouping and reordering already prove gets the same proof it had
/// without the laws. When two operations each distribute over the other,
/// expanding both ways would undo itself, so each attempt takes one of the
/// two directions and every other law: neither law disables the other.
pub(super) fn expansion_attempts(
    arena: &TermArena,
    distributions: &[Distribution],
) -> Vec<Vec<Distribution>> {
    let mut attempts = vec![Vec::new()];
    if distributions.is_empty() {
        return attempts;
    }
    let same = |a: &Distribution, b: &Distribution| {
        arena.structurally_equal(a.outer, b.outer) && arena.structurally_equal(a.inner, b.inner)
    };
    let mutual = |law: &Distribution| {
        distributions.iter().any(|other| {
            arena.structurally_equal(other.outer, law.inner)
                && arena.structurally_equal(other.inner, law.outer)
        })
    };
    let one_way: Vec<_> = distributions
        .iter()
        .copied()
        .filter(|law| !mutual(law))
        .collect();
    let mut directions: Vec<Distribution> = Vec::new();
    for law in distributions.iter().filter(|law| mutual(law)) {
        if !directions.iter().any(|known| same(known, law)) {
            directions.push(*law);
        }
    }
    if directions.is_empty() {
        attempts.push(one_way);
        return attempts;
    }
    for direction in &directions {
        let mut attempt = one_way.clone();
        attempt.extend(
            distributions
                .iter()
                .copied()
                .filter(|law| same(law, direction)),
        );
        attempts.push(attempt);
    }
    attempts
}

/// Both sides of the goal and both endpoints of every citation are
/// normalized first. The search then rewrites one side with the citations,
/// beneath any term former and any binder. A term it reaches proves the goal
/// when it and the other side have one canonical form under the licensed
/// laws: products expanded under distributivity, then each operation's
/// operands regrouped and reordered. Every rewrite, a citation's or a law's,
/// is an identity elimination, so the result is one kernel term from the
/// left side to the right. The term is a candidate: the caller has the
/// kernel check it, once, with everything else it is part of.
///
/// Expansion is tried only after the search without it finds no proof, once
/// per entry of [`expansion_attempts`], and only when a product it could
/// expand appears in the goal or a citation. All attempts share
/// `search_steps`.
///
/// The whole is tried twice. First every definition that is not by cases is
/// left as its name, so a goal and its citations are compared as they were
/// written: `rat_gap(p, q)` stays three nodes. A proof that needs what such
/// a definition is defined as is not found that way, and the second try
/// unfolds them all.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_licensed(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    search_steps: usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    // The box of a strict statement is introduced from a proof of that
    // statement, and a squash is proved strictly (`squashed`).
    let head = weak_head_normalize(arena, context.signature(), goal, conversion)?;
    if matches!(arena.get(head), Term::Id { .. }) {
        // Check a supplied equality before enumerating instances of every
        // universally quantified hypothesis. A named lemma can already prove
        // the goal by evaluation of its arguments or transparent definitions.
        let mut direct = Budget::new(
            conversion
                .remaining()
                .min(proof_admission::DEFAULT_CONVERSION_STEPS),
        );
        for &citation in citations.iter().rev() {
            match proof_admission::check_type(arena, context, citation, goal, &mut direct) {
                Ok(()) => return Ok(citation),
                Err(CoreError::StepCeiling) => break,
                Err(_) => {}
            }
        }
    }
    match arena.get(head) {
        Term::Pi { domain, codomain } => {
            // A hypothesis about every index of a particular sequence is
            // already evidence for that entire statement. Keep the checked
            // term, including its bound indices and the actual sequence.
            for &citation in citations {
                let ty = infer_type(arena, context, citation, conversion)?;
                let ty = weak_head_normalize(arena, context.signature(), ty, conversion)?;
                if arena.structurally_equal(ty, head) {
                    return Ok(citation);
                }
            }
            let remaining = search_steps
                .checked_sub(1)
                .ok_or(SearchError::Budget(BudgetLimit::SearchSteps))?;
            let lifted = citations
                .iter()
                .map(|&term| shift(arena, term, 0, 1))
                .collect::<Vec<_>>();
            let body = prove_licensed(
                arena,
                &context.extend(domain),
                definitions,
                codomain,
                &lifted,
                licenses,
                remaining,
                conversion,
            )?;
            return Ok(arena.insert(Term::Lambda { domain, body }));
        }
        Term::Box { ty } => {
            let value = prove_licensed(
                arena,
                context,
                definitions,
                ty,
                citations,
                licenses,
                search_steps,
                conversion,
            )?;
            return Ok(arena.insert(Term::BoxIntro { ty, value }));
        }
        Term::Squash { ty } => {
            return squashed(
                arena,
                context,
                definitions,
                head,
                ty,
                citations,
                licenses,
                search_steps,
                conversion,
            );
        }
        _ => {}
    }
    if definitions.abbreviates() {
        definitions.2.set(true);
        let as_written = prove_as(
            arena,
            context,
            definitions,
            goal,
            citations,
            licenses,
            search_steps,
            conversion,
        );
        definitions.2.set(false);
        match as_written {
            Err(SearchError::NoProof | SearchError::Budget(_)) => {}
            found => return found,
        }
    }
    let result = prove_as(
        arena,
        context,
        definitions,
        head,
        citations,
        licenses,
        search_steps,
        conversion,
    );
    // A named mathematical function is transparent to the kernel even
    // when the rewrite search retains its application. Reflexivity is
    // enough whenever the kernel computes both endpoints to the same term.
    if matches!(result, Err(SearchError::NoProof))
        && let Term::Id { ty, left, right } = arena.get(head)
        && proof_admission::convertible(arena, context, left, right, ty, conversion)?
    {
        return Ok(arena.insert(Term::Refl { ty, value: left }));
    }
    result
}

/*
    A proof of `Squash G`. A citation of that very type proves it. Otherwise
    the first citation that is itself strict, a `Squash P` or a `Box S`, is
    opened: its eliminator targets the strict goal, so the witness inside is
    a citation only of the proof the goal is stated under, and no relevant
    value leaves it. Opening one never loses a proof, so the citations are
    opened in order, each once. With none left to open, a proof of `G` is
    squashed.
*/
#[allow(clippy::too_many_arguments)]
pub(super) fn squashed(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: TermHandle,
    stated: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    search_steps: usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let mut opened = None;
    for (position, &citation) in citations.iter().enumerate() {
        let ty = infer_type(arena, context, citation, conversion)?;
        let ty = weak_head_normalize(arena, context.signature(), ty, conversion)?;
        if arena.structurally_equal(ty, goal) {
            return Ok(citation);
        }
        if opened.is_none() && matches!(arena.get(ty), Term::Squash { .. } | Term::Box { .. }) {
            opened = Some((position, ty));
        }
    }
    let Some((position, ty)) = opened else {
        let value = prove_licensed(
            arena,
            context,
            definitions,
            stated,
            citations,
            licenses,
            search_steps,
            conversion,
        )?;
        return Ok(arena.insert(Term::SquashIntro { ty: stated, value }));
    };
    let (Term::Squash { ty: inner } | Term::Box { ty: inner }) = arena.get(ty) else {
        unreachable!("the opened citation is strict");
    };
    let scrutinee = citations[position];
    let mut under: Vec<TermHandle> = citations
        .iter()
        .enumerate()
        .filter(|&(other, _)| other != position)
        .map(|(_, &citation)| shift(arena, citation, 0, 1))
        .collect();
    under.push(arena.insert(Term::Variable(0)));
    let lifted = shift(arena, goal, 0, 1);
    let witness = prove_licensed(
        arena,
        &context.extend(inner),
        definitions,
        lifted,
        &under,
        licenses,
        search_steps,
        conversion,
    )?;
    let function = arena.insert(Term::Lambda {
        domain: inner,
        body: witness,
    });
    Ok(match arena.get(ty) {
        Term::Squash { .. } => arena.insert(Term::SquashElim {
            proposition: goal,
            function,
            scrutinee,
        }),
        _ => {
            let motive = arena.insert(Term::Lambda {
                domain: ty,
                body: lifted,
            });
            arena.insert(Term::BoxElim {
                motive,
                body: function,
                scrutinee,
            })
        }
    })
}

/// One try of [`prove_licensed`], with abbreviations as `definitions` has
/// them.
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_as(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    mut search_steps: usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let Term::Id { ty, left, right } = arena.get(goal) else {
        return Err(SearchError::NoProof);
    };
    let left = normal(arena, context, definitions, left, conversion)?;
    let right = normal(arena, context, definitions, right, conversion)?;
    let reflexivity = arena.insert(Term::Refl { ty, value: left });
    if arena.structurally_equal(left, right) {
        return Ok(reflexivity);
    }
    // A citation for every value (a dependent product of an equality) is
    // the equality at each value of its domain the goal names.
    let (stated_left, stated_right) = match arena.get(goal) {
        Term::Id { left, right, .. } => (left, right),
        _ => unreachable!("the goal is an Identity"),
    };
    let instantiated = instances(
        arena,
        context,
        &[stated_left, stated_right, left, right],
        citations,
        conversion,
    )?;
    let citations = instantiated.as_deref().unwrap_or(citations);
    let goal = Goal {
        stated: goal,
        ty,
        left,
        right,
        reflexivity,
    };
    let mut rules = None;
    // What the search may spend, kept for the rewriting that takes over when
    // the search has spent it.
    let allowance = search_steps;
    let mut exhausted: Option<BudgetLimit> = None;
    for distributions in expansion_attempts(arena, licenses.distributions) {
        if !distributions.is_empty() {
            let expands = |arena: &TermArena, term| {
                distributions
                    .iter()
                    .any(|law| mentions(arena, law.outer, term))
            };
            let cited = rules
                .iter()
                .flatten()
                .any(|rule: &Equality| expands(arena, rule.from) || expands(arena, rule.to));
            if !cited && !expands(arena, left) && !expands(arena, right) {
                continue;
            }
        }
        if exhausted.is_none() {
            match search(
                arena,
                context,
                definitions,
                goal,
                citations,
                &mut rules,
                licenses.operations,
                &distributions,
                licenses.index_expansion_terms,
                &mut search_steps,
                conversion,
            ) {
                Err(SearchError::NoProof) => continue,
                Err(SearchError::Budget(limit)) => exhausted = Some(limit),
                found => return found,
            }
        }
        // The search tries every order of every rewrite, which a long
        // argument over large terms outgrows. Rewriting both sides to one
        // normal form tries one order.
        let Some(rules) = rules.as_deref() else {
            return Err(SearchError::Budget(
                exhausted.unwrap_or(BudgetLimit::SearchSteps),
            ));
        };
        let stated: Vec<Equality> = rules.iter().copied().step_by(2).collect();
        let mut steps = allowance;
        match completed(
            arena,
            context,
            definitions,
            goal,
            &stated,
            licenses.operations,
            &distributions,
            licenses.index_expansion_terms,
            &mut steps,
            conversion,
        ) {
            Ok(Some(proof)) => return Ok(proof),
            Ok(None) | Err(SearchError::NoProof) => {}
            Err(error) => return Err(error),
        }
    }
    Err(match exhausted {
        Some(limit) => SearchError::Budget(limit),
        None => SearchError::NoProof,
    })
}

/// The most values a citation for every value is applied at.
pub(super) const INSTANCES: usize = 64;

/// The citations with each citation for every value, `p: (n: D) -> B`,
/// applied at every value of `D` that `terms` name outside a binder, and the
/// applications that are themselves for every value applied in turn. `None`
/// when no citation is for every value. A value is taken as it is written:
/// the instances an index a premise names needs, `n` or `5n`, are the ones
/// the goal names.
pub(super) fn instances(
    arena: &mut TermArena,
    context: &Context,
    terms: &[TermHandle],
    citations: &[TermHandle],
    conversion: &mut Budget,
) -> Result<Option<Vec<TermHandle>>, SearchError> {
    let mut domains = Vec::new();
    for &proof in citations {
        let ty = infer_type(arena, context, proof, conversion)?;
        let ty = weak_head_normalize(arena, context.signature(), ty, conversion)?;
        if let Term::Pi { domain, .. } = arena.get(ty) {
            domains.push((proof, domain));
        }
    }
    if domains.is_empty() {
        return Ok(None);
    }
    // Every closed subterm of the terms, each with its type, once.
    let mut values: Vec<(TermHandle, TermHandle)> = Vec::new();
    let mut pending: Vec<TermHandle> = terms.to_vec();
    while let Some(term) = pending.pop() {
        if values.len() >= INSTANCES {
            break;
        }
        pending.extend(
            arena
                .get(term)
                .bound_children()
                .filter(|&(_, bound)| bound == 0)
                .map(|(child, _)| child),
        );
        if values
            .iter()
            .any(|&(known, _)| arena.structurally_equal(known, term))
        {
            continue;
        }
        let Ok(ty) = infer_type(arena, context, term, conversion) else {
            continue;
        };
        let ty = weak_head_normalize(arena, context.signature(), ty, conversion)?;
        values.push((term, ty));
    }
    let mut out = citations.to_vec();
    let mut applied = 0;
    while let Some((proof, domain)) = domains.pop() {
        for &(value, ty) in &values {
            if applied >= INSTANCES {
                break;
            }
            if !arena.structurally_equal(ty, domain) {
                continue;
            }
            applied += 1;
            let instance = arena.insert(Term::Apply {
                function: proof,
                argument: value,
            });
            let ty = infer_type(arena, context, instance, conversion)?;
            let ty = weak_head_normalize(arena, context.signature(), ty, conversion)?;
            if let Term::Pi { domain, .. } = arena.get(ty) {
                domains.push((instance, domain));
            } else {
                out.push(instance);
            }
        }
    }
    Ok(Some(out))
}

/// Whether `left` is the larger term: more nodes, or as many and later in
/// [`order`]. A rewrite from the larger of two terms to the smaller cannot go
/// on for ever.
pub(super) fn larger(arena: &TermArena, left: TermHandle, right: TermHandle) -> bool {
    (size(arena, left), std::cmp::Ordering::Equal)
        .cmp(&(size(arena, right), order(arena, right, left)))
        == std::cmp::Ordering::Greater
}

/// The first subterm outside a binder, outermost first, that is the left
/// side of a rule: its slots and the rule.
pub(super) fn first_rewrite(
    arena: &TermArena,
    rules: &[Equality],
    term: TermHandle,
) -> Option<(Vec<usize>, Equality)> {
    let mut pending = vec![(term, Vec::new())];
    while let Some((focus, slots)) = pending.pop() {
        if let Some(&rule) = rules
            .iter()
            .find(|rule| arena.structurally_equal(rule.from, focus))
        {
            return Some((slots, rule));
        }
        let node = arena.get(focus);
        for (slot, (child, bound)) in node.bound_children().enumerate() {
            if bound == 0 {
                let mut inner = slots.clone();
                inner.push(slot);
                pending.push((child, inner));
            }
        }
    }
    None
}

/// Rewrite the term as far as the rules take it: computed, put in canonical
/// form under the licensed laws, and rewritten by the first rule that
/// applies, until none does. Each rule goes from a larger term to a smaller.
#[allow(clippy::too_many_arguments)]
pub(super) fn settled(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    rules: &[Equality],
    mut at: Rewriting,
    (steps, ceiling): (&mut usize, usize),
    conversion: &mut Budget,
) -> Result<Rewriting, SearchError> {
    loop {
        // Each rewrite copies the whole term into its proof, so the step
        // count alone does not bound the memory a growing term takes. Rules
        // that keep growing the term do not bring the two sides to one
        // normal form, so this completion has no proof to offer.
        if arena.len() > ceiling {
            return Err(SearchError::NoProof);
        }
        // As after any rewrite, the kernel converts the computed form.
        at.term = normal(arena, context, definitions, at.term, conversion)?;
        let (_, arrange) = rearrange(
            arena,
            licenses,
            distributions,
            index_expansion_terms,
            at.term,
            steps,
        )?;
        for step in &arrange {
            at.step(arena, &step.slots, step.rule)?;
        }
        let Some((slots, rule)) = first_rewrite(arena, rules, at.term) else {
            return Ok(at);
        };
        charge(steps)?;
        at.step(arena, &slots, rule)?;
    }
}

/// The most terms one completion may add to the arena. Rules that keep
/// growing the terms they rewrite would otherwise fill memory long before
/// they spend their steps (the Real quotient's `equal_classes_converge`
/// took more than 10 GB); the completions that prove the core library's
/// laws add far fewer.
pub(super) const COMPLETION_TERMS: usize = 1 << 22;

/// A proof of the goal by rewriting both of its sides to one normal form, or
/// `None` when their normal forms differ.
///
/// The cited equalities are between terms with no variable to fill in: each
/// is a citation at its arguments. Such a set always has rewrite rules that
/// decide it. Each equality is taken in turn with both sides rewritten by the
/// rules so far, and becomes a rule from its larger side to its smaller. A
/// rule whose left side the new rule rewrites is an equality again and is
/// taken later. The goal holds by these equalities when its two sides then
/// rewrite to the same term. Every rewrite is one of the cited equalities or
/// a licensed law, carried in the proof like any other.
#[allow(clippy::too_many_arguments)]
pub(super) fn completed(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: Goal,
    stated: &[Equality],
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    steps: &mut usize,
    conversion: &mut Budget,
) -> Result<Option<TermHandle>, SearchError> {
    let mut waiting: std::collections::VecDeque<Equality> = stated.iter().copied().collect();
    let mut rules: Vec<Equality> = Vec::new();
    let ceiling = arena.len().saturating_add(COMPLETION_TERMS);
    let settle = |arena: &mut TermArena,
                  rules: &[Equality],
                  at,
                  steps: &mut usize,
                  conversion: &mut Budget| {
        settled(
            arena,
            context,
            definitions,
            licenses,
            distributions,
            index_expansion_terms,
            rules,
            at,
            (steps, ceiling),
            conversion,
        )
    };
    while let Some(equality) = waiting.pop_front() {
        charge(steps)?;
        let carrier = equality.carrier;
        let forward = settle(
            arena,
            &rules,
            Rewriting {
                ty: carrier,
                origin: equality.from,
                term: equality.to,
                proof: equality.proof,
            },
            steps,
            conversion,
        )?;
        let turned = Equality {
            carrier,
            from: equality.from,
            to: forward.term,
            proof: forward.proof,
        }
        .reversed(arena);
        let both = settle(
            arena,
            &rules,
            Rewriting {
                ty: carrier,
                origin: turned.from,
                term: turned.to,
                proof: turned.proof,
            },
            steps,
            conversion,
        )?;
        if arena.structurally_equal(both.origin, both.term) {
            continue;
        }
        let mut rule = Equality {
            carrier,
            from: both.origin,
            to: both.term,
            proof: both.proof,
        };
        if larger(arena, rule.to, rule.from) {
            rule = rule.reversed(arena);
        }
        let (again, kept): (Vec<Equality>, Vec<Equality>) = rules.into_iter().partition(|known| {
            arena.structurally_equal(known.from, rule.from) || occurs(arena, rule.from, known.from)
        });
        waiting.extend(again);
        rules = kept;
        rules.push(rule);
    }
    let left = settle(
        arena,
        &rules,
        Rewriting {
            ty: goal.ty,
            origin: goal.left,
            term: goal.left,
            proof: goal.reflexivity,
        },
        steps,
        conversion,
    )?;
    let reflexivity = arena.insert(Term::Refl {
        ty: goal.ty,
        value: goal.right,
    });
    let right = settle(
        arena,
        &rules,
        Rewriting {
            ty: goal.ty,
            origin: goal.right,
            term: goal.right,
            proof: reflexivity,
        },
        steps,
        conversion,
    )?;
    if !arena.structurally_equal(left.term, right.term) {
        return Ok(None);
    }
    // `right = term` read backwards, then `left = term` carried along it to
    // `left = right`.
    let back = Equality {
        carrier: goal.ty,
        from: goal.right,
        to: right.term,
        proof: right.proof,
    }
    .reversed(arena);
    let carrier = shift(arena, goal.ty, 0, 2);
    let start = shift(arena, goal.left, 0, 2);
    let end = arena.insert(Term::Variable(1));
    let conclusion = arena.insert(Term::Id {
        ty: carrier,
        left: start,
        right: end,
    });
    Ok(Some(back.eliminate(arena, conclusion, left.proof)))
}

/// The goal as stated, its two sides normalized, and the proof that its left
/// side is itself.
#[derive(Clone, Copy)]
pub(super) struct Goal {
    pub(super) stated: TermHandle,
    pub(super) ty: TermHandle,
    pub(super) left: TermHandle,
    pub(super) right: TermHandle,
    pub(super) reflexivity: TermHandle,
}

/// One attempt of [`prove_licensed`] under one set of distributivity laws.
/// The citations' rewrite rules are built on the first attempt that needs
/// them and kept in `rules` for the others.
#[allow(clippy::too_many_arguments)]
pub(super) fn search(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    goal: Goal,
    citations: &[TermHandle],
    rules: &mut Option<Vec<Equality>>,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    search_steps: &mut usize,
    conversion: &mut Budget,
) -> Result<TermHandle, SearchError> {
    let Goal {
        stated: stated_goal,
        ty,
        left,
        right,
        reflexivity,
    } = goal;
    let (canonical, from_right) = rearrange(
        arena,
        licenses,
        distributions,
        index_expansion_terms,
        right,
        search_steps,
    )?;
    // Whether the reached term closes the goal: rearrange it, then undo the
    // right side's rearrangement from the shared canonical form.
    let close = |arena: &mut TermArena,
                 term: TermHandle,
                 base: TermHandle,
                 search_steps: &mut usize|
     -> Result<Option<TermHandle>, SearchError> {
        if arena.structurally_equal(term, right) {
            return Ok(Some(base));
        }
        if licenses.is_empty() && distributions.is_empty() {
            return Ok(None);
        }
        let (reached, forward) = rearrange(
            arena,
            licenses,
            distributions,
            index_expansion_terms,
            term,
            search_steps,
        )?;
        if !arena.structurally_equal(reached, canonical) {
            return Ok(None);
        }
        let (mut term, mut proof) = (term, base);
        for step in &forward {
            (term, proof) = rewrite(arena, ty, left, term, proof, &step.slots, step.rule)?;
        }
        for step in from_right.iter().rev() {
            let back = step.rule.reversed(arena);
            (term, proof) = rewrite(arena, ty, left, term, proof, &step.slots, back)?;
        }
        Ok(Some(proof))
    };
    if let Some(proof) = close(arena, left, reflexivity, search_steps)? {
        return Ok(proof);
    }
    if rules.is_none() {
        let mut built = Vec::new();
        for &proof in citations {
            charge(search_steps)?;
            let inferred = infer_type(arena, context, proof, conversion)?;
            let head = weak_head_normalize(arena, context.signature(), inferred, conversion)?;
            if let Term::Id {
                ty: carrier,
                left: from,
                right: to,
            } = arena.get(head)
            {
                // The equality as stated, then what injectivity gives from it,
                // down to the fields of fields.
                let mut stated = vec![Equality {
                    carrier,
                    from: normal(arena, context, definitions, from, conversion)?,
                    to: normal(arena, context, definitions, to, conversion)?,
                    proof,
                }];
                let mut next = 0;
                while let Some(&equality) = stated.get(next) {
                    next += 1;
                    charge(search_steps)?;
                    stated.extend(definitions.injective(arena, equality));
                    stated.extend(paired(arena, context, equality, conversion));
                }
                for equality in stated {
                    if let Some(proof) = definitions.absurd(arena, equality, stated_goal) {
                        return Ok(proof);
                    }
                    built.extend([equality, equality.reversed(arena)]);
                }
            }
        }
        *rules = Some(built);
    }
    let rules = match rules.as_deref() {
        Some(rules) if !rules.is_empty() => rules,
        _ => return Err(SearchError::NoProof),
    };
    // A rule is never used in the direction that puts its own left side
    // inside its right side: `x` to `plus(x, Zero)` applies again to its own
    // result, without end. Its other direction stays, and because both sides
    // of the goal are rewritten toward each other, a goal that needs the
    // larger term on one side still meets it from that side.
    let usable: Vec<Equality> = rules
        .iter()
        .copied()
        .filter(|rule| !occurs(arena, rule.from, rule.to))
        .collect();
    // Under a licensed operation a rule also applies to some of the operands
    // of a longer chain ([`exchange`]). Each rule is kept with its left side
    // in canonical form, whose operands are what a chain must contain.
    let mut arranged = Vec::new();
    if licenses
        .iter()
        .any(|license| license.commutes.is_some() && license.associates.is_some())
    {
        for &rule in &usable {
            let (stated, _) = rearrange(
                arena,
                licenses,
                distributions,
                index_expansion_terms,
                rule.from,
                search_steps,
            )?;
            arranged.push((rule, stated));
        }
    }
    // The terms reached from the left side and from the right side, each
    // with the proof that its side equals it. The smallest term reached so
    // far, from either side, is rewritten next.
    let right_reflexivity = arena.insert(Term::Refl { ty, value: right });
    let mut reached = [vec![(left, reflexivity)], vec![(right, right_reflexivity)]];
    let mut waiting = vec![
        (size(arena, left), 0usize, 0usize),
        (size(arena, right), 1, 0),
    ];
    while let Some(at) = (0..waiting.len()).min_by_key(|&at| waiting[at]) {
        let (_, side, index) = waiting.swap_remove(at);
        let (current, base) = reached[side][index];
        let origin = if side == 0 { left } else { right };
        // Every term one rewrite of `current` reaches, with the proof that
        // its side of the goal equals it.
        let mut found = Vec::new();
        let mut pending = vec![(current, Vec::new(), 0u32)];
        while let Some((focus, path, depth)) = pending.pop() {
            for &rule in &usable {
                charge(search_steps)?;
                // A citation is stated outside every binder the focus is under.
                if !arena.structurally_equal_shifted(rule.from, focus, depth) {
                    continue;
                }
                let replacement = shift(arena, rule.to, 0, depth);
                let rewritten = plug(arena, &path, replacement, 0);
                // The rewrite may have put a case where a function dispatches.
                // The kernel converts the computed form, so the proof of the
                // rewritten term is a proof of it too.
                let rewritten = normal(arena, context, definitions, rewritten, conversion)?;
                let destination = arena.insert(Term::Variable(depth + 1));
                let under_binders = plug(arena, &path, destination, 2);
                let carrier = shift(arena, ty, 0, 2);
                let start = shift(arena, origin, 0, 2);
                let conclusion = arena.insert(Term::Id {
                    ty: carrier,
                    left: start,
                    right: under_binders,
                });
                found.push((rewritten, rule.eliminate(arena, conclusion, base)));
            }
            let node = arena.get(focus);
            for (slot, (child, bound)) in node.bound_children().enumerate() {
                let mut inner = path.clone();
                inner.push(Surrounding {
                    parent: focus,
                    slot,
                    depth,
                });
                pending.push((child, inner, depth + bound));
            }
        }
        if !arranged.is_empty() {
            let rewriting = Rewriting {
                ty,
                origin,
                term: current,
                proof: base,
            };
            found.extend(exchange(
                arena,
                context,
                definitions,
                licenses,
                distributions,
                index_expansion_terms,
                rewriting,
                &arranged,
                search_steps,
                conversion,
            )?);
        }
        for (rewritten, proof) in found {
            let mut seen = false;
            for &(known, _) in &reached[side] {
                charge(search_steps)?;
                if arena.structurally_equal(known, rewritten) {
                    seen = true;
                    break;
                }
            }
            if seen {
                continue;
            }
            if side == 0
                && let Some(proof) = close(arena, rewritten, proof, search_steps)?
            {
                return Ok(proof);
            }
            // The two sides meet at a term both have reached.
            let mut met = None;
            for &(known, known_proof) in &reached[1 - side] {
                charge(search_steps)?;
                if arena.structurally_equal(known, rewritten) {
                    met = Some(known_proof);
                    break;
                }
            }
            if let Some(met) = met {
                let (from_left, from_right) = if side == 0 {
                    (proof, met)
                } else {
                    (met, proof)
                };
                // `right = term` read backwards, then `left = term`
                // carried along it to `left = right`.
                let back = Equality {
                    carrier: ty,
                    from: right,
                    to: rewritten,
                    proof: from_right,
                }
                .reversed(arena);
                let carrier = shift(arena, ty, 0, 2);
                let start = shift(arena, left, 0, 2);
                let end = arena.insert(Term::Variable(1));
                let conclusion = arena.insert(Term::Id {
                    ty: carrier,
                    left: start,
                    right: end,
                });
                return Ok(back.eliminate(arena, conclusion, from_left));
            }
            waiting.push((size(arena, rewritten), side, reached[side].len()));
            reached[side].push((rewritten, proof));
        }
    }
    Err(SearchError::NoProof)
}
