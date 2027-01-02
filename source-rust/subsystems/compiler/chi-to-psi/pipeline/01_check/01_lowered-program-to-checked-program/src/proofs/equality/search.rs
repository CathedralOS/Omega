// Runs bounded bidirectional equality rewrite search (with ground Knuth-Bendix
// completion fallback and strict `Box`/`Squash` opening) to construct kernel
// proof terms.

use super::*;

/// Shared arena, typing context, definitions, and conversion budget for equality search.
pub(crate) struct EqualitySearchEnv<'a> {
    pub(crate) arena: &'a mut TermArena,
    pub(crate) context: &'a Context,
    pub(crate) definitions: &'a Definitions,
    pub(crate) conversion: &'a mut Budget,
}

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
    let mut env = EqualitySearchEnv {
        arena,
        context,
        definitions: &definitions,
        conversion,
    };
    prove_under(&mut env, goal, citations, &[], search_steps)
}

/// [`prove_licensed`] with no distributivity law.
pub(crate) fn prove_under(
    env: &mut EqualitySearchEnv<'_>,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: &[License],
    search_steps: usize,
) -> Result<TermHandle, SearchError> {
    prove_licensed(
        env,
        goal,
        citations,
        Licenses {
            operations: licenses,
            distributions: &[],
            index_expansion_terms: MAX_SUMMANDS,
        },
        search_steps,
    )
}

pub(super) struct ExpansionAttempts {
    offsets: Vec<u32>, // CSR offsets into `laws`; the first span is always `0..0` (no expansion).
    laws: Vec<Distribution>, // Flat buffer of distribution-law sets tried in order.
}

impl ExpansionAttempts {
    pub(super) fn iter(&self) -> impl Iterator<Item = &[Distribution]> {
        self.offsets
            .windows(2)
            .map(|span| &self.laws[span[0] as usize..span[1] as usize])
    }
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
) -> ExpansionAttempts {
    let mut offsets = vec![0u32, 0u32];
    let mut laws = Vec::new();
    if distributions.is_empty() {
        return ExpansionAttempts { offsets, laws };
    }
    let same = |left: &Distribution, right: &Distribution| {
        arena.structurally_equal(left.outer, right.outer)
            && arena.structurally_equal(left.inner, right.inner)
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
        laws.extend_from_slice(&one_way);
        offsets.push(u32::try_from(laws.len()).expect("expansion attempts fit in u32"));
        return ExpansionAttempts { offsets, laws };
    }
    laws.reserve(directions.len() * (one_way.len() + 1));
    for direction in &directions {
        laws.extend_from_slice(&one_way);
        laws.extend(
            distributions
                .iter()
                .copied()
                .filter(|law| same(law, direction)),
        );
        offsets.push(u32::try_from(laws.len()).expect("expansion attempts fit in u32"));
    }
    ExpansionAttempts { offsets, laws }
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
pub(crate) fn prove_licensed(
    env: &mut EqualitySearchEnv<'_>,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    search_steps: usize,
) -> Result<TermHandle, SearchError> {
    // The box of a strict statement is introduced from a proof of that
    // statement, and a squash is proved strictly (`squashed`).
    let head = weak_head_normalize(env.arena, env.context.signature(), goal, env.conversion)?;
    if let Term::Id { ty, left, right } = env.arena.get(head) {
        // Check a supplied equality before enumerating instances of every
        // universally quantified hypothesis. A named lemma can already prove
        // the goal by evaluation of its arguments or transparent definitions.
        let mut direct = Budget::new(
            env.conversion
                .remaining()
                .min(proof_admission::DEFAULT_CONVERSION_STEPS),
        );
        for &citation in citations.iter().rev() {
            match proof_admission::check_type(env.arena, env.context, citation, goal, &mut direct) {
                Ok(()) => return Ok(citation),
                Err(CoreError::StepCeiling) => break,
                Err(_) => {}
            }
        }
        // If both sides are already definitionally convertible in a small
        // kernel budget, `Refl` is both exact and minimal (avoiding bloated
        // rewrite terms over lifted quotient expressions).
        let mut refl_budget = Budget::new(env.conversion.remaining().min(4096));
        if proof_admission::convertible(env.arena, env.context, left, right, ty, &mut refl_budget)
            .unwrap_or(false)
        {
            return Ok(env.arena.insert(Term::Refl { ty, value: left }));
        }
    }
    match env.arena.get(head) {
        Term::Pi { domain, codomain } => {
            // A hypothesis about every index of a particular sequence is
            // already evidence for that entire statement. Keep the checked
            // term, including its bound indices and the actual sequence.
            for &citation in citations {
                let ty = infer_type(env.arena, env.context, citation, env.conversion)?;
                let ty =
                    weak_head_normalize(env.arena, env.context.signature(), ty, env.conversion)?;
                if env.arena.structurally_equal(ty, head) {
                    return Ok(citation);
                }
            }
            let remaining = search_steps
                .checked_sub(1)
                .ok_or(SearchError::Budget(BudgetLimit::SearchSteps))?;
            let lifted = citations
                .iter()
                .map(|&term| shift(env.arena, term, 0, 1))
                .collect::<Vec<_>>();
            let extended = env.context.extend(domain);
            let mut extended_env = EqualitySearchEnv {
                arena: env.arena,
                context: &extended,
                definitions: env.definitions,
                conversion: env.conversion,
            };
            let body = prove_licensed(&mut extended_env, codomain, &lifted, licenses, remaining)?;
            return Ok(env.arena.insert(Term::Lambda { domain, body }));
        }
        Term::Box { ty } => {
            let value = prove_licensed(env, ty, citations, licenses, search_steps)?;
            return Ok(env.arena.insert(Term::BoxIntro { ty, value }));
        }
        Term::Squash { ty } => {
            return squashed(env, head, ty, citations, licenses, search_steps);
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
        | Term::Constant { .. } => {}
    }
    const FOLDED_PASS_CONVERSION_STEPS: u32 = 32_768;
    const FOLDED_PASS_SEARCH_STEPS: usize = 16_384;

    let saved_mode = env.definitions.unfolding_mode();
    let saved_budget = env.conversion.remaining();
    let is_quotient_goal = env.definitions.has_quotient_wrappers()
        && env
            .definitions
            .is_quotient_equality_goal(env.arena, env.context.signature(), head);
    if is_quotient_goal {
        let folded_citations = env.definitions.filter_out_lift_beta(env.arena, citations);
        env.definitions.set_unfolding_mode(UnfoldingMode::FoldAll);
        let mut folded_all_budget =
            Budget::new(env.conversion.remaining().min(FOLDED_PASS_CONVERSION_STEPS));
        let mut folded_all_env = EqualitySearchEnv {
            arena: env.arena,
            context: env.context,
            definitions: env.definitions,
            conversion: &mut folded_all_budget,
        };
        let as_written = prove_as(
            &mut folded_all_env,
            head,
            &folded_citations,
            licenses,
            search_steps.min(FOLDED_PASS_SEARCH_STEPS),
        );
        env.definitions.set_unfolding_mode(saved_mode);
        match as_written {
            Err(SearchError::NoProof | SearchError::Budget(_)) => {}
            found => return found,
        }

        if env.definitions.abbreviates() {
            env.definitions
                .set_unfolding_mode(UnfoldingMode::FoldQuotientWrappers);
            let mut folded_quotients_budget =
                Budget::new(env.conversion.remaining().min(FOLDED_PASS_CONVERSION_STEPS));
            let mut folded_quotients_env = EqualitySearchEnv {
                arena: env.arena,
                context: env.context,
                definitions: env.definitions,
                conversion: &mut folded_quotients_budget,
            };
            let folded_quotients = prove_as(
                &mut folded_quotients_env,
                head,
                &folded_citations,
                licenses,
                search_steps.min(FOLDED_PASS_SEARCH_STEPS),
            );
            env.definitions.set_unfolding_mode(saved_mode);
            match folded_quotients {
                Err(SearchError::NoProof | SearchError::Budget(_)) => {}
                found => return found,
            }
        }

        if let Some(proof) =
            prove_sigma_pair_identity(env, head, citations, licenses, search_steps, saved_budget)
        {
            return Ok(proof);
        }
    }
    if env.definitions.abbreviates() {
        env.definitions
            .set_unfolding_mode(UnfoldingMode::FoldAbbreviations);
        let mut abbreviated_budget = Budget::new(env.conversion.remaining());
        let mut abbreviated_env = EqualitySearchEnv {
            arena: env.arena,
            context: env.context,
            definitions: env.definitions,
            conversion: &mut abbreviated_budget,
        };
        let as_written = prove_as(
            &mut abbreviated_env,
            head,
            citations,
            licenses,
            search_steps,
        );
        env.definitions.set_unfolding_mode(saved_mode);
        match as_written {
            Err(SearchError::NoProof | SearchError::Budget(_)) => {}
            found => return found,
        }
    }
    let result = prove_as(env, head, citations, licenses, search_steps);
    // A named mathematical function is transparent to the kernel even
    // when the rewrite search retains its application or exhausts its
    // normalization budget unfolding shared subterms. Reflexivity is
    // enough whenever the kernel computes both endpoints to the same term.
    if matches!(result, Err(SearchError::NoProof | SearchError::Budget(_)))
        && let Term::Id { ty, left, right } = env.arena.get(head)
    {
        let mut refl_budget = Budget::new(saved_budget);
        if proof_admission::convertible(env.arena, env.context, left, right, ty, &mut refl_budget)
            .unwrap_or(false)
        {
            return Ok(env.arena.insert(Term::Refl { ty, value: left }));
        }
        if !is_quotient_goal
            && let Some(proof) = prove_sigma_pair_identity(
                env,
                head,
                citations,
                licenses,
                search_steps,
                saved_budget,
            )
        {
            return Ok(proof);
        }
    }
    result
}

fn term_mentions_variable(arena: &TermArena, root: TermHandle, target_depth: u32) -> bool {
    let mut stack = vec![(root, target_depth)];
    while let Some((term, depth)) = stack.pop() {
        let node = arena.get(term);
        if let Term::Variable(index) = node {
            if index == depth {
                return true;
            }
            continue;
        }
        for (child, bound) in node.bound_children() {
            stack.push((child, depth + bound));
        }
    }
    false
}

/// Proves `Id ty left right` when `ty` weak-head normalizes to a non-dependent
/// `Sigma domain codomain` by recursively proving `Fst left = Fst right` and
/// `Snd left = Snd right` and combining them via kernel surjective pairing.
fn prove_sigma_pair_identity(
    env: &mut EqualitySearchEnv<'_>,
    head: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    search_steps: usize,
    saved_budget: u32,
) -> Option<TermHandle> {
    let remaining = search_steps.checked_sub(1)?;
    let Term::Id { ty, left, right } = env.arena.get(head) else {
        return None;
    };
    let mut ty_budget = Budget::new(saved_budget.min(4096));
    let normalized_ty =
        weak_head_normalize(env.arena, env.context.signature(), ty, &mut ty_budget).ok()?;
    let Term::Sigma { domain, codomain } = env.arena.get(normalized_ty) else {
        return None;
    };
    if term_mentions_variable(env.arena, codomain, 0) {
        return None;
    }
    let fst_left = env.arena.insert(Term::Fst { pair: left });
    let fst_right = env.arena.insert(Term::Fst { pair: right });
    let snd_left = env.arena.insert(Term::Snd { pair: left });
    let snd_right = env.arena.insert(Term::Snd { pair: right });
    let codomain_ty = infer_type(env.arena, env.context, snd_left, &mut ty_budget).ok()?;
    let fst_goal = env.arena.insert(Term::Id {
        ty: domain,
        left: fst_left,
        right: fst_right,
    });
    let snd_goal = env.arena.insert(Term::Id {
        ty: codomain_ty,
        left: snd_left,
        right: snd_right,
    });
    let mut fst_budget = Budget::new(saved_budget);
    let mut fst_env = EqualitySearchEnv {
        arena: env.arena,
        context: env.context,
        definitions: env.definitions,
        conversion: &mut fst_budget,
    };
    let fst_proof = prove_licensed(&mut fst_env, fst_goal, citations, licenses, remaining).ok()?;
    let mut snd_budget = Budget::new(saved_budget);
    let mut snd_env = EqualitySearchEnv {
        arena: env.arena,
        context: env.context,
        definitions: env.definitions,
        conversion: &mut snd_budget,
    };
    let snd_proof = prove_licensed(&mut snd_env, snd_goal, citations, licenses, remaining).ok()?;
    let rebuilt = env.arena.insert(Term::Pair {
        first: fst_left,
        second: snd_left,
    });
    let base = env.arena.insert(Term::Refl { ty, value: rebuilt });
    let var1 = env.arena.insert(Term::Variable(1));
    let ty_lifted = shift(env.arena, ty, 0, 2);
    let rebuilt_lifted = shift(env.arena, rebuilt, 0, 2);
    let snd_left_lifted = shift(env.arena, snd_left, 0, 2);
    let target1 = env.arena.insert(Term::Pair {
        first: var1,
        second: snd_left_lifted,
    });
    let conclusion1 = env.arena.insert(Term::Id {
        ty: ty_lifted,
        left: rebuilt_lifted,
        right: target1,
    });
    let step1 = Equality {
        carrier: domain,
        from: fst_left,
        to: fst_right,
        proof: fst_proof,
    }
    .eliminate(env.arena, conclusion1, base);
    let fst_right_lifted = shift(env.arena, fst_right, 0, 2);
    let target2 = env.arena.insert(Term::Pair {
        first: fst_right_lifted,
        second: var1,
    });
    let conclusion2 = env.arena.insert(Term::Id {
        ty: ty_lifted,
        left: rebuilt_lifted,
        right: target2,
    });
    let step2 = Equality {
        carrier: codomain_ty,
        from: snd_left,
        to: snd_right,
        proof: snd_proof,
    }
    .eliminate(env.arena, conclusion2, step1);
    Some(step2)
}

// Proves `Squash G`: a citation of that exact type proves it directly;
// otherwise we open the first strict (`Squash P` or `Box S`) citation in order
// so its witness stays under the strict goal and no relevant value escapes.
// Once no strict citations remain, we prove `G` and squash the result.
pub(super) fn squashed(
    env: &mut EqualitySearchEnv<'_>,
    goal: TermHandle,
    stated: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    search_steps: usize,
) -> Result<TermHandle, SearchError> {
    let mut opened = None;
    for (position, &citation) in citations.iter().enumerate() {
        let ty = infer_type(env.arena, env.context, citation, env.conversion)?;
        let ty = weak_head_normalize(env.arena, env.context.signature(), ty, env.conversion)?;
        if env.arena.structurally_equal(ty, goal) {
            return Ok(citation);
        }
        if opened.is_none() && matches!(env.arena.get(ty), Term::Squash { .. } | Term::Box { .. }) {
            opened = Some((position, ty));
        }
    }
    let Some((position, ty)) = opened else {
        let value = prove_licensed(env, stated, citations, licenses, search_steps)?;
        return Ok(env.arena.insert(Term::SquashIntro { ty: stated, value }));
    };
    let (Term::Squash { ty: inner } | Term::Box { ty: inner }) = env.arena.get(ty) else {
        unreachable!("the opened citation is strict");
    };
    let scrutinee = citations[position];
    let mut under: Vec<TermHandle> = citations
        .iter()
        .enumerate()
        .filter(|&(other, _)| other != position)
        .map(|(_, &citation)| shift(env.arena, citation, 0, 1))
        .collect();
    under.push(env.arena.insert(Term::Variable(0)));
    let lifted = shift(env.arena, goal, 0, 1);
    let extended = env.context.extend(inner);
    let mut extended_env = EqualitySearchEnv {
        arena: env.arena,
        context: &extended,
        definitions: env.definitions,
        conversion: env.conversion,
    };
    let witness = prove_licensed(&mut extended_env, lifted, &under, licenses, search_steps)?;
    let function = env.arena.insert(Term::Lambda {
        domain: inner,
        body: witness,
    });
    Ok(match env.arena.get(ty) {
        Term::Squash { .. } => env.arena.insert(Term::SquashEliminate {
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
            let motive = env.arena.insert(Term::Lambda {
                domain: ty,
                body: lifted,
            });
            env.arena.insert(Term::BoxEliminate {
                motive,
                body: function,
                scrutinee,
            })
        }
    })
}

/// One try of [`prove_licensed`], with abbreviations as `definitions` has
/// them.
pub(super) fn prove_as(
    env: &mut EqualitySearchEnv<'_>,
    goal: TermHandle,
    citations: &[TermHandle],
    licenses: Licenses<'_>,
    mut search_steps: usize,
) -> Result<TermHandle, SearchError> {
    let Term::Id { ty, left, right } = env.arena.get(goal) else {
        return Err(SearchError::NoProof);
    };
    let left = normal(
        env.arena,
        env.context,
        env.definitions,
        left,
        env.conversion,
    )?;
    let right = normal(
        env.arena,
        env.context,
        env.definitions,
        right,
        env.conversion,
    )?;
    let reflexivity = env.arena.insert(Term::Refl { ty, value: left });
    if env.arena.structurally_equal(left, right) {
        return Ok(reflexivity);
    }
    // A citation for every value (a dependent product of an equality) is
    // the equality at each value of its domain the goal names.
    let (stated_left, stated_right) = match env.arena.get(goal) {
        Term::Id { left, right, .. } => (left, right),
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
        | Term::Constant { .. } => unreachable!("the goal is an Identity"),
    };
    let instantiated = instances(
        env.arena,
        env.context,
        &[stated_left, stated_right, left, right],
        citations,
        env.conversion,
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
    let attempts = expansion_attempts(env.arena, licenses.distributions);
    for distributions in attempts.iter() {
        if !distributions.is_empty() {
            let expands = |arena: &TermArena, term| {
                distributions
                    .iter()
                    .any(|law| mentions(arena, law.outer, term))
            };
            let cited = rules.iter().flatten().any(|rule: &Equality| {
                expands(env.arena, rule.from) || expands(env.arena, rule.to)
            });
            if !cited && !expands(env.arena, left) && !expands(env.arena, right) {
                continue;
            }
        }
        let attempt_licenses = Licenses {
            operations: licenses.operations,
            distributions,
            index_expansion_terms: licenses.index_expansion_terms,
        };
        if exhausted.is_none() {
            match search(
                env,
                goal,
                citations,
                &mut rules,
                attempt_licenses,
                &mut search_steps,
            ) {
                Err(SearchError::NoProof) => {}
                Err(SearchError::Budget(limit)) => exhausted = Some(limit),
                found => return found,
            }
        }
        // The search tries every order of every rewrite (which a long
        // argument over large terms outgrows) and prunes expanding rules
        // `x -> f(x)` (which peak rewrites `a <- M -> b` need). Ground
        // completion rewrites the rules themselves and both sides of the
        // goal to one normal form.
        let Some(rules) = rules.as_deref() else {
            if let Some(limit) = exhausted {
                return Err(SearchError::Budget(limit));
            }
            continue;
        };
        if rules.is_empty() {
            continue;
        }
        let stated: Vec<Equality> = rules.iter().copied().step_by(2).collect();
        let mut steps = allowance;
        match completed(env, goal, &stated, attempt_licenses, &mut steps) {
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
        let value_type = infer_type(arena, context, proof, conversion)?;
        let value_type = weak_head_normalize(arena, context.signature(), value_type, conversion)?;
        if let Term::Pi { domain, .. } = arena.get(value_type) {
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
        let Ok(value_type) = infer_type(arena, context, term, conversion) else {
            continue;
        };
        let value_type = weak_head_normalize(arena, context.signature(), value_type, conversion)?;
        values.push((term, value_type));
    }
    let mut out = citations.to_vec();
    let mut applied = 0;
    while let Some((proof, domain)) = domains.pop() {
        for &(value, value_type) in &values {
            if applied >= INSTANCES {
                break;
            }
            if !arena.structurally_equal(value_type, domain) {
                continue;
            }
            applied += 1;
            let instance = arena.insert(Term::Apply {
                function: proof,
                argument: value,
            });
            let value_type = infer_type(arena, context, instance, conversion)?;
            let value_type =
                weak_head_normalize(arena, context.signature(), value_type, conversion)?;
            if let Term::Pi { domain, .. } = arena.get(value_type) {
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
pub(super) fn settled(
    env: &mut EqualitySearchEnv<'_>,
    licenses: Licenses<'_>,
    rules: &[Equality],
    mut at: Rewriting,
    (steps, ceiling): (&mut usize, usize),
) -> Result<Rewriting, SearchError> {
    let EqualitySearchEnv {
        arena,
        context,
        definitions,
        conversion,
    } = env;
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
        let (_, arrange) = rearrange_bounded(
            arena,
            licenses.operations,
            licenses.distributions,
            licenses.index_expansion_terms,
            at.term,
            steps,
            Some(ceiling),
        )?;
        // A single rearrangement can produce thousands of proof steps.
        // Stop the attempt once it exceeds its allowance, including when
        // the last step would otherwise finish the normal form.
        if arena.len() > ceiling {
            return Err(SearchError::NoProof);
        }
        for step in &arrange {
            at.step(arena, &step.slots, step.rule)?;
            if arena.len() > ceiling {
                return Err(SearchError::NoProof);
            }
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
pub(super) fn completed(
    env: &mut EqualitySearchEnv<'_>,
    goal: Goal,
    stated: &[Equality],
    licenses: Licenses<'_>,
    steps: &mut usize,
) -> Result<Option<TermHandle>, SearchError> {
    let EqualitySearchEnv {
        arena,
        context,
        definitions,
        conversion,
    } = env;
    let mut waiting: std::collections::VecDeque<Equality> = stated.iter().copied().collect();
    let mut rules: Vec<Equality> = Vec::new();
    let ceiling = arena.len().saturating_add(COMPLETION_TERMS);
    let settle = |arena: &mut TermArena,
                  rules: &[Equality],
                  at,
                  steps: &mut usize,
                  conversion: &mut Budget| {
        let mut settle_env = EqualitySearchEnv {
            arena,
            context,
            definitions,
            conversion,
        };
        settled(&mut settle_env, licenses, rules, at, (steps, ceiling))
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
pub(super) fn search(
    env: &mut EqualitySearchEnv<'_>,
    goal: Goal,
    citations: &[TermHandle],
    rules: &mut Option<Vec<Equality>>,
    licenses: Licenses<'_>,
    search_steps: &mut usize,
) -> Result<TermHandle, SearchError> {
    let EqualitySearchEnv {
        arena,
        context,
        definitions,
        conversion,
    } = env;
    let Licenses {
        operations: licenses,
        distributions,
        index_expansion_terms,
    } = licenses;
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
