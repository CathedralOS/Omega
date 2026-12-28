// Single-step `Operation` dispatcher for iterative type inference, checking, and conversion in `judgments`.

//! Single-step operation dispatch for iterative typing and conversion judgments.

use super::*;

pub(super) enum StepOutcome {
    Value(JudgmentValue),
    Next(Operation),
}

pub(super) fn try_infer_known(
    arena: &mut TermArena,
    context: &Context,
    inferred_types: &mut InferredTypes,
    term: TermHandle,
) -> Option<TermHandle> {
    if let Some(ty) = try_infer_trivial_leaf(arena, context, term) {
        return Some(ty);
    }
    let scope = inferred_types.scope_for_term(arena, context, term);
    inferred_types.get(scope, term)
}

fn try_known_sort(
    arena: &mut TermArena,
    context: &Context,
    inferred_types: &mut InferredTypes,
    term: TermHandle,
) -> Option<TermHandle> {
    let type_term = try_infer_known(arena, context, inferred_types, term)?;
    matches!(arena.node(type_term), Term::Sort(_)).then_some(type_term)
}

pub(super) fn step_operation(
    arena: &mut TermArena,
    context: &mut Context,
    stack: &mut JudgmentStack,
    inferred_types: &mut InferredTypes,
    current: Operation,
    budget: &mut Budget,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<StepOutcome, CoreError> {
    let JudgmentStack { pending, spines } = stack;
    let value = match current {
        Operation::CheckConversion(query) => {
            pending.push(Pending::ConversionType(query));
            return Ok(StepOutcome::Next(Operation::Infer(query.shared_type)));
        }
        Operation::Convert(query) => {
            if query.terms.left == query.terms.right {
                JudgmentValue::Converted(true)
            } else if let Term::Sort(
                Sort::Type(crate::term::Level::Constant(level))
                | Sort::Strict(crate::term::Level::Constant(level)),
            ) = arena.node(query.shared_type)
                && *level < u32::MAX
            {
                // A closed constant universe always has type `Type(level + 1)`,
                // which is never strict and cannot fail level checking.
                let prefix = context.bindings.len();
                match comparison::Work::start_non_strict(
                    arena,
                    context,
                    query,
                    budget,
                    caller_retained,
                )? {
                    comparison::Step::Infer { term, next } => {
                        pending.push(Pending::ConversionScope { prefix });
                        pending.push(Pending::Conversion(next));
                        return Ok(StepOutcome::Next(Operation::Infer(term)));
                    }
                    comparison::Step::Compare { query, next } => {
                        pending.push(Pending::ConversionScope { prefix });
                        if let Some(next) = next {
                            pending.push(Pending::Conversion(next));
                        }
                        return Ok(StepOutcome::Next(Operation::Convert(query)));
                    }
                    comparison::Step::Complete(equal) => {
                        context.bindings.truncate(prefix);
                        JudgmentValue::Converted(equal)
                    }
                }
            } else {
                pending.push(Pending::ConversionScope {
                    prefix: context.bindings.len(),
                });
                pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));
                return Ok(StepOutcome::Next(Operation::Infer(query.shared_type)));
            }
        }
        Operation::Check { term, expected } => {
            if let Some(sort) = try_known_sort(arena, context, inferred_types, expected) {
                return Ok(StepOutcome::Next(Operation::CheckFormed {
                    term,
                    expected,
                    sort: Some(sort),
                }));
            }
            pending.push(Pending::CheckExpected { term, expected });
            return Ok(StepOutcome::Next(Operation::Infer(expected)));
        }
        Operation::CheckFormed {
            term,
            expected,
            sort,
        } => {
            match *arena.node(term) {
                Term::Pair { first, second } => {
                    let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
                    if let Term::Sigma { domain, codomain } = *arena.node(head) {
                        let prefix = context.bindings.len();
                        pending.push(Pending::CheckScope { prefix });
                        pending.push(Pending::CheckPairSecond {
                            first,
                            second,
                            codomain,
                            prefix,
                        });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: first,
                            expected: domain,
                            sort: None,
                        }));
                    }
                }
                Term::Lambda { domain, body } => {
                    let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
                    if let Term::Pi {
                        domain: expected_domain,
                        codomain,
                    } = *arena.node(head)
                    {
                        pending.push(Pending::CheckScope {
                            prefix: context.bindings.len(),
                        });
                        if context.has_checked_environment() && domain == expected_domain {
                            context.bindings.push(domain);
                            return Ok(StepOutcome::Next(Operation::CheckFormed {
                                term: body,
                                expected: codomain,
                                sort: None,
                            }));
                        }
                        pending.push(Pending::CheckLambdaDomain {
                            domain,
                            body,
                            expected_domain,
                            codomain,
                        });
                        return Ok(StepOutcome::Next(Operation::Infer(expected_domain)));
                    }
                }
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Pi { .. }
                | Term::Apply { .. }
                | Term::Sigma { .. }
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::CaseTwo { .. }
                | Term::Id { .. }
                | Term::Refl { .. }
                | Term::IdElim { .. }
                | Term::Empty
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. }
                | Term::Constant { .. } => {}
            }
            let expected_sort = if let Some(expected_sort) = sort {
                Some(expected_sort)
            } else if context.has_checked_environment() {
                None
            } else {
                return Ok(StepOutcome::Next(Operation::Check { term, expected }));
            };
            if try_infer_known(arena, context, inferred_types, term) == Some(expected) {
                return Ok(StepOutcome::Value(JudgmentValue::Checked));
            }
            pending.push(Pending::CheckActual {
                expected,
                expected_sort,
            });
            return Ok(StepOutcome::Next(Operation::Infer(term)));
        }
        Operation::Infer(term) => JudgmentValue::Inferred(match *arena.node(term) {
            Term::Pi { domain, codomain } => {
                if let Some(domain_sort) = try_known_sort(arena, context, inferred_types, domain) {
                    if arena.required_bindings(codomain) == Some(0)
                        && let Some(codomain_sort) =
                            try_known_sort(arena, context, inferred_types, codomain)
                    {
                        return Ok(StepOutcome::Value(JudgmentValue::Inferred(
                            super::inferred_frames::combine_formation_sorts(
                                arena,
                                Formation::Pi,
                                domain_sort,
                                codomain_sort,
                            ),
                        )));
                    }
                    let prefix = context.bindings.len();
                    context.bindings.push(domain);
                    pending.push(Pending::FormationCodomain {
                        formation: Formation::Pi,
                        codomain,
                        domain_sort,
                        prefix,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(codomain)));
                }
                pending.push(Pending::FormationDomain {
                    formation: Formation::Pi,
                    domain,
                    codomain,
                });
                return Ok(StepOutcome::Next(Operation::Infer(domain)));
            }
            Term::Sigma { domain, codomain } => {
                if let Some(domain_sort) = try_known_sort(arena, context, inferred_types, domain) {
                    if arena.required_bindings(codomain) == Some(0)
                        && let Some(codomain_sort) =
                            try_known_sort(arena, context, inferred_types, codomain)
                    {
                        return Ok(StepOutcome::Value(JudgmentValue::Inferred(
                            super::inferred_frames::combine_formation_sorts(
                                arena,
                                Formation::Sigma,
                                domain_sort,
                                codomain_sort,
                            ),
                        )));
                    }
                    let prefix = context.bindings.len();
                    context.bindings.push(domain);
                    pending.push(Pending::FormationCodomain {
                        formation: Formation::Sigma,
                        codomain,
                        domain_sort,
                        prefix,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(codomain)));
                }
                pending.push(Pending::FormationDomain {
                    formation: Formation::Sigma,
                    domain,
                    codomain,
                });
                return Ok(StepOutcome::Next(Operation::Infer(domain)));
            }
            Term::Squash { ty } => {
                pending.push(Pending::Layer {
                    layer: Layer::Squash,
                    domain: ty,
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::Box { ty } => {
                pending.push(Pending::Layer {
                    layer: Layer::Box,
                    domain: ty,
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::Lambda { domain, body } => {
                if try_known_sort(arena, context, inferred_types, domain).is_some() {
                    let prefix = context.bindings.len();
                    context.bindings.push(domain);
                    pending.push(Pending::LambdaBody { domain, prefix });
                    return Ok(StepOutcome::Next(Operation::Infer(body)));
                }
                pending.push(Pending::LambdaDomain { domain, body });
                return Ok(StepOutcome::Next(Operation::Infer(domain)));
            }
            Term::Pair { first, second } => {
                pending.push(Pending::PairFirst { second });
                return Ok(StepOutcome::Next(Operation::Infer(first)));
            }
            Term::Apply { function, argument } => {
                if let Term::Apply {
                    function: inner_fn,
                    argument: inner_arg,
                } = *arena.node(function)
                {
                    // Fast-path binary non-pair applications (e.g. `int_le`, `int_lt`,
                    // `int_add`, `int_sub`, `int_mul`, `int_eq_bool`) without touching
                    // `SpineBuffers` or probing `InferredTypes` for the head constant.
                    if context.has_checked_environment()
                        && !matches!(arena.node(inner_fn), Term::Apply { .. })
                        && !matches!(arena.node(inner_arg), Term::Pair { .. })
                        && !matches!(arena.node(argument), Term::Pair { .. })
                        && let Some(head_ty) = try_infer_trivial_leaf(arena, context, inner_fn)
                        && let Term::Pi {
                            domain: first_domain,
                            codomain: first_codomain,
                        } = *arena.node(head_ty)
                        && let Some(first_arg_ty) =
                            try_infer_trivial_leaf(arena, context, inner_arg)
                        && first_arg_ty == first_domain
                        && let Term::Pi {
                            domain: second_domain,
                            codomain: second_codomain,
                        } = *arena.node(first_codomain)
                    {
                        let expected_second = if arena.required_bindings(second_domain) == Some(0) {
                            second_domain
                        } else {
                            substitute(arena, second_domain, inner_arg)
                        };
                        if let Some(second_arg_ty) =
                            try_infer_trivial_leaf(arena, context, argument)
                            && second_arg_ty == expected_second
                        {
                            return Ok(StepOutcome::Value(JudgmentValue::Inferred(instantiate(
                                arena,
                                second_codomain,
                                &[inner_arg, argument],
                            ))));
                        }
                    }
                    let start = spines.args.len();
                    spines.args.push(argument);
                    spines.args.push(inner_arg);
                    let mut head = inner_fn;
                    let mut known_head_type = None;
                    let base_scope = inferred_types.is_base_scope(context);
                    let mut non_base_scope: Option<InferenceScope> = None;
                    while let Term::Apply {
                        function: next_fn,
                        argument: next_arg,
                    } = *arena.node(head)
                    {
                        let head_scope = if base_scope {
                            inferred_types.base_scope()
                        } else if arena.required_bindings(head) == Some(0) {
                            InferenceScope(0)
                        } else {
                            *non_base_scope.get_or_insert_with(|| inferred_types.scope(context))
                        };
                        if let Some(ty) = inferred_types.get(head_scope, head) {
                            known_head_type = Some(ty);
                            break;
                        }
                        spines.args.push(next_arg);
                        head = next_fn;
                    }
                    spines.args[start..].reverse();
                    let argument_count = spines.args.len() - start;
                    let state = ApplySpineState {
                        spine_root: term,
                        args_start: u32::try_from(start).expect("spine stack overflow"),
                        args_len: u32::try_from(argument_count).expect("spine length overflow"),
                        next_arg: 0,
                        applied_base: u32::try_from(start).expect("spine stack overflow"),
                    };
                    if let Some(head_ty) = known_head_type
                        .or_else(|| try_infer_trivial_leaf(arena, context, head))
                        .or_else(|| {
                            let head_scope = if base_scope {
                                inferred_types.base_scope()
                            } else if arena.required_bindings(head) == Some(0) {
                                InferenceScope(0)
                            } else {
                                *non_base_scope.get_or_insert_with(|| inferred_types.scope(context))
                            };
                            inferred_types.get(head_scope, head)
                        })
                    {
                        return advance_apply_spine(
                            arena,
                            context,
                            pending,
                            spines,
                            inferred_types,
                            state,
                            head_ty,
                            budget,
                        );
                    }
                    pending.push(Pending::ApplySpineHead { state });
                    return Ok(StepOutcome::Next(Operation::Infer(head)));
                }
                if let Some(fn_ty) = try_infer_known(arena, context, inferred_types, function)
                    && let Term::Pi { domain, codomain } = *arena.node(fn_ty)
                {
                    if matches!(arena.node(argument), Term::Pair { .. }) {
                        pending.push(Pending::ApplyPair { argument, codomain });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: argument,
                            expected: domain,
                            sort: None,
                        }));
                    }
                    if context.has_checked_environment() {
                        let known_argument_type = if let Some(ty) =
                            try_infer_trivial_leaf(arena, context, argument)
                        {
                            Some(ty)
                        } else {
                            let arg_scope = inferred_types.scope_for_term(arena, context, argument);
                            inferred_types.get(arg_scope, argument)
                        };
                        if let Some(arg_ty) = known_argument_type {
                            if arg_ty == domain {
                                return Ok(StepOutcome::Value(JudgmentValue::Inferred(
                                    substitute(arena, codomain, argument),
                                )));
                            }
                            if let Some(shared_type) =
                                try_infer_trivial_leaf(arena, context, domain)
                                && matches!(arena.node(shared_type), Term::Sort(_))
                            {
                                let query =
                                    comparison::Query::ordinary(arg_ty, domain, shared_type);
                                pending.push(Pending::Compared(Compared::Argument {
                                    domain,
                                    codomain,
                                    argument,
                                    argument_type: arg_ty,
                                }));
                                return Ok(StepOutcome::Next(Operation::Convert(query)));
                            }
                            pending.push(Pending::ApplyDomain {
                                domain,
                                codomain,
                                argument,
                                argument_type: arg_ty,
                            });
                            return Ok(StepOutcome::Next(Operation::Infer(domain)));
                        }
                    }
                    pending.push(Pending::ApplyArgument {
                        domain,
                        codomain,
                        argument,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(argument)));
                }
                pending.push(Pending::ApplyFunction { function, argument });
                return Ok(StepOutcome::Next(Operation::Infer(function)));
            }
            Term::Fst { pair } => {
                if let Some(pair_ty) = try_infer_known(arena, context, inferred_types, pair)
                    && let Term::Sigma { domain, .. } = *arena.node(pair_ty)
                {
                    return Ok(StepOutcome::Value(JudgmentValue::Inferred(domain)));
                }
                pending.push(Pending::Projection {
                    is_first: true,
                    pair,
                });
                return Ok(StepOutcome::Next(Operation::Infer(pair)));
            }
            Term::Snd { pair } => {
                if let Some(pair_ty) = try_infer_known(arena, context, inferred_types, pair)
                    && let Term::Sigma { codomain, .. } = *arena.node(pair_ty)
                {
                    let projected = arena.insert(Term::Fst { pair });
                    return Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                        arena, codomain, projected,
                    ))));
                }
                pending.push(Pending::Projection {
                    is_first: false,
                    pair,
                });
                return Ok(StepOutcome::Next(Operation::Infer(pair)));
            }
            Term::Id { ty, left, right } => {
                if let Some(sort) = try_known_sort(arena, context, inferred_types, ty)
                    && matches!(arena.node(sort), Term::Sort(Sort::Type(_)))
                {
                    let left_ok =
                        !matches!(arena.node(left), Term::Pair { .. } | Term::Lambda { .. })
                            && try_infer_known(arena, context, inferred_types, left) == Some(ty);
                    if left_ok {
                        if !matches!(arena.node(right), Term::Pair { .. } | Term::Lambda { .. })
                            && try_infer_known(arena, context, inferred_types, right) == Some(ty)
                        {
                            return Ok(StepOutcome::Value(JudgmentValue::Inferred(sort)));
                        }
                        pending.push(Pending::IdentityRight { sort });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: right,
                            expected: ty,
                            sort: Some(sort),
                        }));
                    }
                    pending.push(Pending::IdentityLeft { ty, right, sort });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: left,
                        expected: ty,
                        sort: Some(sort),
                    }));
                }
                pending.push(Pending::IdentityDomain {
                    ty,
                    use_kind: IdentityUse::Formation { left, right },
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::Refl { ty, value } => {
                if let Some(sort) = try_known_sort(arena, context, inferred_types, ty)
                    && matches!(arena.node(sort), Term::Sort(Sort::Type(_)))
                {
                    if !matches!(arena.node(value), Term::Pair { .. } | Term::Lambda { .. })
                        && try_infer_known(arena, context, inferred_types, value) == Some(ty)
                    {
                        return Ok(StepOutcome::Value(JudgmentValue::Inferred(arena.insert(
                            Term::Id {
                                ty,
                                left: value,
                                right: value,
                            },
                        ))));
                    }
                    pending.push(Pending::ReflexivityValue { ty, value });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: value,
                        expected: ty,
                        sort: Some(sort),
                    }));
                }
                pending.push(Pending::IdentityDomain {
                    ty,
                    use_kind: IdentityUse::Reflexivity { value },
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::SquashIntro { ty, value } => {
                pending.push(Pending::LayerDomain {
                    layer: Layer::Squash,
                    ty,
                    value,
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::BoxIntro { ty, value } => {
                pending.push(Pending::LayerDomain {
                    layer: Layer::Box,
                    ty,
                    value,
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::EmptyElim { ty, scrutinee } => {
                pending.push(Pending::EmptyTarget { ty, scrutinee });
                return Ok(StepOutcome::Next(Operation::Infer(ty)));
            }
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                let two = arena.insert_two();
                let use_idx = spines.push_motive_use(MotiveUse::Two {
                    zero_branch,
                    one_branch,
                    scrutinee,
                });
                if context.has_checked_environment()
                    && let Some(motive_ty) = try_infer_known(arena, context, inferred_types, motive)
                    && let Term::Pi { domain, codomain } = *arena.node(motive_ty)
                    && domain == two
                {
                    return super::compared::finish_motive_match(
                        arena, context, pending, spines, motive, domain, codomain, use_idx, budget,
                    );
                }
                pending.push(Pending::MotiveType {
                    motive,
                    scrutinee_type: two,
                    use_idx,
                });
                return Ok(StepOutcome::Next(Operation::Infer(motive)));
            }
            Term::BoxElim {
                motive,
                body,
                scrutinee,
            } => {
                pending.push(Pending::BoxScrutinee {
                    motive,
                    body,
                    scrutinee,
                });
                return Ok(StepOutcome::Next(Operation::Infer(scrutinee)));
            }
            Term::SquashElim {
                proposition,
                function,
                scrutinee,
            } => {
                pending.push(Pending::SquashScrutinee {
                    proposition,
                    function,
                    scrutinee,
                });
                return Ok(StepOutcome::Next(Operation::Infer(scrutinee)));
            }
            Term::IdElim {
                motive,
                base,
                endpoint,
                proof,
            } => {
                if let Some(proof_ty) = try_infer_known(arena, context, inferred_types, proof)
                    && let Term::Id {
                        ty,
                        left: fixed,
                        right: recorded,
                    } = *arena.node(proof_ty)
                {
                    let elim = spines.push_elimination(IdentityElimination {
                        motive,
                        base,
                        endpoint,
                        proof,
                        ty,
                        fixed,
                    });
                    pending.push(Pending::IdentityEndpoint { elim, recorded });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: endpoint,
                        expected: ty,
                        sort: None,
                    }));
                }
                pending.push(Pending::IdentityProof {
                    motive,
                    base,
                    endpoint,
                    proof,
                });
                return Ok(StepOutcome::Next(Operation::Infer(proof)));
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Constant { .. } => infer_leaf_type(arena, context, term)?,
        }),
    };
    Ok(StepOutcome::Value(value))
}
