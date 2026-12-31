// Single-step `Operation` dispatcher for iterative type inference, checking, and conversion in `judgments`.

//! Single-step operation dispatch for iterative typing and conversion judgments.

use super::*;
use crate::KernelTerm;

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
    matches!(arena.node(type_term), KernelTerm::Sort(_)).then_some(type_term)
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
            } else if let KernelTerm::Sort(
                crate::KernelSort::TypeConst(level) | crate::KernelSort::StrictConst(level),
            ) = arena.node(query.shared_type)
                && level < u32::MAX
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
            match arena.node(term) {
                KernelTerm::Pair { first, second } => {
                    let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
                    if let KernelTerm::Sigma { domain, codomain } = arena.node(head) {
                        let prefix = context.bindings.len();
                        pending.push(Pending::CheckScope { prefix });
                        pending.push(Pending::CheckPairSecond {
                            first: first.handle(),
                            second: second.handle(),
                            codomain: codomain.handle(),
                            prefix,
                        });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: first.handle(),
                            expected: domain.handle(),
                            sort: None,
                        }));
                    }
                }
                KernelTerm::Lambda { domain, body } => {
                    let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
                    if let KernelTerm::Pi {
                        domain: expected_domain,
                        codomain,
                    } = arena.node(head)
                    {
                        pending.push(Pending::CheckScope {
                            prefix: context.bindings.len(),
                        });
                        if context.has_checked_environment() && domain == expected_domain {
                            context.bindings.push(domain.handle());
                            return Ok(StepOutcome::Next(Operation::CheckFormed {
                                term: body.handle(),
                                expected: codomain.handle(),
                                sort: None,
                            }));
                        }
                        pending.push(Pending::CheckLambdaDomain {
                            domain: domain.handle(),
                            body: body.handle(),
                            expected_domain: expected_domain.handle(),
                            codomain: codomain.handle(),
                        });
                        return Ok(StepOutcome::Next(Operation::Infer(
                            expected_domain.handle(),
                        )));
                    }
                }
                KernelTerm::Dummy
                | KernelTerm::Variable(_)
                | KernelTerm::Sort(_)
                | KernelTerm::Pi { .. }
                | KernelTerm::Apply { .. }
                | KernelTerm::Sigma { .. }
                | KernelTerm::Fst { .. }
                | KernelTerm::Snd { .. }
                | KernelTerm::Two
                | KernelTerm::TwoZero
                | KernelTerm::TwoOne
                | KernelTerm::CaseTwo { .. }
                | KernelTerm::Id { .. }
                | KernelTerm::Refl { .. }
                | KernelTerm::IdEliminate { .. }
                | KernelTerm::Empty
                | KernelTerm::EmptyEliminate { .. }
                | KernelTerm::Squash { .. }
                | KernelTerm::SquashIntro { .. }
                | KernelTerm::SquashEliminate { .. }
                | KernelTerm::Box { .. }
                | KernelTerm::BoxIntro { .. }
                | KernelTerm::BoxEliminate { .. }
                | KernelTerm::Constant { .. } => {}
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
        Operation::Infer(term) => JudgmentValue::Inferred(match arena.node(term) {
            KernelTerm::Pi { domain, codomain } => {
                if let Some(domain_sort) =
                    try_known_sort(arena, context, inferred_types, domain.handle())
                {
                    if arena.required_bindings(codomain.handle()) == Some(0)
                        && let Some(codomain_sort) =
                            try_known_sort(arena, context, inferred_types, codomain.handle())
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
                    context.bindings.push(domain.handle());
                    pending.push(Pending::FormationCodomain {
                        formation: Formation::Pi,
                        codomain: codomain.handle(),
                        domain_sort,
                        prefix,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(codomain.handle())));
                }
                pending.push(Pending::FormationDomain {
                    formation: Formation::Pi,
                    domain: domain.handle(),
                    codomain: codomain.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(domain.handle())));
            }
            KernelTerm::Sigma { domain, codomain } => {
                if let Some(domain_sort) =
                    try_known_sort(arena, context, inferred_types, domain.handle())
                {
                    if arena.required_bindings(codomain.handle()) == Some(0)
                        && let Some(codomain_sort) =
                            try_known_sort(arena, context, inferred_types, codomain.handle())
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
                    context.bindings.push(domain.handle());
                    pending.push(Pending::FormationCodomain {
                        formation: Formation::Sigma,
                        codomain: codomain.handle(),
                        domain_sort,
                        prefix,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(codomain.handle())));
                }
                pending.push(Pending::FormationDomain {
                    formation: Formation::Sigma,
                    domain: domain.handle(),
                    codomain: codomain.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(domain.handle())));
            }
            KernelTerm::Squash { ty } => {
                pending.push(Pending::Layer {
                    layer: Layer::Squash,
                    domain: ty.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::Box { ty } => {
                pending.push(Pending::Layer {
                    layer: Layer::Box,
                    domain: ty.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::Lambda { domain, body } => {
                if try_known_sort(arena, context, inferred_types, domain.handle()).is_some() {
                    let prefix = context.bindings.len();
                    context.bindings.push(domain.handle());
                    pending.push(Pending::LambdaBody {
                        domain: domain.handle(),
                        prefix,
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(body.handle())));
                }
                pending.push(Pending::LambdaDomain {
                    domain: domain.handle(),
                    body: body.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(domain.handle())));
            }
            KernelTerm::Pair { first, second } => {
                pending.push(Pending::PairFirst {
                    second: second.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(first.handle())));
            }
            KernelTerm::Apply { function, argument } => {
                if let KernelTerm::Apply {
                    function: inner_fn,
                    argument: inner_arg,
                } = arena.node(function.handle())
                {
                    // Fast-path binary non-pair applications (e.g. `int_le`, `int_lt`,
                    // `int_add`, `int_sub`, `int_mul`, `int_eq_bool`) without touching
                    // `SpineBuffers` or probing `InferredTypes` for the head constant.
                    if context.has_checked_environment()
                        && !matches!(arena.node(inner_fn.handle()), KernelTerm::Apply { .. })
                        && !matches!(arena.node(inner_arg.handle()), KernelTerm::Pair { .. })
                        && !matches!(arena.node(argument.handle()), KernelTerm::Pair { .. })
                        && let Some(head_ty) =
                            try_infer_trivial_leaf(arena, context, inner_fn.handle())
                        && let KernelTerm::Pi {
                            domain: first_domain,
                            codomain: first_codomain,
                        } = arena.node(head_ty)
                        && let Some(first_arg_ty) =
                            try_infer_trivial_leaf(arena, context, inner_arg.handle())
                        && first_arg_ty == first_domain.handle()
                        && let KernelTerm::Pi {
                            domain: second_domain,
                            codomain: second_codomain,
                        } = arena.node(first_codomain.handle())
                    {
                        let expected_second =
                            if arena.required_bindings(second_domain.handle()) == Some(0) {
                                second_domain.handle()
                            } else {
                                substitute(arena, second_domain.handle(), inner_arg.handle())
                            };
                        if let Some(second_arg_ty) =
                            try_infer_trivial_leaf(arena, context, argument.handle())
                            && second_arg_ty == expected_second
                        {
                            return Ok(StepOutcome::Value(JudgmentValue::Inferred(instantiate(
                                arena,
                                second_codomain.handle(),
                                &[inner_arg.handle(), argument.handle()],
                            ))));
                        }
                    }
                    let start = spines.args.len();
                    spines.args.push(argument.handle());
                    spines.args.push(inner_arg.handle());
                    let mut head = inner_fn;
                    let mut known_head_type = None;
                    let base_scope = inferred_types.is_base_scope(context);
                    let mut non_base_scope: Option<InferenceScope> = None;
                    while let KernelTerm::Apply {
                        function: next_fn,
                        argument: next_arg,
                    } = arena.node(head.handle())
                    {
                        let head_scope = if base_scope {
                            inferred_types.base_scope()
                        } else if arena.required_bindings(head.handle()) == Some(0) {
                            InferenceScope(0)
                        } else {
                            *non_base_scope.get_or_insert_with(|| inferred_types.scope(context))
                        };
                        if let Some(ty) = inferred_types.get(head_scope, head.handle()) {
                            known_head_type = Some(ty);
                            break;
                        }
                        spines.args.push(next_arg.handle());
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
                        .or_else(|| try_infer_trivial_leaf(arena, context, head.handle()))
                        .or_else(|| {
                            let head_scope = if base_scope {
                                inferred_types.base_scope()
                            } else if arena.required_bindings(head.handle()) == Some(0) {
                                InferenceScope(0)
                            } else {
                                *non_base_scope.get_or_insert_with(|| inferred_types.scope(context))
                            };
                            inferred_types.get(head_scope, head.handle())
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
                    return Ok(StepOutcome::Next(Operation::Infer(head.handle())));
                }
                if let Some(fn_ty) =
                    try_infer_known(arena, context, inferred_types, function.handle())
                    && let KernelTerm::Pi { domain, codomain } = arena.node(fn_ty)
                {
                    if matches!(arena.node(argument.handle()), KernelTerm::Pair { .. }) {
                        pending.push(Pending::ApplyPair {
                            argument: argument.handle(),
                            codomain: codomain.handle(),
                        });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: argument.handle(),
                            expected: domain.handle(),
                            sort: None,
                        }));
                    }
                    if context.has_checked_environment() {
                        let known_argument_type = if let Some(ty) =
                            try_infer_trivial_leaf(arena, context, argument.handle())
                        {
                            Some(ty)
                        } else {
                            let arg_scope =
                                inferred_types.scope_for_term(arena, context, argument.handle());
                            inferred_types.get(arg_scope, argument.handle())
                        };
                        if let Some(arg_ty) = known_argument_type {
                            if arg_ty == domain.handle() {
                                return Ok(StepOutcome::Value(JudgmentValue::Inferred(
                                    substitute(arena, codomain.handle(), argument.handle()),
                                )));
                            }
                            if let Some(shared_type) =
                                try_infer_trivial_leaf(arena, context, domain.handle())
                                && matches!(arena.node(shared_type), KernelTerm::Sort(_))
                            {
                                let query = comparison::Query::ordinary(
                                    arg_ty,
                                    domain.handle(),
                                    shared_type,
                                );
                                pending.push(Pending::Compared(Compared::Argument {
                                    application: term,
                                    domain: domain.handle(),
                                    codomain: codomain.handle(),
                                    argument: argument.handle(),
                                    argument_type: arg_ty,
                                }));
                                return Ok(StepOutcome::Next(Operation::Convert(query)));
                            }
                            pending.push(Pending::ApplyDomain {
                                application: term,
                                domain: domain.handle(),
                                codomain: codomain.handle(),
                                argument: argument.handle(),
                                argument_type: arg_ty,
                            });
                            return Ok(StepOutcome::Next(Operation::Infer(domain.handle())));
                        }
                    }
                    pending.push(Pending::ApplyArgument {
                        application: term,
                        domain: domain.handle(),
                        codomain: codomain.handle(),
                        argument: argument.handle(),
                    });
                    return Ok(StepOutcome::Next(Operation::Infer(argument.handle())));
                }
                pending.push(Pending::ApplyFunction {
                    application: term,
                    function: function.handle(),
                    argument: argument.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(function.handle())));
            }
            KernelTerm::Fst { pair } => {
                if let Some(pair_ty) =
                    try_infer_known(arena, context, inferred_types, pair.handle())
                    && let KernelTerm::Sigma { domain, .. } = arena.node(pair_ty)
                {
                    return Ok(StepOutcome::Value(JudgmentValue::Inferred(domain.handle())));
                }
                pending.push(Pending::Projection {
                    is_first: true,
                    pair: pair.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(pair.handle())));
            }
            KernelTerm::Snd { pair } => {
                if let Some(pair_ty) =
                    try_infer_known(arena, context, inferred_types, pair.handle())
                    && let KernelTerm::Sigma { codomain, .. } = arena.node(pair_ty)
                {
                    let projected = arena.insert(Term::Fst {
                        pair: pair.handle(),
                    });
                    return Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                        arena,
                        codomain.handle(),
                        projected,
                    ))));
                }
                pending.push(Pending::Projection {
                    is_first: false,
                    pair: pair.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(pair.handle())));
            }
            KernelTerm::Id { ty, left, right } => {
                if let Some(sort) = try_known_sort(arena, context, inferred_types, ty.handle())
                    && matches!(
                        arena.node(sort),
                        KernelTerm::Sort(
                            crate::KernelSort::TypeConst(_)
                                | crate::KernelSort::TypeParam(_)
                                | crate::KernelSort::TypeComplex(_)
                        )
                    )
                {
                    let left_ok =
                        !matches!(
                            arena.node(left.handle()),
                            KernelTerm::Pair { .. } | KernelTerm::Lambda { .. }
                        ) && try_infer_known(arena, context, inferred_types, left.handle())
                            == Some(ty.handle());
                    if left_ok {
                        if !matches!(
                            arena.node(right.handle()),
                            KernelTerm::Pair { .. } | KernelTerm::Lambda { .. }
                        ) && try_infer_known(arena, context, inferred_types, right.handle())
                            == Some(ty.handle())
                        {
                            return Ok(StepOutcome::Value(JudgmentValue::Inferred(sort)));
                        }
                        pending.push(Pending::IdentityRight { sort });
                        return Ok(StepOutcome::Next(Operation::CheckFormed {
                            term: right.handle(),
                            expected: ty.handle(),
                            sort: Some(sort),
                        }));
                    }
                    pending.push(Pending::IdentityLeft {
                        ty: ty.handle(),
                        right: right.handle(),
                        sort,
                    });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: left.handle(),
                        expected: ty.handle(),
                        sort: Some(sort),
                    }));
                }
                pending.push(Pending::IdentityDomain {
                    ty: ty.handle(),
                    use_kind: IdentityUse::Formation {
                        left: left.handle(),
                        right: right.handle(),
                    },
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::Refl { ty, value } => {
                if let Some(sort) = try_known_sort(arena, context, inferred_types, ty.handle())
                    && matches!(
                        arena.node(sort),
                        KernelTerm::Sort(
                            crate::KernelSort::TypeConst(_)
                                | crate::KernelSort::TypeParam(_)
                                | crate::KernelSort::TypeComplex(_)
                        )
                    )
                {
                    if !matches!(
                        arena.node(value.handle()),
                        KernelTerm::Pair { .. } | KernelTerm::Lambda { .. }
                    ) && try_infer_known(arena, context, inferred_types, value.handle())
                        == Some(ty.handle())
                    {
                        return Ok(StepOutcome::Value(JudgmentValue::Inferred(arena.insert(
                            Term::Id {
                                ty: ty.handle(),
                                left: value.handle(),
                                right: value.handle(),
                            },
                        ))));
                    }
                    pending.push(Pending::ReflexivityValue {
                        ty: ty.handle(),
                        value: value.handle(),
                    });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: value.handle(),
                        expected: ty.handle(),
                        sort: Some(sort),
                    }));
                }
                pending.push(Pending::IdentityDomain {
                    ty: ty.handle(),
                    use_kind: IdentityUse::Reflexivity {
                        value: value.handle(),
                    },
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::SquashIntro { ty, value } => {
                pending.push(Pending::LayerDomain {
                    layer: Layer::Squash,
                    ty: ty.handle(),
                    value: value.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::BoxIntro { ty, value } => {
                pending.push(Pending::LayerDomain {
                    layer: Layer::Box,
                    ty: ty.handle(),
                    value: value.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::EmptyEliminate {
                motive: ty,
                proof: scrutinee,
            } => {
                pending.push(Pending::EmptyTarget {
                    ty: ty.handle(),
                    scrutinee: scrutinee.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(ty.handle())));
            }
            KernelTerm::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                let two = arena.insert_two();
                let use_idx = spines.push_motive_use(MotiveUse::Two {
                    zero_branch: zero_branch.handle(),
                    one_branch: one_branch.handle(),
                    scrutinee: scrutinee.handle(),
                });
                if context.has_checked_environment()
                    && let Some(motive_ty) =
                        try_infer_known(arena, context, inferred_types, motive.handle())
                    && let KernelTerm::Pi { domain, codomain } = arena.node(motive_ty)
                    && domain == two.into()
                {
                    return super::compared::finish_motive_match(
                        arena,
                        context,
                        pending,
                        spines,
                        motive.handle(),
                        domain.handle(),
                        codomain.handle(),
                        use_idx,
                        budget,
                    );
                }
                pending.push(Pending::MotiveType {
                    motive: motive.handle(),
                    scrutinee_type: two,
                    use_idx,
                });
                return Ok(StepOutcome::Next(Operation::Infer(motive.handle())));
            }
            KernelTerm::BoxEliminate {
                motive,
                value_case: body,
                proof: scrutinee,
            } => {
                pending.push(Pending::BoxScrutinee {
                    motive: motive.handle(),
                    body: body.handle(),
                    scrutinee: scrutinee.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(scrutinee.handle())));
            }
            KernelTerm::SquashEliminate {
                motive: proposition,
                value_case: function,
                proof: scrutinee,
            } => {
                pending.push(Pending::SquashScrutinee {
                    proposition: proposition.handle(),
                    function: function.handle(),
                    scrutinee: scrutinee.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(scrutinee.handle())));
            }
            KernelTerm::IdEliminate {
                motive,
                refl_case: base,
                target: endpoint,
                proof,
            } => {
                if let Some(proof_ty) =
                    try_infer_known(arena, context, inferred_types, proof.handle())
                    && let KernelTerm::Id {
                        ty,
                        left: fixed,
                        right: recorded,
                    } = arena.node(proof_ty)
                {
                    let elim = spines.push_elimination(IdentityElimination {
                        motive: motive.handle(),
                        base: base.handle(),
                        endpoint: endpoint.handle(),
                        proof: proof.handle(),
                        ty: ty.handle(),
                        fixed: fixed.handle(),
                    });
                    pending.push(Pending::IdentityEndpoint {
                        elim,
                        recorded: recorded.handle(),
                    });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: endpoint.handle(),
                        expected: ty.handle(),
                        sort: None,
                    }));
                }
                pending.push(Pending::IdentityProof {
                    motive: motive.handle(),
                    base: base.handle(),
                    endpoint: endpoint.handle(),
                    proof: proof.handle(),
                });
                return Ok(StepOutcome::Next(Operation::Infer(proof.handle())));
            }
            KernelTerm::Dummy
            | KernelTerm::Variable(_)
            | KernelTerm::Sort(_)
            | KernelTerm::Two
            | KernelTerm::TwoZero
            | KernelTerm::TwoOne
            | KernelTerm::Empty
            | KernelTerm::Constant { .. } => infer_leaf_type(arena, context, term)?,
        }),
    };
    Ok(StepOutcome::Value(value))
}
