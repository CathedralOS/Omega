// Iterative judgment driver loop executing `Operation` steps, `Pending` continuations, and peeled `Apply` spines off the call stack.

//! Iterative judgment driver loop orchestrating operations, conversions, and pending frames.

use super::compared::resume_compared;
use super::inferred_frames::resume_inferred_frame;
use super::operations::{StepOutcome, step_operation, try_infer_known};
use super::*;

pub(super) fn drive_in_context(
    arena: &mut TermArena,
    context: &Context,
    operation: Operation,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<JudgmentValue, CoreError> {
    let mut context = context.clone();
    let mut pending = Vec::new();
    let mut spines = SpineBuffers::default();
    drive_in_mut_context(
        arena,
        &mut context,
        &mut pending,
        &mut spines,
        operation,
        budget,
        inferred_types,
        caller_retained,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn drive_in_mut_context(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    operation: Operation,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<JudgmentValue, CoreError> {
    let base_bindings = context.bindings.len();
    pending.clear();
    spines.clear();
    let result = drive_loop(
        arena,
        context,
        pending,
        spines,
        operation,
        budget,
        inferred_types,
        caller_retained,
    );
    context.bindings.truncate(base_bindings);
    pending.clear();
    spines.clear();
    result
}

/// Fast O(1) leaf inference that bypasses `InferredTypes` hashing,
/// `Pending::RememberInference`, and `required_bindings` lookup for trivial
/// leaf nodes whose types are directly available from the signature, context,
/// or cached arena leaves. Returns `None` for any non-leaf or error/fallback
/// case so `step_operation` handles it identically.
#[inline]
pub(super) fn try_infer_trivial_leaf(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
) -> Option<TermHandle> {
    match arena.node(term) {
        Term::Constant {
            declaration,
            levels,
        } if levels.is_empty() => {
            let decl = context.signature().get(*declaration)?;
            (decl.level_arity == 0).then_some(decl.ty)
        }
        &Term::Variable(index) => {
            let distance = index.checked_add(1)?;
            let position = context
                .bindings
                .len()
                .checked_sub(usize::try_from(distance).ok()?)?;
            let stored = context.bindings[position];
            (arena.required_bindings(stored) == Some(0)).then_some(stored)
        }
        Term::TwoZero | Term::TwoOne => Some(arena.insert_two()),
        Term::Two => Some(arena.insert_type_zero()),
        Term::Empty => Some(arena.insert_strict_zero()),
        Term::Sort(
            Sort::Type(crate::term::Level::Constant(level))
            | Sort::Strict(crate::term::Level::Constant(level)),
        ) if *level < u32::MAX => {
            let next = level + 1;
            Some(arena.insert(Term::Sort(Sort::Type(crate::term::Level::Constant(next)))))
        }
        Term::Dummy
        | Term::Sort(_)
        | Term::Pi { .. }
        | Term::Lambda { .. }
        | Term::Apply { .. }
        | Term::Sigma { .. }
        | Term::Pair { .. }
        | Term::Fst { .. }
        | Term::Snd { .. }
        | Term::CaseTwo { .. }
        | Term::Id { .. }
        | Term::Refl { .. }
        | Term::IdElim { .. }
        | Term::EmptyElim { .. }
        | Term::Squash { .. }
        | Term::SquashIntro { .. }
        | Term::SquashElim { .. }
        | Term::Box { .. }
        | Term::BoxIntro { .. }
        | Term::BoxElim { .. }
        | Term::Constant { .. } => None,
    }
}

/// Advances a peeled `Term::Apply` spine (`head a0 a1 ... a_{k-1}`) along its
/// `Pi` telescope without allocating intermediate substituted `Pi` chains.
/// Arguments applied since `state.applied_base` stay in `spines.args` and are
/// substituted simultaneously via `instantiate` only for dependent domains,
/// non-`Pi` weak-head reductions, and the final result type.
pub(super) fn advance_apply_spine(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    inferred_types: &mut InferredTypes,
    mut state: ApplySpineState,
    mut raw_type: TermHandle,
    budget: &mut Budget,
) -> Result<StepOutcome, CoreError> {
    let start = state.args_start as usize;
    let end = start + state.args_len as usize;
    let checked_env = context.has_checked_environment();
    let base_scope = inferred_types.is_base_scope(context);
    let mut non_base_scope: Option<InferenceScope> = None;
    while (state.next_arg as usize) < state.args_len as usize {
        let arg_pos = start + state.next_arg as usize;
        let (raw_domain, codomain) = if let Term::Pi { domain, codomain } = *arena.node(raw_type) {
            (domain, codomain)
        } else {
            let applied = &spines.args[state.applied_base as usize..arg_pos];
            let flushed = if applied.is_empty() {
                raw_type
            } else {
                instantiate(arena, raw_type, applied)
            };
            let head = weak_head_normalize(arena, context.signature(), flushed, budget)?;
            let Term::Pi { domain, codomain } = *arena.node(head) else {
                let mut function = state.spine_root;
                for _ in 0..(end - arg_pos) {
                    if let Term::Apply {
                        function: inner, ..
                    } = *arena.node(function)
                    {
                        function = inner;
                    } else {
                        break;
                    }
                }
                spines.truncate(start);
                return Err(CoreError::NotAFunction {
                    function,
                    actual_type: head,
                });
            };
            state.applied_base = arg_pos as u32;
            (domain, codomain)
        };
        let applied = &spines.args[state.applied_base as usize..arg_pos];
        let expected_domain = if applied.is_empty() {
            raw_domain
        } else {
            instantiate(arena, raw_domain, applied)
        };
        let argument = spines.args[arg_pos];
        if matches!(arena.node(argument), Term::Pair { .. }) {
            pending.push(Pending::ApplySpinePair { state, codomain });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: argument,
                expected: expected_domain,
                sort: None,
            }));
        }
        if checked_env {
            let known_arg_ty = if let Some(ty) = try_infer_trivial_leaf(arena, context, argument) {
                Some(ty)
            } else {
                let arg_scope = if base_scope {
                    inferred_types.base_scope()
                } else if arena.required_bindings(argument) == Some(0) {
                    InferenceScope(0)
                } else {
                    *non_base_scope.get_or_insert_with(|| inferred_types.scope(context))
                };
                inferred_types.get(arg_scope, argument)
            };
            if let Some(arg_ty) = known_arg_ty {
                if arg_ty == expected_domain {
                    raw_type = codomain;
                    state.next_arg += 1;
                    continue;
                }
                if let Some(shared_type) = try_infer_trivial_leaf(arena, context, expected_domain)
                    && matches!(arena.node(shared_type), Term::Sort(_))
                {
                    let query = comparison::Query::ordinary(arg_ty, expected_domain, shared_type);
                    pending.push(Pending::Compared(Compared::SpineArgument {
                        state,
                        domain: expected_domain,
                        codomain,
                        argument_type: arg_ty,
                    }));
                    return Ok(StepOutcome::Next(Operation::Convert(query)));
                }
                pending.push(Pending::ApplySpineDomain {
                    state,
                    domain: expected_domain,
                    codomain,
                    argument_type: arg_ty,
                });
                return Ok(StepOutcome::Next(Operation::Infer(expected_domain)));
            }
        }
        pending.push(Pending::ApplySpineArg {
            state,
            domain: expected_domain,
            codomain,
        });
        return Ok(StepOutcome::Next(Operation::Infer(argument)));
    }
    let final_applied = &spines.args[state.applied_base as usize..end];
    let result = if final_applied.is_empty() {
        raw_type
    } else {
        instantiate(arena, raw_type, final_applied)
    };
    spines.truncate(start);
    Ok(StepOutcome::Value(JudgmentValue::Inferred(result)))
}

#[allow(clippy::too_many_arguments)]
fn drive_loop(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    operation: Operation,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<JudgmentValue, CoreError> {
    let mut current = operation;
    loop {
        let mut value = if let Operation::Infer(term) = current {
            if let Some(ty) = try_infer_trivial_leaf(arena, context, term) {
                JudgmentValue::Inferred(ty)
            } else {
                let scope = inferred_types.scope_for_term(arena, context, term);
                if let Some(ty) = inferred_types.get(scope, term) {
                    JudgmentValue::Inferred(ty)
                } else {
                    pending.push(Pending::RememberInference { scope, term });
                    match step_operation(
                        arena,
                        context,
                        pending,
                        spines,
                        inferred_types,
                        Operation::Infer(term),
                        budget,
                        caller_retained,
                    )? {
                        StepOutcome::Value(value) => value,
                        StepOutcome::Next(next) => {
                            current = next;
                            continue;
                        }
                    }
                }
            }
        } else {
            match step_operation(
                arena,
                context,
                pending,
                spines,
                inferred_types,
                current,
                budget,
                caller_retained,
            )? {
                StepOutcome::Value(value) => value,
                StepOutcome::Next(next) => {
                    current = next;
                    continue;
                }
            }
        };
        loop {
            let Some(pending_frame) = pending.pop() else {
                return Ok(value);
            };
            match pending_frame {
                Pending::RememberInference { scope, term } => {
                    let ty = value.require_inferred();
                    inferred_types.insert(scope, term, ty);
                    value = JudgmentValue::Inferred(ty);
                }
                Pending::ConversionType(query) => {
                    let query = *query;
                    let shared_sort = inferred_sort_handle(
                        arena,
                        context,
                        query.shared_type,
                        value.require_inferred(),
                        budget,
                    )?;
                    pending.push(Pending::ConversionLeft(Box::new(ConversionLeftFrame {
                        query,
                        shared_sort,
                    })));
                    current = Operation::CheckFormed {
                        term: query.terms.left,
                        expected: query.shared_type,
                        sort: Some(shared_sort),
                    };
                    break;
                }
                Pending::ConversionLeft(frame) => {
                    let ConversionLeftFrame { query, shared_sort } = *frame;
                    value.require_checked();
                    pending.push(Pending::ConversionRight(Box::new(ConversionRightFrame {
                        query,
                        shared_sort,
                    })));
                    current = Operation::CheckFormed {
                        term: query.terms.right,
                        expected: query.shared_type,
                        sort: Some(shared_sort),
                    };
                    break;
                }
                Pending::ConversionRight(frame) => {
                    let ConversionRightFrame { query, shared_sort } = *frame;
                    value.require_checked();
                    pending.push(Pending::ConversionScope {
                        prefix: context.bindings.len(),
                    });
                    pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));
                    // Formation already normalized the shared type's inferred
                    // sort. Resume the existing comparison with that result,
                    // rather than spending its reductions a second time.
                    value = JudgmentValue::Inferred(shared_sort);
                }
                Pending::ConversionScope { prefix } => {
                    let equal = value.require_converted();
                    context.bindings.truncate(prefix);
                    value = JudgmentValue::Converted(equal);
                }
                Pending::Conversion(work) => {
                    match work.resume(arena, context, value, budget, caller_retained)? {
                        comparison::Step::Infer { term, next } => {
                            pending.push(Pending::Conversion(next));
                            current = Operation::Infer(term);
                            break;
                        }
                        comparison::Step::Compare { query, next } => {
                            if let Some(next) = next {
                                pending.push(Pending::Conversion(next));
                            }
                            current = Operation::Convert(query);
                            break;
                        }
                        comparison::Step::Complete(equal) => {
                            value = JudgmentValue::Converted(equal)
                        }
                    }
                }
                Pending::CheckScope { prefix } => {
                    value.require_checked();
                    context.bindings.truncate(prefix);
                    value = JudgmentValue::Checked;
                }
                Pending::CheckPairSecond {
                    first,
                    second,
                    codomain,
                    prefix,
                } => {
                    value.require_checked();
                    context.bindings.truncate(prefix);
                    current = Operation::CheckFormed {
                        term: second,
                        expected: substitute(arena, codomain, first),
                        sort: None,
                    };
                    break;
                }
                Pending::CheckLambdaAnnotation(frame) => {
                    let CheckLambdaAnnotationFrame {
                        domain,
                        body,
                        expected_domain,
                        codomain,
                        shared_domain,
                    } = *frame;
                    value.require_checked();
                    let query = comparison::Query::ordinary(domain, expected_domain, shared_domain);
                    pending.push(Pending::Compared(Compared::Annotation {
                        domain,
                        body,
                        expected_domain,
                        codomain,
                    }));
                    current = Operation::Convert(query);
                    break;
                }
                Pending::ApplyPair { argument, codomain } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(substitute(arena, codomain, argument));
                }
                Pending::ApplySpinePair {
                    mut state,
                    codomain,
                } => {
                    value.require_checked();
                    state.next_arg += 1;
                    match advance_apply_spine(
                        arena,
                        context,
                        pending,
                        spines,
                        inferred_types,
                        state,
                        codomain,
                        budget,
                    )? {
                        StepOutcome::Value(next_value) => value = next_value,
                        StepOutcome::Next(next) => {
                            current = next;
                            break;
                        }
                    }
                }
                Pending::IdentityLeft { ty, right, sort } => {
                    value.require_checked();
                    pending.push(Pending::IdentityRight { sort });
                    current = Operation::CheckFormed {
                        term: right,
                        expected: ty,
                        sort: Some(sort),
                    };
                    break;
                }
                Pending::IdentityRight { sort } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(sort);
                }
                Pending::ReflexivityValue {
                    ty,
                    value: endpoint,
                } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert(Term::Id {
                        ty,
                        left: endpoint,
                        right: endpoint,
                    }));
                }
                Pending::LayerIntroduction { layer, ty } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert(match layer {
                        Layer::Squash => Term::Squash { ty },
                        Layer::Box => Term::Box { ty },
                    }));
                }
                Pending::ReturnType { ty } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(ty);
                }
                Pending::CaseScrutinee {
                    motive,
                    zero_branch,
                    one_branch,
                    scrutinee,
                    motive_sort,
                } => {
                    value.require_checked();
                    let zero = arena.insert_two_zero();
                    let zero_type = arena.insert_apply(motive, zero);
                    pending.push(Pending::CaseZero {
                        motive,
                        one_branch,
                        scrutinee,
                        motive_sort,
                    });
                    current = Operation::CheckFormed {
                        term: zero_branch,
                        expected: zero_type,
                        sort: Some(motive_sort),
                    };
                    break;
                }
                Pending::CaseZero {
                    motive,
                    one_branch,
                    scrutinee,
                    motive_sort,
                } => {
                    value.require_checked();
                    let one = arena.insert_two_one();
                    let one_type = arena.insert_apply(motive, one);
                    pending.push(Pending::ReturnApplication {
                        function: motive,
                        argument: scrutinee,
                    });
                    current = Operation::CheckFormed {
                        term: one_branch,
                        expected: one_type,
                        sort: Some(motive_sort),
                    };
                    break;
                }
                Pending::ReturnApplication { function, argument } => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert_apply(function, argument));
                }
                Pending::IdentityEndpoint { elim, recorded } => {
                    value.require_checked();
                    let elimination = spines.eliminations[elim as usize];
                    if recorded == elimination.endpoint {
                        let use_idx = spines.push_motive_use(MotiveUse::Identity(elim));
                        if context.has_checked_environment()
                            && let Some(motive_ty) =
                                try_infer_known(arena, context, inferred_types, elimination.motive)
                            && let Term::Pi { domain, codomain } = *arena.node(motive_ty)
                            && domain == elimination.ty
                        {
                            match super::compared::finish_motive_match(
                                arena,
                                context,
                                pending,
                                spines,
                                elimination.motive,
                                domain,
                                codomain,
                                use_idx,
                                budget,
                            )? {
                                StepOutcome::Value(next_value) => {
                                    value = next_value;
                                    continue;
                                }
                                StepOutcome::Next(next) => {
                                    current = next;
                                    break;
                                }
                            }
                        }
                        pending.push(Pending::MotiveType {
                            motive: elimination.motive,
                            scrutinee_type: elimination.ty,
                            use_idx,
                        });
                        current = Operation::Infer(elimination.motive);
                    } else {
                        let query = comparison::Query::ordinary(
                            recorded,
                            elimination.endpoint,
                            elimination.ty,
                        );
                        pending.push(Pending::Compared(Compared::Endpoint { elim, recorded }));
                        current = Operation::Convert(query);
                    }
                    break;
                }
                Pending::Compared(conclusion) => {
                    let equal = value.require_converted();
                    match resume_compared(
                        arena,
                        context,
                        pending,
                        spines,
                        inferred_types,
                        conclusion,
                        equal,
                        budget,
                    )? {
                        StepOutcome::Value(next_value) => value = next_value,
                        StepOutcome::Next(next) => {
                            current = next;
                            break;
                        }
                    }
                }
                frame @ (Pending::IdentityProof { .. }
                | Pending::IdentityMotiveDomain(_)
                | Pending::MotiveType { .. }
                | Pending::MotiveDomain { .. }
                | Pending::BoxScrutinee { .. }
                | Pending::SquashScrutinee { .. }
                | Pending::SquashTarget { .. }
                | Pending::IdentityDomain { .. }
                | Pending::LayerDomain { .. }
                | Pending::EmptyTarget { .. }
                | Pending::CheckExpected { .. }
                | Pending::CheckActual { .. }
                | Pending::CheckActualSort { .. }
                | Pending::CheckLambdaDomain { .. }
                | Pending::FormationDomain { .. }
                | Pending::FormationCodomain { .. }
                | Pending::Layer { .. }
                | Pending::LambdaDomain { .. }
                | Pending::LambdaBody { .. }
                | Pending::PairFirst { .. }
                | Pending::PairSecond { .. }
                | Pending::ApplyFunction { .. }
                | Pending::ApplyArgument { .. }
                | Pending::ApplyDomain { .. }
                | Pending::ApplySpineHead { .. }
                | Pending::ApplySpineArg { .. }
                | Pending::ApplySpineDomain { .. }
                | Pending::Projection { .. }) => {
                    let inferred = value.require_inferred();
                    match resume_inferred_frame(
                        arena,
                        context,
                        pending,
                        spines,
                        inferred_types,
                        frame,
                        inferred,
                        budget,
                    )? {
                        StepOutcome::Value(next_value) => value = next_value,
                        StepOutcome::Next(next) => {
                            current = next;
                            break;
                        }
                    }
                }
            }
        }
    }
}
