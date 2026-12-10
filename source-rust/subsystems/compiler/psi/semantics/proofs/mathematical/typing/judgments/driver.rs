//! Iterative judgment driver loop orchestrating operations, conversions, and pending frames.

use super::compared::resume_compared;
use super::inferred_frames::resume_inferred_frame;
use super::operations::{StepOutcome, step_operation};
use super::*;

pub(super) fn drive_in_context<'a>(
    arena: &mut TermArena,
    context: &Context,
    operation: Operation<'a>,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
) -> Result<JudgmentValue, CoreError> {
    let mut context = context.clone();
    let mut pending = Vec::new();
    drive_in_mut_context(
        arena,
        &mut context,
        &mut pending,
        operation,
        budget,
        inferred_types,
    )
}

pub(super) fn drive_in_mut_context<'a>(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending<'a>>,
    operation: Operation<'a>,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
) -> Result<JudgmentValue, CoreError> {
    let base_bindings = context.bindings.len();
    pending.clear();
    let result = drive_loop(arena, context, pending, operation, budget, inferred_types);
    context.bindings.truncate(base_bindings);
    pending.clear();
    result
}

/// Fast O(1) leaf inference that bypasses `InferredTypes` hashing,
/// `Pending::RememberInference`, and `required_bindings` lookup for trivial
/// leaf nodes whose types are directly available from the signature, context,
/// or cached arena leaves. Returns `None` for any non-leaf or error/fallback
/// case so `step_operation` handles it identically.
#[inline]
fn try_infer_trivial_leaf(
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
        Term::TwoZero | Term::TwoOne => Some(arena.insert(Term::Two)),
        Term::Two => Some(arena.insert(Term::Sort(Sort::Type(crate::term::Level::Constant(0))))),
        Term::Empty => {
            Some(arena.insert(Term::Sort(Sort::Strict(crate::term::Level::Constant(0)))))
        }
        _ => None,
    }
}

fn drive_loop<'a>(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending<'a>>,
    operation: Operation<'a>,
    budget: &mut Budget,
    inferred_types: &mut InferredTypes,
) -> Result<JudgmentValue, CoreError> {
    let mut current = operation;
    loop {
        let mut value = if let Operation::Infer(term) = current {
            if let Some(ty) = try_infer_trivial_leaf(arena, context, term) {
                JudgmentValue::Inferred(ty)
            } else {
                let scope = if arena.required_bindings(term) == Some(0) {
                    InferenceScope(0)
                } else {
                    inferred_types.scope(context)
                };
                if let Some(ty) = inferred_types.get(scope, term) {
                    JudgmentValue::Inferred(ty)
                } else {
                    pending.push(Pending::RememberInference { scope, term });
                    match step_operation(arena, context, pending, Operation::Infer(term), budget)? {
                        StepOutcome::Value(value) => value,
                        StepOutcome::Next(next) => {
                            current = next;
                            continue;
                        }
                    }
                }
            }
        } else {
            match step_operation(arena, context, pending, current, budget)? {
                StepOutcome::Value(value) => value,
                StepOutcome::Next(next) => {
                    current = next;
                    continue;
                }
            }
        };
        loop {
            match pending.pop() {
                Some(Pending::RememberInference { scope, term }) => {
                    let ty = value.require_inferred();
                    inferred_types.insert(scope, term, ty);
                    value = JudgmentValue::Inferred(ty);
                }
                Some(Pending::ConversionType(query)) => {
                    let shared_sort = weak_head_normalize(
                        arena,
                        context.signature(),
                        value.require_inferred(),
                        budget,
                    )?;
                    let sort =
                        inferred_sort(arena, context, query.shared_type, shared_sort, budget)?;
                    pending.push(Pending::ConversionLeft {
                        query,
                        sort: sort.clone(),
                        shared_sort,
                    });
                    current = Operation::CheckFormed {
                        term: query.terms.left,
                        expected: query.shared_type,
                        sort: Some(sort),
                    };
                    break;
                }
                Some(Pending::ConversionLeft {
                    query,
                    sort,
                    shared_sort,
                }) => {
                    value.require_checked();
                    pending.push(Pending::ConversionRight { query, shared_sort });
                    current = Operation::CheckFormed {
                        term: query.terms.right,
                        expected: query.shared_type,
                        sort: Some(sort),
                    };
                    break;
                }
                Some(Pending::ConversionRight { query, shared_sort }) => {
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
                Some(Pending::ConversionScope { prefix }) => {
                    let equal = value.require_converted();
                    context.bindings.truncate(prefix);
                    value = JudgmentValue::Converted(equal);
                }
                Some(Pending::Conversion(work)) => {
                    match work.resume(arena, context, value, budget)? {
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
                Some(Pending::CheckScope { prefix }) => {
                    value.require_checked();
                    context.bindings.truncate(prefix);
                    value = JudgmentValue::Checked;
                }
                Some(Pending::CheckPairSecond {
                    first,
                    second,
                    codomain,
                    prefix,
                }) => {
                    value.require_checked();
                    context.bindings.truncate(prefix);
                    current = Operation::CheckFormed {
                        term: second,
                        expected: substitute(arena, codomain, first),
                        sort: None,
                    };
                    break;
                }
                Some(Pending::CheckLambdaAnnotation {
                    domain,
                    body,
                    expected_domain,
                    codomain,
                    shared_domain,
                }) => {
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
                Some(Pending::ApplyPair { argument, codomain }) => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(substitute(arena, codomain, argument));
                }
                Some(Pending::IdentityLeft { ty, right, sort }) => {
                    value.require_checked();
                    pending.push(Pending::IdentityRight { sort: sort.clone() });
                    current = Operation::CheckFormed {
                        term: right,
                        expected: ty,
                        sort: Some(sort),
                    };
                    break;
                }
                Some(Pending::IdentityRight { sort }) => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert(Term::Sort(sort)));
                }
                Some(Pending::ReflexivityValue {
                    ty,
                    value: endpoint,
                }) => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert(Term::Id {
                        ty,
                        left: endpoint,
                        right: endpoint,
                    }));
                }
                Some(Pending::LayerIntroduction { layer, ty }) => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(arena.insert(match layer {
                        Layer::Squash => Term::Squash { ty },
                        Layer::Box => Term::Box { ty },
                    }));
                }
                Some(Pending::ReturnType { ty }) => {
                    value.require_checked();
                    value = JudgmentValue::Inferred(ty);
                }
                Some(Pending::CaseScrutinee {
                    motive,
                    zero_branch,
                    one_branch,
                    scrutinee,
                }) => {
                    value.require_checked();
                    let zero = arena.insert(Term::TwoZero);
                    let zero_type = arena.insert(Term::Apply {
                        function: motive,
                        argument: zero,
                    });
                    pending.push(Pending::CaseZero {
                        motive,
                        one_branch,
                        scrutinee,
                    });
                    current = Operation::CheckFormed {
                        term: zero_branch,
                        expected: zero_type,
                        sort: None,
                    };
                    break;
                }
                Some(Pending::CaseZero {
                    motive,
                    one_branch,
                    scrutinee,
                }) => {
                    value.require_checked();
                    let one = arena.insert(Term::TwoOne);
                    let one_type = arena.insert(Term::Apply {
                        function: motive,
                        argument: one,
                    });
                    pending.push(Pending::ReturnApplication {
                        function: motive,
                        argument: scrutinee,
                    });
                    current = Operation::CheckFormed {
                        term: one_branch,
                        expected: one_type,
                        sort: None,
                    };
                    break;
                }
                Some(Pending::ReturnApplication { function, argument }) => {
                    value.require_checked();
                    value =
                        JudgmentValue::Inferred(arena.insert(Term::Apply { function, argument }));
                }
                Some(Pending::IdentityEndpoint {
                    elimination,
                    recorded,
                }) => {
                    value.require_checked();
                    let query =
                        comparison::Query::ordinary(recorded, elimination.endpoint, elimination.ty);
                    pending.push(Pending::Compared(Compared::Endpoint {
                        elimination,
                        recorded,
                    }));
                    current = Operation::Convert(query);
                    break;
                }
                Some(Pending::IdentityBase {
                    motive,
                    endpoint,
                    proof,
                }) => {
                    value.require_checked();
                    let at_endpoint = arena.insert(Term::Apply {
                        function: motive,
                        argument: endpoint,
                    });
                    value = JudgmentValue::Inferred(arena.insert(Term::Apply {
                        function: at_endpoint,
                        argument: proof,
                    }));
                }
                Some(Pending::Compared(conclusion)) => {
                    let equal = value.require_converted();
                    match resume_compared(arena, context, pending, conclusion, equal, budget)? {
                        StepOutcome::Value(next_value) => value = next_value,
                        StepOutcome::Next(next) => {
                            current = next;
                            break;
                        }
                    }
                }
                Some(frame) => {
                    let inferred = value.require_inferred();
                    match resume_inferred_frame(arena, context, pending, frame, inferred, budget)? {
                        StepOutcome::Value(next_value) => value = next_value,
                        StepOutcome::Next(next) => {
                            current = next;
                            break;
                        }
                    }
                }
                None => return Ok(value),
            }
        }
    }
}
