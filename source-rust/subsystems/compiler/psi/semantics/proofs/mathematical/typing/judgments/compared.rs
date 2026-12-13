//! Continuation handling after a conversion check resolves in `drive_in_context`.

use super::operations::StepOutcome;
use super::*;

pub(super) fn resume_compared<'a>(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending<'a>>,
    spines: &mut SpineBuffers,
    inferred_types: &mut InferredTypes,
    conclusion: Compared,
    equal: bool,
    budget: &mut Budget,
) -> Result<StepOutcome<'a>, CoreError> {
    match conclusion {
        Compared::Endpoint {
            elimination,
            recorded,
        } => {
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: recorded,
                    actual: elimination.endpoint,
                });
            }

            let motive = elimination.motive;
            let ty = elimination.ty;
            pending.push(Pending::MotiveType {
                motive,
                scrutinee_type: ty,
                use_kind: Box::new(MotiveUse::Identity(*elimination)),
            });
            Ok(StepOutcome::Next(Operation::Infer(motive)))
        }
        Compared::IdentityMotive(frame) => {
            let IdentityMotiveFrame {
                elimination,
                proof_domain,
                motive_codomain,
                expected_domain,
                prefix,
            } = *frame;
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: expected_domain,
                    actual: proof_domain,
                });
            }

            context.bindings.truncate(prefix);
            let head = weak_head_normalize(arena, context.signature(), motive_codomain, budget)?;
            match arena.node(head) {
                Term::Sort(Sort::Type(_)) => {}
                Term::Sort(Sort::Strict(_)) => {
                    return Err(CoreError::StrictIdentityMotiveCodomain {
                        codomain: motive_codomain,
                    });
                }
                _ => {
                    return Err(CoreError::IdentityMotiveCodomainNotAUniverse {
                        codomain: motive_codomain,
                    });
                }
            }
            let refl = arena.insert(Term::Refl {
                ty: elimination.ty,
                value: elimination.fixed,
            });
            let at_fixed = arena.insert(Term::Apply {
                function: elimination.motive,
                argument: elimination.fixed,
            });
            let base_type = arena.insert(Term::Apply {
                function: at_fixed,
                argument: refl,
            });
            pending.push(Pending::IdentityBase {
                motive: elimination.motive,
                endpoint: elimination.endpoint,
                proof: elimination.proof,
            });
            Ok(StepOutcome::Next(Operation::CheckFormed {
                term: elimination.base,
                expected: base_type,
                sort: None,
            }))
        }
        Compared::Motive {
            motive,
            domain,
            codomain,
            scrutinee_type,
            use_kind,
        } => {
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: scrutinee_type,
                    actual: domain,
                });
            }

            let head = weak_head_normalize(arena, context.signature(), codomain, budget)?;
            match *use_kind {
                MotiveUse::Identity(elimination) => {
                    let Term::Pi {
                        domain: proof_domain,
                        codomain: motive_codomain,
                    } = *arena.node(head)
                    else {
                        return Err(CoreError::IdentityMotiveCodomainNotAFunction { codomain });
                    };
                    let prefix = context.bindings.len();
                    context.bindings.push(domain);
                    let shifted_ty = shift(arena, elimination.ty, 0, 1);
                    let shifted_fixed = shift(arena, elimination.fixed, 0, 1);
                    let bound = arena.insert(Term::Variable(0));
                    let expected_domain = arena.insert(Term::Id {
                        ty: shifted_ty,
                        left: shifted_fixed,
                        right: bound,
                    });
                    pending.push(Pending::IdentityMotiveDomain(Box::new(
                        IdentityMotiveFrame {
                            elimination,
                            proof_domain,
                            motive_codomain,
                            expected_domain,
                            prefix,
                        },
                    )));
                    Ok(StepOutcome::Next(Operation::Infer(proof_domain)))
                }
                MotiveUse::Two {
                    zero_branch,
                    one_branch,
                    scrutinee,
                } => {
                    match arena.node(head) {
                        Term::Sort(Sort::Type(_)) => {}
                        Term::Sort(Sort::Strict(_)) => {
                            return Err(CoreError::StrictCaseMotiveCodomain { codomain });
                        }
                        _ => {
                            return Err(CoreError::CaseMotiveCodomainNotAUniverse { codomain });
                        }
                    }
                    let two = arena.insert(Term::Two);
                    let type_zero =
                        arena.insert(Term::Sort(Sort::Type(crate::term::Level::Constant(0))));
                    pending.push(Pending::CaseScrutinee {
                        motive,
                        zero_branch,
                        one_branch,
                        scrutinee,
                    });
                    Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: scrutinee,
                        expected: two,
                        sort: Some(type_zero),
                    }))
                }
                MotiveUse::Box {
                    payload,
                    body,
                    scrutinee,
                } => {
                    if !matches!(arena.node(head), Term::Sort(_)) {
                        return Err(CoreError::BoxMotiveCodomainNotAUniverse { codomain });
                    }
                    let body_type = box_body_type(arena, payload, motive);
                    pending.push(Pending::ReturnApplication {
                        function: motive,
                        argument: scrutinee,
                    });
                    Ok(StepOutcome::Next(Operation::Check {
                        term: body,
                        expected: body_type,
                    }))
                }
            }
        }
        Compared::Argument {
            domain,
            codomain,
            argument,
            argument_type,
        } => {
            if !equal {
                return Err(CoreError::ArgumentTypeMismatch {
                    expected: domain,
                    actual: argument_type,
                });
            }

            Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                arena, codomain, argument,
            ))))
        }
        Compared::SpineArgument {
            mut state,
            domain,
            codomain,
            argument_type,
        } => {
            if !equal {
                spines.truncate(state.args_start as usize);
                return Err(CoreError::ArgumentTypeMismatch {
                    expected: domain,
                    actual: argument_type,
                });
            }
            state.next_arg += 1;
            advance_apply_spine(
                arena,
                context,
                pending,
                spines,
                inferred_types,
                state,
                codomain,
                budget,
            )
        }
        Compared::Annotation {
            domain,
            body,
            expected_domain,
            codomain,
        } => {
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: expected_domain,
                    actual: domain,
                });
            }

            context.bindings.push(domain);
            Ok(StepOutcome::Next(Operation::Check {
                term: body,
                expected: codomain,
            }))
        }
        Compared::Check { expected, actual } => {
            if !equal {
                return Err(CoreError::TypeMismatch { expected, actual });
            }

            Ok(StepOutcome::Value(JudgmentValue::Checked))
        }
    }
}
