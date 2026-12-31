// Continuation handlers resuming typing and elimination judgments after a conversion query completes.

//! Continuation handling after a conversion check resolves in `drive_in_context`.

use super::operations::StepOutcome;
use super::*;
use crate::KernelTerm;

pub(super) fn finish_identity_motive(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    elimination: IdentityElimination,
    motive_codomain: TermHandle,
    prefix: usize,
    budget: &mut Budget,
) -> Result<StepOutcome, CoreError> {
    context.bindings.truncate(prefix);
    let head = weak_head_normalize(arena, context.signature(), motive_codomain, budget)?;
    match arena.node(head) {
        KernelTerm::Sort(
            crate::KernelSort::TypeConst(_)
            | crate::KernelSort::TypeParam(_)
            | crate::KernelSort::TypeComplex(_),
        ) => {}
        KernelTerm::Sort(
            crate::KernelSort::StrictConst(_)
            | crate::KernelSort::StrictParam(_)
            | crate::KernelSort::StrictComplex(_),
        ) => {
            return Err(CoreError::StrictIdentityMotiveCodomain {
                codomain: motive_codomain,
            });
        }
        KernelTerm::Dummy
        | KernelTerm::Variable(_)
        | KernelTerm::Pi { .. }
        | KernelTerm::Lambda { .. }
        | KernelTerm::Apply { .. }
        | KernelTerm::Sigma { .. }
        | KernelTerm::Pair { .. }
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
        | KernelTerm::Constant { .. } => {
            return Err(CoreError::IdentityMotiveCodomainNotAUniverse {
                codomain: motive_codomain,
            });
        }
    }
    let refl = arena.insert_refl(elimination.ty, elimination.fixed);
    let (base_type, result_type) = if let KernelTerm::Lambda { body: outer, .. } =
        arena.node(elimination.motive)
        && let KernelTerm::Lambda { body: inner, .. } = arena.node(outer.handle())
    {
        (
            instantiate(arena, inner.handle(), &[elimination.fixed, refl]),
            instantiate(
                arena,
                inner.handle(),
                &[elimination.endpoint, elimination.proof],
            ),
        )
    } else {
        let at_fixed = arena.insert_apply(elimination.motive, elimination.fixed);
        let at_endpoint = arena.insert_apply(elimination.motive, elimination.endpoint);
        (
            arena.insert_apply(at_fixed, refl),
            arena.insert_apply(at_endpoint, elimination.proof),
        )
    };
    pending.push(Pending::ReturnType { ty: result_type });
    Ok(StepOutcome::Next(Operation::CheckFormed {
        term: elimination.base,
        expected: base_type,
        sort: Some(head),
    }))
}

pub(super) fn finish_motive_match(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    motive: TermHandle,
    domain: TermHandle,
    codomain: TermHandle,
    use_index: u32,
    budget: &mut Budget,
) -> Result<StepOutcome, CoreError> {
    let head = weak_head_normalize(arena, context.signature(), codomain, budget)?;
    match spines.motive_uses[use_index as usize] {
        MotiveUse::Identity(elim) => {
            let elimination = spines.eliminations[elim as usize];
            let KernelTerm::Pi {
                domain: proof_domain,
                codomain: motive_codomain,
            } = arena.node(head)
            else {
                return Err(CoreError::IdentityMotiveCodomainNotAFunction { codomain });
            };
            let prefix = context.bindings.len();
            context.bindings.push(domain);
            let shifted_type = shift(arena, elimination.ty, 0, 1);
            let shifted_fixed = shift(arena, elimination.fixed, 0, 1);
            let bound = arena.insert_variable(0);
            let expected_domain = arena.insert(Term::Id {
                ty: shifted_type,
                left: shifted_fixed,
                right: bound,
            });
            if context.has_checked_environment() && proof_domain == expected_domain.into() {
                return finish_identity_motive(
                    arena,
                    context,
                    pending,
                    elimination,
                    motive_codomain.handle(),
                    prefix,
                    budget,
                );
            }
            let frame_index = spines.push_identity_motive(IdentityMotiveFrame {
                elim,
                proof_domain: proof_domain.handle(),
                motive_codomain: motive_codomain.handle(),
                expected_domain,
                prefix,
            });
            pending.push(Pending::IdentityMotiveDomain(frame_index));
            Ok(StepOutcome::Next(Operation::Infer(proof_domain.handle())))
        }
        MotiveUse::Two {
            zero_branch,
            one_branch,
            scrutinee,
        } => {
            match arena.node(head) {
                KernelTerm::Sort(
                    crate::KernelSort::TypeConst(_)
                    | crate::KernelSort::TypeParam(_)
                    | crate::KernelSort::TypeComplex(_),
                ) => {}
                KernelTerm::Sort(
                    crate::KernelSort::StrictConst(_)
                    | crate::KernelSort::StrictParam(_)
                    | crate::KernelSort::StrictComplex(_),
                ) => {
                    return Err(CoreError::StrictCaseMotiveCodomain { codomain });
                }
                KernelTerm::Dummy
                | KernelTerm::Variable(_)
                | KernelTerm::Pi { .. }
                | KernelTerm::Lambda { .. }
                | KernelTerm::Apply { .. }
                | KernelTerm::Sigma { .. }
                | KernelTerm::Pair { .. }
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
                | KernelTerm::Constant { .. } => {
                    return Err(CoreError::CaseMotiveCodomainNotAUniverse { codomain });
                }
            }
            let two = arena.insert_two();
            let type_zero = arena.insert_type_zero();
            pending.push(Pending::CaseScrutinee {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
                motive_sort: head,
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
            if !matches!(arena.node(head), KernelTerm::Sort(_)) {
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

pub(super) fn resume_compared(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    inferred_types: &mut InferredTypes,
    conclusion: Compared,
    equal: bool,
    budget: &mut Budget,
) -> Result<StepOutcome, CoreError> {
    match conclusion {
        Compared::Endpoint { elim, recorded } => {
            let elimination = spines.eliminations[elim as usize];
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: recorded,
                    actual: elimination.endpoint,
                });
            }

            let use_idx = spines.push_motive_use(MotiveUse::Identity(elim));
            pending.push(Pending::MotiveType {
                motive: elimination.motive,
                scrutinee_type: elimination.ty,
                use_idx,
            });
            Ok(StepOutcome::Next(Operation::Infer(elimination.motive)))
        }
        Compared::IdentityMotive(frame_idx) => {
            let IdentityMotiveFrame {
                elim,
                proof_domain,
                motive_codomain,
                expected_domain,
                prefix,
            } = spines.identity_motives[frame_idx as usize];
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: expected_domain,
                    actual: proof_domain,
                });
            }
            let elimination = spines.eliminations[elim as usize];
            finish_identity_motive(
                arena,
                context,
                pending,
                elimination,
                motive_codomain,
                prefix,
                budget,
            )
        }
        Compared::Motive {
            motive,
            domain,
            codomain,
            scrutinee_type,
            use_idx,
        } => {
            if !equal {
                return Err(CoreError::TypeMismatch {
                    expected: scrutinee_type,
                    actual: domain,
                });
            }
            finish_motive_match(
                arena, context, pending, spines, motive, domain, codomain, use_idx, budget,
            )
        }
        Compared::Argument {
            application,
            domain,
            codomain,
            argument,
            argument_type,
        } => {
            if !equal {
                return Err(CoreError::ArgumentTypeMismatch {
                    application,
                    bindings: context.bindings.as_slice().into(),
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
                    application: state.current_application(arena),
                    bindings: context.bindings.as_slice().into(),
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
