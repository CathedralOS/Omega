// Continuation handlers resuming typing, elimination, and checking frames once a subterm's type has been inferred.

//! Continuation frames that consume an inferred term type in `drive_in_context`.

use super::operations::StepOutcome;
use super::*;
use crate::KernelTerm;

pub(super) fn combine_formation_sorts(
    arena: &mut TermArena,
    formation: Formation,
    domain_sort: TermHandle,
    codomain_sort: TermHandle,
) -> TermHandle {
    let (domain_sort_val, codomain_sort_val) =
        match (arena.node(domain_sort), arena.node(codomain_sort)) {
            (KernelTerm::Sort(ds), KernelTerm::Sort(cs)) => (ds, cs),
            _ => unreachable!("inferred_sort_handle yields a Sort term"),
        };
    if let (
        crate::KernelSort::TypeConst(dl) | crate::KernelSort::StrictConst(dl),
        crate::KernelSort::TypeConst(cl) | crate::KernelSort::StrictConst(cl),
    ) = (domain_sort_val, codomain_sort_val)
    {
        let max_level = dl.max(cl);
        let is_strict = match formation {
            Formation::Pi => codomain_sort_val.is_strict(),
            Formation::Sigma => domain_sort_val.is_strict() && codomain_sort_val.is_strict(),
        };
        if max_level == cl && is_strict == codomain_sort_val.is_strict() {
            codomain_sort
        } else if max_level == dl && is_strict == domain_sort_val.is_strict() {
            domain_sort
        } else {
            let level = crate::term::Level::Constant(max_level);
            let sort = if is_strict {
                Sort::Strict(level)
            } else {
                Sort::Type(level)
            };
            arena.insert(Term::Sort(sort))
        }
    } else {
        let domain_strict = domain_sort_val.is_strict();
        let codomain_strict = codomain_sort_val.is_strict();
        let level = arena
            .sort_of(domain_sort_val)
            .level()
            .maximum(arena.sort_of(codomain_sort_val).level());
        let is_strict = match formation {
            Formation::Pi => codomain_strict,
            Formation::Sigma => domain_strict && codomain_strict,
        };
        let sort = if is_strict {
            Sort::Strict(level)
        } else {
            Sort::Type(level)
        };
        arena.insert(Term::Sort(sort))
    }
}

pub(super) fn resume_inferred_frame(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending>,
    spines: &mut SpineBuffers,
    inferred_types: &mut InferredTypes,
    frame: Pending,
    mut inferred: TermHandle,
    budget: &mut Budget,
) -> Result<StepOutcome, CoreError> {
    match frame {
        Pending::FormationDomain {
            formation,
            domain,
            codomain,
        } => {
            let domain_sort = inferred_sort_handle(arena, context, domain, inferred, budget)?;
            let prefix = context.bindings.len();
            context.bindings.push(domain);
            pending.push(Pending::FormationCodomain {
                formation,
                codomain,
                domain_sort,
                prefix,
            });
            return Ok(StepOutcome::Next(Operation::Infer(codomain)));
        }
        Pending::FormationCodomain {
            formation,
            codomain,
            domain_sort,
            prefix,
        } => {
            let codomain_sort = inferred_sort_handle(arena, context, codomain, inferred, budget)?;
            context.bindings.truncate(prefix);
            inferred = combine_formation_sorts(arena, formation, domain_sort, codomain_sort);
        }
        Pending::Layer { layer, domain } => {
            let domain_sort = inferred_sort(arena, context, domain, inferred, budget)?;
            let sort = match (layer, domain_sort) {
                (Layer::Squash, Sort::Type(level)) => Sort::Strict(level),
                (Layer::Squash, Sort::Strict(_)) => {
                    return Err(CoreError::StrictSquashDomain { domain });
                }
                (Layer::Box, Sort::Strict(level)) => Sort::Type(level),
                (Layer::Box, Sort::Type(_)) => {
                    return Err(CoreError::NonStrictBoxDomain { domain });
                }
            };
            inferred = arena.insert(Term::Sort(sort));
        }
        Pending::LambdaDomain { domain, body } => {
            inferred_sort_is_strict(arena, context, domain, inferred, budget)?;
            let prefix = context.bindings.len();
            context.bindings.push(domain);
            pending.push(Pending::LambdaBody { domain, prefix });
            return Ok(StepOutcome::Next(Operation::Infer(body)));
        }
        Pending::LambdaBody { domain, prefix } => {
            context.bindings.truncate(prefix);
            inferred = arena.insert_pi(domain, inferred);
        }
        Pending::PairFirst { second } => {
            pending.push(Pending::PairSecond {
                first_type: inferred,
            });
            return Ok(StepOutcome::Next(Operation::Infer(second)));
        }
        Pending::PairSecond { first_type } => {
            let codomain = shift(arena, inferred, 0, 1);
            inferred = arena.insert_sigma(first_type, codomain);
        }
        Pending::ApplyFunction {
            application,
            function,
            argument,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Pi { domain, codomain } = arena.node(head) else {
                return Err(CoreError::NotAFunction {
                    function,
                    actual_type: head,
                });
            };
            if matches!(arena.node(argument), KernelTerm::Pair { .. }) {
                pending.push(Pending::ApplyPair {
                    argument,
                    codomain: codomain.handle(),
                });
                return Ok(StepOutcome::Next(Operation::CheckFormed {
                    term: argument,
                    expected: domain.handle(),
                    sort: None,
                }));
            } else {
                pending.push(Pending::ApplyArgument {
                    application,
                    domain: domain.handle(),
                    codomain: codomain.handle(),
                    argument,
                });
                return Ok(StepOutcome::Next(Operation::Infer(argument)));
            }
        }
        Pending::ApplyArgument {
            application,
            domain,
            codomain,
            argument,
        } => {
            // Under a kernel-checked signature and context, regularity of typing
            // guarantees that `domain` (from the well-typed function's `Pi` type)
            // is already a valid sort, so an exact handle match needs no second
            // sort check on `domain`.
            if context.has_checked_environment() && inferred == domain {
                return Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                    arena, codomain, argument,
                ))));
            }
            pending.push(Pending::ApplyDomain {
                application,
                domain,
                codomain,
                argument,
                argument_type: inferred,
            });
            return Ok(StepOutcome::Next(Operation::Infer(domain)));
        }
        Pending::ApplyDomain {
            application,
            domain,
            codomain,
            argument,
            argument_type,
        } => {
            let shared_type = inferred_sort_handle(arena, context, domain, inferred, budget)?;
            if argument_type == domain {
                return Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                    arena, codomain, argument,
                ))));
            }
            let query = comparison::Query::ordinary(argument_type, domain, shared_type);
            pending.push(Pending::Compared(Compared::Argument {
                application,
                domain,
                codomain,
                argument,
                argument_type,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::ApplySpineHead { state } => {
            return advance_apply_spine(
                arena,
                context,
                pending,
                spines,
                inferred_types,
                state,
                inferred,
                budget,
            );
        }
        Pending::ApplySpineArg {
            mut state,
            domain,
            codomain,
        } => {
            if context.has_checked_environment() && inferred == domain {
                state.next_arg += 1;
                return advance_apply_spine(
                    arena,
                    context,
                    pending,
                    spines,
                    inferred_types,
                    state,
                    codomain,
                    budget,
                );
            }
            pending.push(Pending::ApplySpineDomain {
                state,
                domain,
                codomain,
                argument_type: inferred,
            });
            return Ok(StepOutcome::Next(Operation::Infer(domain)));
        }
        Pending::ApplySpineDomain {
            mut state,
            domain,
            codomain,
            argument_type,
        } => {
            let shared_type = inferred_sort_handle(arena, context, domain, inferred, budget)?;
            if argument_type == domain {
                state.next_arg += 1;
                return advance_apply_spine(
                    arena,
                    context,
                    pending,
                    spines,
                    inferred_types,
                    state,
                    codomain,
                    budget,
                );
            }
            let query = comparison::Query::ordinary(argument_type, domain, shared_type);
            pending.push(Pending::Compared(Compared::SpineArgument {
                state,
                domain,
                codomain,
                argument_type,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::Projection { is_first, pair } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Sigma { domain, codomain } = arena.node(head) else {
                return Err(CoreError::NotAPair {
                    pair,
                    actual_type: head,
                });
            };
            inferred = if is_first {
                domain.handle()
            } else {
                let projected = arena.insert(Term::Fst { pair });
                substitute(arena, codomain.handle(), projected)
            };
        }
        Pending::IdentityProof {
            motive,
            base,
            endpoint,
            proof,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Id {
                ty,
                left: fixed,
                right: recorded,
            } = arena.node(head)
            else {
                return Err(CoreError::NotAnIdentity {
                    proof,
                    actual_type: head,
                });
            };
            let elim = spines.push_elimination(IdentityElimination {
                motive,
                base,
                endpoint,
                proof,
                ty: ty.handle(),
                fixed: fixed.handle(),
            });
            pending.push(Pending::IdentityEndpoint {
                elim,
                recorded: recorded.handle(),
            });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: endpoint,
                expected: ty.handle(),
                sort: None,
            }));
        }
        Pending::IdentityMotiveDomain(frame_idx) => {
            let frame = spines.identity_motives[frame_idx as usize];
            let shared_domain =
                inferred_sort_handle(arena, context, frame.proof_domain, inferred, budget)?;
            if frame.proof_domain == frame.expected_domain {
                return super::compared::finish_identity_motive(
                    arena,
                    context,
                    pending,
                    spines.eliminations[frame.elim as usize],
                    frame.motive_codomain,
                    frame.prefix,
                    budget,
                );
            }
            let query = comparison::Query::ordinary(
                frame.proof_domain,
                frame.expected_domain,
                shared_domain,
            );
            pending.push(Pending::Compared(Compared::IdentityMotive(frame_idx)));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::MotiveType {
            motive,
            scrutinee_type,
            use_idx,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Pi { domain, codomain } = arena.node(head) else {
                return Err(CoreError::NotAFunction {
                    function: motive,
                    actual_type: head,
                });
            };
            if context.has_checked_environment() && domain == scrutinee_type.into() {
                return super::compared::finish_motive_match(
                    arena,
                    context,
                    pending,
                    spines,
                    motive,
                    domain.handle(),
                    codomain.handle(),
                    use_idx,
                    budget,
                );
            }
            pending.push(Pending::MotiveDomain {
                motive,
                domain: domain.handle(),
                codomain: codomain.handle(),
                scrutinee_type,
                use_idx,
            });
            return Ok(StepOutcome::Next(Operation::Infer(domain.handle())));
        }
        Pending::MotiveDomain {
            motive,
            domain,
            codomain,
            scrutinee_type,
            use_idx,
        } => {
            let shared_domain = inferred_sort_handle(arena, context, domain, inferred, budget)?;
            if domain == scrutinee_type {
                return super::compared::finish_motive_match(
                    arena, context, pending, spines, motive, domain, codomain, use_idx, budget,
                );
            }
            let query = comparison::Query::ordinary(domain, scrutinee_type, shared_domain);
            pending.push(Pending::Compared(Compared::Motive {
                motive,
                domain,
                codomain,
                scrutinee_type,
                use_idx,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::BoxScrutinee {
            motive,
            body,
            scrutinee,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Box { ty: payload } = arena.node(head) else {
                return Err(CoreError::NotABox {
                    scrutinee,
                    actual_type: head,
                });
            };
            let use_idx = spines.push_motive_use(MotiveUse::Box {
                payload: payload.handle(),
                body,
                scrutinee,
            });
            pending.push(Pending::MotiveType {
                motive,
                scrutinee_type: head,
                use_idx,
            });
            return Ok(StepOutcome::Next(Operation::Infer(motive)));
        }
        Pending::SquashScrutinee {
            proposition,
            function,
            scrutinee,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let KernelTerm::Squash { ty: carrier } = arena.node(head) else {
                return Err(CoreError::NotASquash {
                    scrutinee,
                    actual_type: head,
                });
            };
            pending.push(Pending::SquashTarget {
                proposition,
                function,
                carrier: carrier.handle(),
            });
            return Ok(StepOutcome::Next(Operation::Infer(proposition)));
        }
        Pending::SquashTarget {
            proposition,
            function,
            carrier,
        } => {
            if !inferred_sort_is_strict(arena, context, proposition, inferred, budget)? {
                return Err(CoreError::SquashTargetNotStrict { proposition });
            }
            let codomain = shift(arena, proposition, 0, 1);
            let function_type = arena.insert_pi(carrier, codomain);
            pending.push(Pending::ReturnType { ty: proposition });
            return Ok(StepOutcome::Next(Operation::Check {
                term: function,
                expected: function_type,
            }));
        }
        Pending::IdentityDomain { ty, use_kind } => {
            let sort = inferred_sort_handle(arena, context, ty, inferred, budget)?;
            if matches!(
                arena.node(sort),
                KernelTerm::Sort(
                    crate::KernelSort::StrictConst(_)
                        | crate::KernelSort::StrictParam(_)
                        | crate::KernelSort::StrictComplex(_)
                )
            ) {
                return Err(CoreError::StrictIdentityDomain { domain: ty });
            }
            match use_kind {
                IdentityUse::Formation { left, right } => {
                    pending.push(Pending::IdentityLeft { ty, right, sort });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: left,
                        expected: ty,
                        sort: Some(sort),
                    }));
                }
                IdentityUse::Reflexivity { value } => {
                    pending.push(Pending::ReflexivityValue { ty, value });
                    return Ok(StepOutcome::Next(Operation::CheckFormed {
                        term: value,
                        expected: ty,
                        sort: Some(sort),
                    }));
                }
            }
        }
        Pending::LayerDomain { layer, ty, value } => {
            let sort = inferred_sort_handle(arena, context, ty, inferred, budget)?;
            let is_strict = matches!(
                arena.node(sort),
                KernelTerm::Sort(
                    crate::KernelSort::StrictConst(_)
                        | crate::KernelSort::StrictParam(_)
                        | crate::KernelSort::StrictComplex(_)
                )
            );
            match (&layer, is_strict) {
                (Layer::Squash, true) => {
                    return Err(CoreError::StrictSquashDomain { domain: ty });
                }
                (Layer::Box, false) => {
                    return Err(CoreError::NonStrictBoxDomain { domain: ty });
                }
                (Layer::Squash, false) | (Layer::Box, true) => {}
            }
            pending.push(Pending::LayerIntroduction { layer, ty });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: value,
                expected: ty,
                sort: Some(sort),
            }));
        }
        Pending::EmptyTarget { ty, scrutinee } => {
            inferred_sort_is_strict(arena, context, ty, inferred, budget)?;
            let empty = arena.insert(Term::Empty);
            let strict_zero = arena.insert_strict_zero();
            pending.push(Pending::ReturnType { ty });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: scrutinee,
                expected: empty,
                sort: Some(strict_zero),
            }));
        }
        Pending::CheckExpected { term, expected } => {
            let sort = inferred_sort_handle(arena, context, expected, inferred, budget)?;
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term,
                expected,
                sort: Some(sort),
            }));
        }
        Pending::CheckLambdaDomain {
            domain,
            body,
            expected_domain,
            codomain,
        } => {
            let shared_domain =
                inferred_sort_handle(arena, context, expected_domain, inferred, budget)?;
            if domain == expected_domain {
                context.bindings.push(domain);
                return Ok(StepOutcome::Next(Operation::Check {
                    term: body,
                    expected: codomain,
                }));
            }
            pending.push(Pending::CheckLambdaAnnotation(CheckLambdaAnnotationFrame {
                domain,
                body,
                expected_domain,
                codomain,
                shared_domain,
            }));
            // The expected domain has already formed. Exact syntax
            // retains that premise; conversion alone cannot form a
            // different annotation whose reduction hides a bad argument.
            if arena.structurally_equal(domain, expected_domain) {
                return Ok(StepOutcome::Value(JudgmentValue::Checked));
            }
            return Ok(StepOutcome::Next(Operation::Check {
                term: domain,
                expected: shared_domain,
            }));
        }
        Pending::CheckActual {
            expected,
            expected_sort,
        } => {
            if inferred == expected {
                return Ok(StepOutcome::Value(JudgmentValue::Checked));
            }
            let Some(shared_type) = expected_sort else {
                pending.push(Pending::CheckActualSort {
                    expected,
                    actual: inferred,
                });
                return Ok(StepOutcome::Next(Operation::Infer(expected)));
            };
            let query = comparison::Query::ordinary(inferred, expected, shared_type);
            pending.push(Pending::Compared(Compared::Check {
                expected,
                actual: inferred,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::CheckActualSort { expected, actual } => {
            let shared_type = inferred_sort_handle(arena, context, expected, inferred, budget)?;
            let query = comparison::Query::ordinary(actual, expected, shared_type);
            pending.push(Pending::Compared(Compared::Check { expected, actual }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::RememberInference { .. }
        | Pending::Compared(_)
        | Pending::ConversionType(_)
        | Pending::ConversionLeft(_)
        | Pending::ConversionRight(_)
        | Pending::ConversionScope { .. }
        | Pending::Conversion(_)
        | Pending::CheckScope { .. }
        | Pending::CheckPairSecond { .. }
        | Pending::CheckLambdaAnnotation(_)
        | Pending::ApplyPair { .. }
        | Pending::ApplySpinePair { .. }
        | Pending::IdentityLeft { .. }
        | Pending::IdentityRight { .. }
        | Pending::ReflexivityValue { .. }
        | Pending::LayerIntroduction { .. }
        | Pending::ReturnType { .. }
        | Pending::CaseScrutinee { .. }
        | Pending::CaseZero { .. }
        | Pending::ReturnApplication { .. }
        | Pending::IdentityEndpoint { .. } => {
            unreachable!("checking continuations consume a completed checking premise")
        }
    }
    Ok(StepOutcome::Value(JudgmentValue::Inferred(inferred)))
}
