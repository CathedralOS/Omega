//! Continuation frames that consume an inferred term type in `drive_in_context`.

use super::operations::StepOutcome;
use super::*;

pub(super) fn resume_inferred_frame<'a>(
    arena: &mut TermArena,
    context: &mut Context,
    pending: &mut Vec<Pending<'a>>,
    spines: &mut SpineBuffers,
    inferred_types: &mut InferredTypes,
    frame: Pending<'a>,
    mut inferred: TermHandle,
    budget: &mut Budget,
) -> Result<StepOutcome<'a>, CoreError> {
    match frame {
        Pending::FormationDomain {
            formation,
            domain,
            codomain,
        } => {
            let domain_sort = inferred_sort(arena, context, domain, inferred, budget)?;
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
            let codomain_sort = inferred_sort(arena, context, codomain, inferred, budget)?;
            context.bindings.truncate(prefix);
            let level = domain_sort.level().maximum(codomain_sort.level());
            let sort = match formation {
                Formation::Pi => match codomain_sort {
                    Sort::Strict(_) => Sort::Strict(level),
                    Sort::Type(_) => Sort::Type(level),
                },
                Formation::Sigma => match (domain_sort, codomain_sort) {
                    (Sort::Strict(_), Sort::Strict(_)) => Sort::Strict(level),
                    _ => Sort::Type(level),
                },
            };
            inferred = arena.insert(Term::Sort(sort));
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
            inferred = arena.insert(Term::Pi {
                domain,
                codomain: inferred,
            });
        }
        Pending::PairFirst { second } => {
            pending.push(Pending::PairSecond {
                first_type: inferred,
            });
            return Ok(StepOutcome::Next(Operation::Infer(second)));
        }
        Pending::PairSecond { first_type } => {
            let codomain = shift(arena, inferred, 0, 1);
            inferred = arena.insert(Term::Sigma {
                domain: first_type,
                codomain,
            });
        }
        Pending::ApplyFunction { function, argument } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let Term::Pi { domain, codomain } = *arena.node(head) else {
                return Err(CoreError::NotAFunction {
                    function,
                    actual_type: head,
                });
            };
            if matches!(arena.node(argument), Term::Pair { .. }) {
                pending.push(Pending::ApplyPair { argument, codomain });
                return Ok(StepOutcome::Next(Operation::CheckFormed {
                    term: argument,
                    expected: domain,
                    sort: None,
                }));
            } else {
                pending.push(Pending::ApplyArgument {
                    domain,
                    codomain,
                    argument,
                });
                return Ok(StepOutcome::Next(Operation::Infer(argument)));
            }
        }
        Pending::ApplyArgument {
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
                domain,
                codomain,
                argument,
                argument_type: inferred,
            });
            return Ok(StepOutcome::Next(Operation::Infer(domain)));
        }
        Pending::ApplyDomain {
            domain,
            codomain,
            argument,
            argument_type,
        } => {
            let domain_sort = inferred_sort(arena, context, domain, inferred, budget)?;
            if argument_type == domain {
                return Ok(StepOutcome::Value(JudgmentValue::Inferred(substitute(
                    arena, codomain, argument,
                ))));
            }
            let shared_type = arena.insert(Term::Sort(domain_sort));
            let query = comparison::Query::ordinary(argument_type, domain, shared_type);
            pending.push(Pending::Compared(Compared::Argument {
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
            let domain_sort = inferred_sort(arena, context, domain, inferred, budget)?;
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
            let shared_type = arena.insert(Term::Sort(domain_sort));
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
            let Term::Sigma { domain, codomain } = *arena.node(head) else {
                return Err(CoreError::NotAPair {
                    pair,
                    actual_type: head,
                });
            };
            inferred = if is_first {
                domain
            } else {
                let projected = arena.insert(Term::Fst { pair });
                substitute(arena, codomain, projected)
            };
        }
        Pending::IdentityProof {
            motive,
            base,
            endpoint,
            proof,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let Term::Id {
                ty,
                left: fixed,
                right: recorded,
            } = *arena.node(head)
            else {
                return Err(CoreError::NotAnIdentity {
                    proof,
                    actual_type: head,
                });
            };
            let elimination = IdentityElimination {
                motive,
                base,
                endpoint,
                proof,
                ty,
                fixed,
            };
            pending.push(Pending::IdentityEndpoint {
                elimination,
                recorded,
            });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: endpoint,
                expected: ty,
                sort: None,
            }));
        }
        Pending::IdentityMotiveDomain {
            elimination,
            proof_domain,
            motive_codomain,
            expected_domain,
            prefix,
        } => {
            let sort = inferred_sort(arena, context, proof_domain, inferred, budget)?;
            let shared_domain = arena.insert(Term::Sort(sort));
            let query = comparison::Query::ordinary(proof_domain, expected_domain, shared_domain);
            pending.push(Pending::Compared(Compared::IdentityMotive {
                elimination,
                proof_domain,
                motive_codomain,
                expected_domain,
                prefix,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::MotiveType {
            motive,
            scrutinee_type,
            use_kind,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let Term::Pi { domain, codomain } = *arena.node(head) else {
                return Err(CoreError::NotAFunction {
                    function: motive,
                    actual_type: head,
                });
            };
            pending.push(Pending::MotiveDomain {
                motive,
                domain,
                codomain,
                scrutinee_type,
                use_kind,
            });
            return Ok(StepOutcome::Next(Operation::Infer(domain)));
        }
        Pending::MotiveDomain {
            motive,
            domain,
            codomain,
            scrutinee_type,
            use_kind,
        } => {
            let domain_sort = inferred_sort(arena, context, domain, inferred, budget)?;
            let shared_domain = arena.insert(Term::Sort(domain_sort));
            let query = comparison::Query::ordinary(domain, scrutinee_type, shared_domain);
            pending.push(Pending::Compared(Compared::Motive {
                motive,
                domain,
                codomain,
                scrutinee_type,
                use_kind,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::BoxScrutinee {
            motive,
            body,
            scrutinee,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let Term::Box { ty: payload } = *arena.node(head) else {
                return Err(CoreError::NotABox {
                    scrutinee,
                    actual_type: head,
                });
            };
            pending.push(Pending::MotiveType {
                motive,
                scrutinee_type: head,
                use_kind: MotiveUse::Box {
                    payload,
                    body,
                    scrutinee,
                },
            });
            return Ok(StepOutcome::Next(Operation::Infer(motive)));
        }
        Pending::SquashScrutinee {
            proposition,
            function,
            scrutinee,
        } => {
            let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
            let Term::Squash { ty: carrier } = *arena.node(head) else {
                return Err(CoreError::NotASquash {
                    scrutinee,
                    actual_type: head,
                });
            };
            pending.push(Pending::SquashTarget {
                proposition,
                function,
                carrier,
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
            let function_type = arena.insert(Term::Pi {
                domain: carrier,
                codomain,
            });
            pending.push(Pending::ReturnType { ty: proposition });
            return Ok(StepOutcome::Next(Operation::Check {
                term: function,
                expected: function_type,
            }));
        }
        Pending::IdentityDomain { ty, use_kind } => {
            let sort = inferred_sort(arena, context, ty, inferred, budget)?;
            if sort.is_strict() {
                return Err(CoreError::StrictIdentityDomain { domain: ty });
            }
            match use_kind {
                IdentityUse::Formation { left, right } => {
                    pending.push(Pending::IdentityLeft {
                        ty,
                        right,
                        sort: sort.clone(),
                    });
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
            let sort = inferred_sort(arena, context, ty, inferred, budget)?;
            match (&layer, &sort) {
                (Layer::Squash, Sort::Strict(_)) => {
                    return Err(CoreError::StrictSquashDomain { domain: ty });
                }
                (Layer::Box, Sort::Type(_)) => {
                    return Err(CoreError::NonStrictBoxDomain { domain: ty });
                }
                (Layer::Squash, Sort::Type(_)) | (Layer::Box, Sort::Strict(_)) => {}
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
            pending.push(Pending::ReturnType { ty });
            return Ok(StepOutcome::Next(Operation::CheckFormed {
                term: scrutinee,
                expected: empty,
                sort: Some(Sort::Strict(crate::term::Level::Constant(0))),
            }));
        }
        Pending::CheckExpected { term, expected } => {
            let sort = inferred_sort(arena, context, expected, inferred, budget)?;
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
            let domain_sort = inferred_sort(arena, context, expected_domain, inferred, budget)?;
            if domain == expected_domain {
                context.bindings.push(domain);
                return Ok(StepOutcome::Next(Operation::Check {
                    term: body,
                    expected: codomain,
                }));
            }
            let shared_domain = arena.insert(Term::Sort(domain_sort));
            pending.push(Pending::CheckLambdaAnnotation {
                domain,
                body,
                expected_domain,
                codomain,
                shared_domain,
            });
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
            let Some(expected_sort) = expected_sort else {
                pending.push(Pending::CheckActualSort {
                    expected,
                    actual: inferred,
                });
                return Ok(StepOutcome::Next(Operation::Infer(expected)));
            };
            let shared_type = arena.insert(Term::Sort(expected_sort));
            let query = comparison::Query::ordinary(inferred, expected, shared_type);
            pending.push(Pending::Compared(Compared::Check {
                expected,
                actual: inferred,
            }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::CheckActualSort { expected, actual } => {
            let expected_sort = inferred_sort(arena, context, expected, inferred, budget)?;
            let shared_type = arena.insert(Term::Sort(expected_sort));
            let query = comparison::Query::ordinary(actual, expected, shared_type);
            pending.push(Pending::Compared(Compared::Check { expected, actual }));
            return Ok(StepOutcome::Next(Operation::Convert(query)));
        }
        Pending::RememberInference { .. }
        | Pending::Compared(_)
        | Pending::ConversionType(_)
        | Pending::ConversionLeft { .. }
        | Pending::ConversionRight { .. }
        | Pending::ConversionScope { .. }
        | Pending::Conversion(_)
        | Pending::CheckScope { .. }
        | Pending::CheckPairSecond { .. }
        | Pending::CheckLambdaAnnotation { .. }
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
        | Pending::IdentityEndpoint { .. }
        | Pending::IdentityBase { .. } => {
            unreachable!("checking continuations consume a completed checking premise")
        }
    }
    Ok(StepOutcome::Value(JudgmentValue::Inferred(inferred)))
}
