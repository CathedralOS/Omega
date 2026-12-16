//! Normalize callable contract conformances, clauses, propositions, reach
//! ceilings, invocations, termination, and callbacks into canonical identity
//! strings.

use super::*;

pub(crate) fn machine_contract(
    program: &TypedTrees,
    contract: &MachineParameterContract,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    Ok(match contract {
        MachineParameterContract::RequirementIdentity => {
            scalar("machine-binder", "requirement-identity")
        }
        MachineParameterContract::Structural(signature) => record(
            "machine-binder",
            [normalize_signature(program, signature, context)?],
        ),
        MachineParameterContract::Nominal {
            receiving_trait,
            receiving_arguments,
            trait_definition,
            requirement,
            trait_arguments,
            instantiated,
        } => {
            let signature = match instantiated.as_deref() {
                Some(signature) => signature,
                None => {
                    let definition = program
                        .trait_definition_by_symbol(*trait_definition)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedStaticContract)?;
                    if !definition.type_parameters.is_empty()
                        || !definition.lifetime_parameters.is_empty()
                        || !trait_arguments.is_empty()
                    {
                        return Err(RuntimeCallableIdentityError::UnresolvedStaticContract);
                    }
                    program
                        .trait_machine_signature_by_symbol(definition, *requirement)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedStaticContract)?
                }
            };
            if context.callable_operand_shape {
                return Ok(record(
                    "machine-binder",
                    [normalize_signature(program, signature, context)?],
                ));
            }
            let mut parts = vec![
                name(
                    "receiving-trait",
                    &symbol(program, *receiving_trait, context)?,
                ),
                name(
                    "declaring-trait",
                    &symbol(program, *trait_definition, context)?,
                ),
                name("requirement", &symbol(program, *requirement, context)?),
            ];
            parts.push(record(
                "receiving-arguments",
                receiving_arguments
                    .iter()
                    .map(|reference| {
                        Ok(typed("argument", type_text(program, *reference, context)?))
                    })
                    .collect::<IdentityResult<Vec<_>>>()?,
            ));
            parts.push(record(
                "trait-arguments",
                trait_arguments
                    .iter()
                    .map(|reference| {
                        Ok(typed("argument", type_text(program, *reference, context)?))
                    })
                    .collect::<IdentityResult<Vec<_>>>()?,
            ));
            parts.push(normalize_signature(program, signature, context)?);
            record("nominal-machine-binder", parts)
        }
    })
}

pub(super) fn conformances(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    if signature.conformance_bounds.is_empty() {
        return Ok(record("conformances", std::iter::empty()));
    }
    let mut bounds =
        signature
            .conformance_bounds
            .iter()
            .map(|bound| {
                let mut parts =
                    Vec::with_capacity(2 + bound.lifetime_arguments.len() + bound.arguments.len());
                parts.push(name("binder", &symbol(program, bound.binder, context)?));
                parts.push(name(
                    "trait",
                    &symbol(program, bound.trait_symbol, context)?,
                ));
                parts.extend(bound.lifetime_arguments.iter().map(|lifetime| {
                    index("lifetime", context.lifetime(program, lifetime.as_str()))
                }));
                for reference in &bound.arguments {
                    parts.push(typed("argument", type_text(program, *reference, context)?));
                }
                Ok(record("conformance", parts))
            })
            .collect::<IdentityResult<Vec<_>>>()?;
    sort_and_dedup_strings(&mut bounds);
    Ok(record("conformances", bounds))
}

fn sort_and_dedup_strings(items: &mut Vec<String>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    items.sort_unstable();
    items.dedup();
}

pub(super) fn clauses(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    let raw_contracts = program.state_signature_contracts(signature);
    let mut projection = ContractIdentityContext {
        type_identity: |reference, _: &[(SymbolHandle, String)]| {
            Ok::<_, RuntimeCallableIdentityError>(
                program
                    .type_identities
                    .intern(&type_text(program, reference, context)?),
            )
        },
        fact_identity: |source: &ProofFact, _: &[(SymbolHandle, String)]| {
            fact(program, source, context)
        },
        symbol_identity: |selected, _: &[(SymbolHandle, String)]| {
            context.name(program, selected, "")
        },
        crash_cause: |cause| match cause {
            crate::source_state::signature::CrashCause::Trap => {
                semantic_vocabulary::CrashCause::Trap
            }
            crate::source_state::signature::CrashCause::Abort => {
                semantic_vocabulary::CrashCause::Abort
            }
        },
    };
    // Only the clauses are read here; the signature's parameter and result
    // identities are its own parts (`normalize_signature`). Projecting the
    // whole callable would also spell the result, which a signature without
    // `->` does not have.
    let projected = contract_structure::declared_contracts_with(
        program,
        raw_contracts,
        context.binders,
        true,
        &mut projection,
    )?;
    let mut clauses = Vec::with_capacity(projected.len() + 1);
    for clause in projected {
        let mut parts = Vec::with_capacity(3);
        let role = match clause.kind {
            DeclaredContractKind::Requires => "requires",
            DeclaredContractKind::Ensures => "ensures",
            DeclaredContractKind::EnsuresForResultCase { data, case } => {
                parts.extend([name("data", &data), name("case", &case)]);
                "ensures-case"
            }
            DeclaredContractKind::Crashes(cause) => {
                parts.push(scalar(
                    "cause",
                    match cause {
                        semantic_vocabulary::CrashCause::Trap => "trap",
                        semantic_vocabulary::CrashCause::Abort => "abort",
                    },
                ));
                "crashes"
            }
        };
        parts.push(match clause.fact {
            Some(fact) => encode_fact(program, fact)?,
            None => scalar("guard", "unconditional"),
        });
        clauses.push(record(role, parts));
    }
    sort_and_dedup_strings(&mut clauses);
    let routes = raw_contracts
        .iter()
        .any(|contract| matches!(contract.kind, SignatureContractKind::Crashes { .. }));
    let crash_interface = match (signature.contract_axes.crashes, routes) {
        (language_core::CrashAxis::Closed(language_core::CrashClauseBound::None), false) => "none",
        (language_core::CrashAxis::Closed(language_core::CrashClauseBound::Routes), true) => {
            "routes"
        }
        (language_core::CrashAxis::Open, false) => "open",
        _ => return Err(RuntimeCallableIdentityError::UnresolvedContractFact),
    };
    clauses.push(scalar("crash-interface", crash_interface));
    Ok(record("clauses", clauses))
}

fn fact(
    program: &TypedTrees,
    fact: &ProofFact,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<DeclaredContractFact> {
    if let ProofFact::Proposition(application) = fact {
        return Ok(DeclaredContractFact::Proposition(proposition(
            program,
            application,
            context,
            &[],
        )?));
    }
    contract_structure::project_declared_fact_with(
        program,
        fact,
        |expression| {
            program
                .expression_table
                .expression_is_valid(expression)
                .then(|| {
                    substitution::index_argument(
                        program,
                        IndexIdentityArgument::Expression(expression),
                        context,
                    )
                })
        },
        |reference| {
            type_text(program, reference, context)
                .ok()
                .map(|text| program.type_identities.intern(&text))
        },
        |selected| {
            if !selected.is_valid() {
                substitution::rejected(context);
            }
            context.name(program, selected, "")
        },
        |_| None,
    )
    .ok_or(RuntimeCallableIdentityError::UnresolvedContractFact)
}

fn encode_fact(program: &TypedTrees, fact: DeclaredContractFact) -> IdentityResult<String> {
    Ok(match fact {
        DeclaredContractFact::Expression(expression) => index("expression", expression),
        DeclaredContractFact::Membership {
            value,
            domain,
            arguments,
        } => {
            let mut parts = Vec::with_capacity(2 + arguments.len());
            parts.push(index("subject", value));
            parts.push(name("domain", &domain));
            for argument in arguments {
                parts.push(typed(
                    "argument",
                    program
                        .type_identity_text(argument)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedType)?,
                ));
            }
            record("membership", parts)
        }
        DeclaredContractFact::Proposition(value) => value,
        DeclaredContractFact::ContentConservation(_) => {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        }
    })
}

fn validate_proposition_operand_roles(
    formals: &arena::RootRows<'_, crate::source_state::proposition::PropositionBinder>,
    application: &PropositionApplication,
) -> IdentityResult<()> {
    use crate::source_state::proposition::{
        PropositionBinderArgumentKind as Actual, PropositionBinderKind as Formal,
    };
    if formals.len() != application.binder_arguments.len()
        || formals
            .iter()
            .zip(&application.binder_arguments)
            .any(|(formal, actual)| {
                !matches!(
                    (&formal.kind, actual.kind),
                    (Formal::Type, Actual::Type)
                        | (Formal::Const { .. }, Actual::Const)
                        | (Formal::Machine, Actual::Machine)
                )
            })
    {
        return Err(RuntimeCallableIdentityError::UnresolvedStaticContract);
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn nominal_proposition_endpoint(
    program: &TypedTrees,
    application: &PropositionApplication,
    context: &TypeIdentityContext<'_>,
    active: &[SymbolHandle],
) -> IdentityResult<crate::source_state::proposition::NormalizedPropositionApplicationIdentity> {
    use crate::source_state::proposition::{
        NormalizedPropositionApplicationIdentity, NormalizedPropositionBinderArgument,
        PropositionBinderArgumentKind, PropositionBinderKind,
    };
    if !application.proposition.is_valid() || active.contains(&application.proposition) {
        return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    let declaration = program
        .proposition_definition_by_symbol(application.proposition)
        .ok_or(RuntimeCallableIdentityError::UnresolvedContractFact)?;
    let formals = program.proposition_binders(declaration);
    validate_proposition_operand_roles(&formals, application)?;
    let arguments = program
        .expression_table
        .expression_handles(application.arguments);
    if program.proposition_parameters(declaration).len() != arguments.len() {
        return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    Ok(NormalizedPropositionApplicationIdentity {
        declaration: declaration.symbol,
        name: declaration.name.as_str().to_owned(),
        binder_arguments: formals
            .iter()
            .zip(&application.binder_arguments)
            .map(|(binder, argument)| {
                let operand = StaticMachineArgument {
                    symbol: argument.symbol,
                    path: argument.path.clone(),
                    const_literal: argument.const_literal.clone(),
                    evidence_projection: argument.evidence_projection.clone(),
                    ..Default::default()
                };
                NormalizedPropositionBinderArgument {
                    kind: match binder.kind {
                        PropositionBinderKind::Type => PropositionBinderArgumentKind::Type,
                        PropositionBinderKind::Const { .. } => PropositionBinderArgumentKind::Const,
                        PropositionBinderKind::Machine => PropositionBinderArgumentKind::Machine,
                    },
                    identity: substitution::index_argument(
                        program,
                        IndexIdentityArgument::StaticArgument(&operand),
                        context,
                    ),
                }
            })
            .collect(),
        arguments: arguments
            .iter()
            .map(|argument| {
                substitution::index_argument(
                    program,
                    IndexIdentityArgument::Expression(*argument),
                    context,
                )
            })
            .collect(),
    })
}

fn proposition(
    program: &TypedTrees,
    application: &PropositionApplication,
    context: &TypeIdentityContext<'_>,
    active: &[SymbolHandle],
) -> IdentityResult<String> {
    if !application.proposition.is_valid() || active.contains(&application.proposition) {
        return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    let arguments = program
        .expression_table
        .expression_handles(application.arguments);
    let record_kind = if let Some(declaration) =
        program.proposition_definition_by_symbol(application.proposition)
    {
        let formals = program.proposition_binders(declaration);
        validate_proposition_operand_roles(&formals, application)?;
        if program.proposition_parameters(declaration).len() != arguments.len() {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        }
        "primitive-proposition"
    } else {
        if program.symbols.get(application.proposition).kind
            != symbols::SymbolKind::PropositionParameter
        {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        }
        let parameter = program
            .first_data_type_parameter_by_symbol(application.proposition)
            .ok_or(RuntimeCallableIdentityError::UnresolvedContractFact)?;
        let TypeParameterKind::Proposition { contract } = &parameter.kind else {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        };
        if !application.binder_arguments.is_empty() || contract.parameters.len() != arguments.len()
        {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        }
        "proposition-parameter"
    };
    let mut parts = Vec::with_capacity(1 + application.binder_arguments.len() + arguments.len());
    parts.push(index(
        "declaration",
        substitution::index_argument(
            program,
            IndexIdentityArgument::Subject(application.proposition),
            context,
        ),
    ));
    for argument in &application.binder_arguments {
        let operand = StaticMachineArgument {
            symbol: argument.symbol,
            path: argument.path.clone(),
            const_literal: argument.const_literal.clone(),
            evidence_projection: argument.evidence_projection.clone(),
            ..Default::default()
        };
        parts.push(index(
            "static-argument",
            substitution::index_argument(
                program,
                IndexIdentityArgument::StaticArgument(&operand),
                context,
            ),
        ));
    }
    parts.extend(arguments.iter().map(|argument| {
        index(
            "argument",
            substitution::index_argument(
                program,
                IndexIdentityArgument::Expression(*argument),
                context,
            ),
        )
    }));
    Ok(record(record_kind, parts))
}

pub(super) fn reach(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    let mut row = signature.service_reach_row;
    let mut visited = Vec::new();
    let open = signature.contract_axes.reaches.is_open() || row.0 == 0;
    while let Some(bound) = program.service_reach_rows.abstract_bound(row) {
        if visited.contains(&row) {
            return Err(RuntimeCallableIdentityError::UnresolvedServiceReach);
        }
        visited.push(row);
        row = bound;
    }
    if !open && (row.0 == 0 || row.0 as usize > program.service_reach_rows.len()) {
        return Err(RuntimeCallableIdentityError::UnresolvedServiceReach);
    }
    let mut parts = program
        .service_reach_rows
        .services(row)
        .iter()
        .map(|service| {
            let definition = program
                .service_reaches
                .definition(*service)
                .ok_or(RuntimeCallableIdentityError::UnresolvedServiceReach)?;
            if definition.application.is_some() {
                Ok(name(
                    "service-application",
                    &program
                        .service_reach_application_identity(*service)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedServiceReach)?,
                ))
            } else {
                Ok(name(
                    "service",
                    &symbol(program, definition.symbol, context)?,
                ))
            }
        })
        .collect::<IdentityResult<Vec<_>>>()?;
    for authored in program.authored_service_reach_rows_for(signature.symbol) {
        for target in &authored.targets {
            match target.service {
                crate::source_state::signature::ReachSubject::Service(id) => {
                    program
                        .service_reaches
                        .definition(id)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedServiceReach)?;
                }
                crate::source_state::signature::ReachSubject::Static(symbol)
                    if symbol.is_valid() =>
                {
                    parts.push(index(
                        "static-dependency",
                        substitution::index_argument(
                            program,
                            IndexIdentityArgument::Subject(symbol),
                            context,
                        ),
                    ));
                }
                _ => return Err(RuntimeCallableIdentityError::UnresolvedServiceReach),
            }
        }
    }
    sort_and_dedup_strings(&mut parts);
    let ceiling = scalar(
        "ceiling",
        if open {
            "open"
        } else if signature.service_reach_is_installation_bound || !visited.is_empty() {
            "installation-bound"
        } else {
            "finite"
        },
    );
    Ok(record("reach", std::iter::once(ceiling).chain(parts)))
}

pub(super) fn invocations(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    let invokes = program.state_signature_invokes(signature);
    if invokes.is_empty() {
        return Ok(record("invokes", std::iter::empty()));
    }
    let parameters = program.state_signature_parameters(signature);
    let mut targets = invokes
        .iter()
        .map(|invocation| {
            Ok(match invocation.target {
                AuthoredInvocationTarget::Unresolved | AuthoredInvocationTarget::Undeclared => {
                    return Err(RuntimeCallableIdentityError::UnresolvedInvocation);
                }
                AuthoredInvocationTarget::Parameter {
                    ordinal,
                    symbol: selected,
                } => {
                    if parameters
                        .get(ordinal as usize)
                        .is_none_or(|parameter| parameter.symbol != selected)
                    {
                        return Err(RuntimeCallableIdentityError::UnresolvedInvocation);
                    }
                    name("parameter", &symbol(program, selected, context)?)
                }
                AuthoredInvocationTarget::AppliedService(id) => name(
                    "service-application",
                    &program
                        .service_reach_application_identity(id)
                        .ok_or(RuntimeCallableIdentityError::UnresolvedInvocation)?,
                ),
                AuthoredInvocationTarget::Service(selected) => {
                    name("service", &symbol(program, selected, context)?)
                }
            })
        })
        .collect::<IdentityResult<Vec<_>>>()?;
    sort_and_dedup_strings(&mut targets);
    Ok(record("invokes", targets))
}

pub(super) fn termination(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    let source_declarations::TerminationGuarantee::Terminates { premises } =
        &signature.termination_guarantee
    else {
        return Ok(scalar("termination", "none"));
    };
    if premises.is_empty() {
        return Ok(record("terminates", std::iter::empty()));
    }
    let mut encoded = premises
        .iter()
        .map(|premise| {
            let mut definitions = program
                .domain_definitions()
                .iter()
                .filter(|definition| definition.semantic_id == premise.profile);
            let definition = definitions
                .next()
                .ok_or(RuntimeCallableIdentityError::UnresolvedProgress)?;
            if definitions.next().is_some() {
                return Err(RuntimeCallableIdentityError::UnresolvedProgress);
            }
            let mut parts = Vec::with_capacity(2 + premise.subject.projections.len());
            parts.push(name(
                "profile",
                &symbol(program, definition.symbol, context)?,
            ));
            parts.push(name(
                "subject",
                &symbol(program, premise.subject.root, context)?,
            ));
            for projection in &premise.subject.projections {
                parts.push(name("projection", &symbol(program, *projection, context)?));
            }
            Ok(record("premise", parts))
        })
        .collect::<IdentityResult<Vec<_>>>()?;
    sort_and_dedup_strings(&mut encoded);
    Ok(record("terminates", encoded))
}

pub(super) fn callbacks(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    if signature.native_callback_parameters.is_empty() {
        return Ok(record("native-callbacks", std::iter::empty()));
    }
    let binders = program.state_signature_type_parameters(signature);
    Ok(record(
        "native-callbacks",
        signature
            .native_callback_parameters
            .iter()
            .map(|callback| {
                let mut matching = binders.iter().filter(|binder| {
                    binder.name == callback.binder
                        && matches!(binder.kind, TypeParameterKind::Machine { .. })
                });
                let binder = matching
                    .next()
                    .ok_or(RuntimeCallableIdentityError::UnresolvedStaticContract)?;
                if matching.next().is_some() {
                    return Err(RuntimeCallableIdentityError::UnresolvedStaticContract);
                }
                Ok(record(
                    "callback",
                    [
                        scalar("native-ordinal", &callback.native_ordinal.to_string()),
                        name("binder", &symbol(program, binder.symbol, context)?),
                    ],
                ))
            })
            .collect::<IdentityResult<Vec<_>>>()?,
    ))
}
