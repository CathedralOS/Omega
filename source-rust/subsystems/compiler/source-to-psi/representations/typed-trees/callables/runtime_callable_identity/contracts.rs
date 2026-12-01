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
    let mut bounds =
        signature
            .conformance_bounds
            .iter()
            .map(|bound| {
                let mut parts = vec![
                    name("binder", &symbol(program, bound.binder, context)?),
                    name("trait", &symbol(program, bound.trait_symbol, context)?),
                ];
                parts.extend(bound.lifetime_arguments.iter().map(|lifetime| {
                    index("lifetime", context.lifetime(program, lifetime.as_str()))
                }));
                parts.extend(
                    bound
                        .arguments
                        .iter()
                        .map(|reference| {
                            Ok(typed("argument", type_text(program, *reference, context)?))
                        })
                        .collect::<IdentityResult<Vec<_>>>()?,
                );
                Ok(record("conformance", parts))
            })
            .collect::<IdentityResult<Vec<_>>>()?;
    bounds.sort();
    bounds.dedup();
    Ok(record("conformances", bounds))
}

pub(super) fn clauses(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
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
        program.state_signature_contracts(signature),
        context.binders,
        true,
        &mut projection,
    )?;
    let mut clauses = projected
        .into_iter()
        .map(|clause| {
            let mut parts = Vec::new();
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
            Ok(record(role, parts))
        })
        .collect::<IdentityResult<Vec<_>>>()?;
    clauses.sort();
    clauses.dedup();
    let routes = program
        .state_signature_contracts(signature)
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
            let mut parts = vec![index("subject", value), name("domain", &domain)];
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
    program: &TypedTrees,
    declaration: &crate::source_state::proposition::PropositionDefinition,
    application: &PropositionApplication,
) -> IdentityResult<()> {
    use crate::source_state::proposition::{
        PropositionBinderArgumentKind as Actual, PropositionBinderKind as Formal,
    };
    let formals = program.proposition_binders(declaration);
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

fn with_proposition_scope<T>(
    program: &TypedTrees,
    declaration: &crate::source_state::proposition::PropositionDefinition,
    operands: &[StaticMachineArgument],
    arguments: &[crate::source_state::expression::ExpressionHandle],
    context: &TypeIdentityContext<'_>,
    use_scope: impl FnOnce(&TypeIdentityContext<'_>) -> IdentityResult<T>,
) -> IdentityResult<T> {
    let binders = program.proposition_binders(declaration);
    let parameters = program.proposition_parameters(declaration);
    if binders.len() != operands.len() || parameters.len() != arguments.len() {
        return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    let replacements = binders
        .iter()
        .zip(operands)
        .map(|(binder, argument)| {
            (
                binder.symbol,
                IndexIdentityArgument::StaticArgument(argument),
            )
        })
        .chain(
            parameters
                .iter()
                .zip(arguments)
                .map(|(parameter, argument)| {
                    (
                        parameter.symbol,
                        IndexIdentityArgument::Expression(*argument),
                    )
                }),
        )
        .collect::<Vec<_>>();
    let mut scopes = context.application_scopes.to_vec();
    scopes.push(AppliedTypeIdentityScope {
        declaration: declaration.symbol,
        argument_owner: if context.application_argument_owner.is_valid() {
            context.application_argument_owner
        } else {
            context.application_owner
        },
        arguments: &replacements,
        lifetimes: &[],
    });
    let nested = TypeIdentityContext {
        application_scopes: &scopes,
        ..*context
    };
    use_scope(&nested)
}

pub(super) fn nominal_proposition_endpoint(
    program: &TypedTrees,
    application: &PropositionApplication,
    context: &TypeIdentityContext<'_>,
    active: &[SymbolHandle],
) -> IdentityResult<crate::source_state::proposition::NormalizedPropositionApplicationIdentity> {
    use crate::source_state::proposition::{
        NormalizedEvidenceInterfaceIdentity, NormalizedPropositionApplicationIdentity,
        NormalizedPropositionBinderArgument, PropositionBinderArgumentKind, PropositionBinderKind,
        PropositionEvidenceClassification,
    };
    if !application.proposition.is_valid() || active.contains(&application.proposition) {
        return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
    }
    let declaration = program
        .proposition_definition_by_symbol(application.proposition)
        .ok_or(RuntimeCallableIdentityError::UnresolvedContractFact)?;
    validate_proposition_operand_roles(program, declaration, application)?;
    let operands = application
        .binder_arguments
        .iter()
        .map(|argument| StaticMachineArgument {
            symbol: argument.symbol,
            path: argument.path.clone(),
            const_literal: argument.const_literal.clone(),
            evidence_projection: argument.evidence_projection.clone(),
            ..Default::default()
        })
        .collect::<Vec<_>>();
    let arguments = program
        .expression_table
        .expression_handles(application.arguments);
    with_proposition_scope(
        program,
        declaration,
        &operands,
        arguments,
        context,
        |scope| {
            if let PropositionBody::Transparent {
                proposition: PropositionFormula::Application(expansion),
            } = &declaration.body
            {
                let mut active = active.to_vec();
                active.push(application.proposition);
                return nominal_proposition_endpoint(program, expansion, scope, &active);
            }
            let classification = match &declaration.body {
                PropositionBody::Primitive => PropositionEvidenceClassification::FactOnly,
                PropositionBody::Witness { evidence } => {
                    let evidence_identity = type_text(program, *evidence, scope)?;
                    let head = match program.type_reference_table.type_reference(*evidence) {
                        crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                            Some((*symbol, &[][..]))
                        }
                        crate::source_state::types::TypeReferenceNode::Generic {
                            base_symbol,
                            arguments,
                            ..
                        } => Some((*base_symbol, program.type_reference_handles(*arguments))),
                        _ => None,
                    };
                    let interface = if let Some((trait_symbol, arguments)) =
                        head.filter(|(symbol, _)| {
                            symbol.is_valid()
                                && program.symbols.get(*symbol).kind == symbols::SymbolKind::Trait
                        }) {
                        let root_arguments = arguments
                            .iter()
                            .map(|argument| type_text(program, *argument, scope))
                            .collect::<IdentityResult<Vec<_>>>()?;
                        let requirements =
                            crate::source_state::proposition::normalized_evidence_requirements(
                                program,
                                trait_symbol,
                                &root_arguments,
                            )?;
                        Some(NormalizedEvidenceInterfaceIdentity {
                            trait_symbol,
                            arguments: root_arguments
                                .iter()
                                .map(|argument| program.type_identities.intern(argument))
                                .collect(),
                            requirements,
                        })
                    } else {
                        None
                    };
                    PropositionEvidenceClassification::Witness {
                        evidence: evidence_identity,
                        interface,
                    }
                }
                PropositionBody::Transparent { .. } => {
                    return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
                }
            };
            Ok(NormalizedPropositionApplicationIdentity {
                declaration: declaration.symbol,
                name: declaration.name.as_str().to_owned(),
                binder_arguments: program
                    .proposition_binders(declaration)
                    .iter()
                    .zip(&operands)
                    .map(|(binder, operand)| NormalizedPropositionBinderArgument {
                        kind: match binder.kind {
                            PropositionBinderKind::Type => PropositionBinderArgumentKind::Type,
                            PropositionBinderKind::Const { .. } => {
                                PropositionBinderArgumentKind::Const
                            }
                            PropositionBinderKind::Machine => {
                                PropositionBinderArgumentKind::Machine
                            }
                        },
                        identity: substitution::index_argument(
                            program,
                            IndexIdentityArgument::StaticArgument(operand),
                            context,
                        ),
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
                classification,
            })
        },
    )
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
    let operands = application
        .binder_arguments
        .iter()
        .map(|argument| StaticMachineArgument {
            symbol: argument.symbol,
            path: argument.path.clone(),
            const_literal: argument.const_literal.clone(),
            evidence_projection: argument.evidence_projection.clone(),
            ..Default::default()
        })
        .collect::<Vec<_>>();
    let arguments = program
        .expression_table
        .expression_handles(application.arguments);
    let mut parts = vec![index(
        "declaration",
        substitution::index_argument(
            program,
            IndexIdentityArgument::Subject(application.proposition),
            context,
        ),
    )];
    parts.extend(operands.iter().map(|argument| {
        index(
            "static-argument",
            substitution::index_argument(
                program,
                IndexIdentityArgument::StaticArgument(argument),
                context,
            ),
        )
    }));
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
    let Some(declaration) = program.proposition_definition_by_symbol(application.proposition)
    else {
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
        if !operands.is_empty() || contract.parameters.len() != arguments.len() {
            return Err(RuntimeCallableIdentityError::UnresolvedContractFact);
        }
        return Ok(record("proposition-parameter", parts));
    };
    validate_proposition_operand_roles(program, declaration, application)?;
    with_proposition_scope(
        program,
        declaration,
        &operands,
        arguments,
        context,
        |nested| match &declaration.body {
            PropositionBody::Primitive => Ok(record("primitive-proposition", parts)),
            PropositionBody::Witness { evidence } => {
                parts.push(typed("evidence", type_text(program, *evidence, nested)?));
                Ok(record("witness-proposition", parts))
            }
            PropositionBody::Transparent { proposition: body } => {
                let mut active = active.to_vec();
                active.push(application.proposition);
                match body {
                    PropositionFormula::BooleanExpression(expression) => Ok(record(
                        "boolean-proposition",
                        [index(
                            "expression",
                            substitution::index_argument(
                                program,
                                IndexIdentityArgument::Expression(*expression),
                                nested,
                            ),
                        )],
                    )),
                    PropositionFormula::Application(expansion) => {
                        proposition(program, expansion, nested, &active)
                    }
                }
            }
        },
    )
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
    parts.sort();
    parts.dedup();
    parts.insert(
        0,
        scalar(
            "ceiling",
            if open {
                "open"
            } else if signature.service_reach_is_installation_bound || !visited.is_empty() {
                "installation-bound"
            } else {
                "finite"
            },
        ),
    );
    Ok(record("reach", parts))
}

pub(super) fn invocations(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
    let parameters = program.state_signature_parameters(signature);
    let mut targets = program
        .state_signature_invokes(signature)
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
    targets.sort();
    targets.dedup();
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
            let mut parts = vec![
                name("profile", &symbol(program, definition.symbol, context)?),
                name("subject", &symbol(program, premise.subject.root, context)?),
            ];
            parts.extend(
                premise
                    .subject
                    .projections
                    .iter()
                    .map(|projection| {
                        Ok(name("projection", &symbol(program, *projection, context)?))
                    })
                    .collect::<IdentityResult<Vec<_>>>()?,
            );
            Ok(record("premise", parts))
        })
        .collect::<IdentityResult<Vec<_>>>()?;
    encoded.sort();
    encoded.dedup();
    Ok(record("terminates", encoded))
}

pub(super) fn callbacks(
    program: &TypedTrees,
    signature: &StateSignature,
    context: &TypeIdentityContext<'_>,
) -> IdentityResult<String> {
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
