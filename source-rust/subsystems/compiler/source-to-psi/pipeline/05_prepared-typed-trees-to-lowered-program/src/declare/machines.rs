use super::*;

/// Callable headers retain exact source identities after source is released.
/// Prepare the source and service identities once, then stamp real bodies and
/// requirement descriptions without giving a requirement an executable body.
pub(crate) fn declare(
    typed: &TypedTrees,
    program: &crate::read::Program<'_>,
    binder_reach: &arena::IdTable<MachineId, BinderReach>,
    checking_envelopes: &IdTable<
        MachineId,
        Option<terminal_check_tables::contracts::StaticCallableEnvelope>,
    >,
    forwarded_calls: &IdTable<MachineId, Vec<terminal_psi::ClosedForwardedCall>>,
    installed_interrupt_sites: &[(MachineId, semantic_vocabulary::OperationId, usize)],
    elaboration: &mut Elaboration,
    parallel: bool,
    caller_entries: &mut Vec<terminal_psi::TerminalPreparedActivationEntry>,
) -> Result<Vec<(MachineId, PreparedApplication)>, DeclarationError> {
    let machines = &program.symbols;
    let signatures = &program.signatures;
    let sources = program.exact_toolchain_sources();
    // A service is committed to by its portable identity, never by its
    // module-local number.
    let services: Vec<(semantic_vocabulary::ServiceId, String)> = elaboration
        .module
        .interfaces
        .services
        .iter()
        .map(|service| {
            (
                service.id,
                elaboration
                    .module
                    .identities
                    .text(service.identity)
                    .unwrap_or_default()
                    .to_owned(),
            )
        })
        .collect();
    let identities_of = |row: &[semantic_vocabulary::ServiceId]| {
        row.iter()
            .map(|service| {
                services
                    .iter()
                    .find(|(id, _)| id == service)
                    .map(|(_, identity)| identity.as_str())
                    .filter(|identity| !identity.is_empty())
                    .ok_or("a published service has no identity")
            })
            .collect::<Result<Vec<_>, _>>()
    };
    if program.is_generic_check_form()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.static_reach_applications.is_empty()
    {
        let mut requirements = elaboration.requirements.clone();
        requirements.sort_unstable();
        if requirements
            .iter()
            .any(|id| elaboration.requirement_ceilings.get(*id).is_none())
        {
            return Err("static reach lost an abstract requirement's exact bounds".into());
        }
        elaboration.static_reach_summaries = terminal_semantics::static_reach::derive(
            &elaboration.module,
            &elaboration.static_reach_parameters,
            &elaboration.static_reach_applications,
            |id| {
                requirements.binary_search(&id).ok().and_then(|_| {
                    elaboration
                        .requirement_ceilings
                        .get(id)
                        .map(|row| match &row.reaches {
                            crate::Ceiling::Inferred => None,
                            crate::Ceiling::Authored(reach) => Some(reach.as_slice()),
                        })
                })
            },
            |header| {
                let (_, selection) = selected::source_selection(program, header.id).ok()?;
                Some(selection.body)
            },
        )?;
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    // Anonymous invocation source has exact local declaration identities, not
    // portable toolchain ownership. Keep those declarations available to the
    // lowered authority judgment without exporting a fabricated source hash.
    let sources = match sources {
        Err(_) if identities.is_invocation_scoped() => Ok(&[][..]),
        sources => sources,
    };
    let mut prepared = Vec::new();
    let requirements_list = &elaboration.requirements;
    let static_reach_summaries = &elaboration.static_reach_summaries;
    let static_reach_parameters = &elaboration.static_reach_parameters;
    let declare_machine = |machine: &TerminalMachine,
                           source_signature: Option<&Signature>,
                           identities: &mut TerminalIdentityTableBuilder|
     -> Result<PreparedDeclaration, &'static str> {
        match (
            &sources,
            machines.get(machine.id),
            signatures.get(machine.id),
        ) {
            (Ok(sources), Some(symbol), Some(signature)) => {
                let envelope = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelope(machine.id);
                let generic = if envelope.is_none()
                    && program.is_generic_check_form()
                    && typed
                        .machine_by_symbol(*symbol)
                        .is_some_and(|source| crate::is_generic_template(typed, source))
                {
                    Some(
                        static_reach_summaries
                            .binary_search_by_key(&machine.id, |row| row.machine)
                            .ok()
                            .map(|position| &static_reach_summaries[position])
                            .ok_or("generic template has no retained reach dependency")?,
                    )
                } else {
                    None
                };
                let reach = identities_of(
                    generic.map_or(machine.published_service_ceiling.as_slice(), |summary| {
                        summary.term.concrete.as_slice()
                    }),
                )?;
                let entries = identities_of(&machine.published_synchronous_entries)?;
                let operational = match (envelope, generic) {
                    (Some(envelope), _) => [envelope.suspends, envelope.blocks],
                    (None, Some(_)) => [
                        signature
                            .operational
                            .suspension
                            .ok_or("generic template has no suspension bound")?,
                        signature
                            .operational
                            .blocking
                            .ok_or("generic template has no blocking bound")?,
                    ],
                    (None, None) if source_signature.is_some() => [
                        signature
                            .operational
                            .suspension
                            .ok_or("missing root suspension bound")?,
                        signature
                            .operational
                            .blocking
                            .ok_or("missing root blocking bound")?,
                    ],
                    (None, None) => {
                        return Err("the machine has no completed operational envelope");
                    }
                };
                let (mut declaration, mut application) = declaration(
                    typed,
                    sources,
                    *symbol,
                    source_signature.unwrap_or(signature),
                    machine,
                    Published {
                        reach: &reach,
                        entries: &entries,
                        operational,
                    },
                    binder_reach
                        .get(machine.id)
                        .ok_or("a machine has no prepared binder reach row")?,
                    identities,
                )?;
                let Some(summary) = generic else {
                    if let Some(application) = &mut application {
                        application.authored_terminates =
                            crate::read::services::enclosing_authored_terminates(typed, *symbol);
                        if let Some(calls) = forwarded_calls.get(machine.id) {
                            application.forwarded_calls = calls.clone();
                            application
                                .forwarded_calls
                                .sort_unstable_by_key(|call| call.site);
                        }
                    }
                    return Ok(PreparedDeclaration::Runtime(declaration, application));
                };
                let term = &summary.term;
                if application.is_some() {
                    return Err("an open generic application needs its retained template capture");
                }
                let binder_position = |requirement: MachineId| -> Result<u32, &'static str> {
                    let mut origins = static_reach_parameters
                        .iter()
                        .filter(|row| row.owner == machine.id && row.requirement == requirement);
                    let origin = origins
                        .next()
                        .ok_or("generic reach escapes its originating static binder")?;
                    if origins.next().is_some() {
                        return Err("generic reach has multiple originating static binders");
                    }
                    Ok(origin.parameter)
                };
                let mut projections = Vec::with_capacity(term.parameters.len());
                for requirement in &term.parameters {
                    let parameter = binder_position(*requirement)?;
                    if program
                        .machine_context(*requirement)
                        .map(|row| &row.value_arguments)
                        .is_none_or(|arguments| !arguments.is_empty())
                    {
                        return Err(
                            "generic reach member needs its retained static value substitutions",
                        );
                    }
                    let member = *machines
                        .get(*requirement)
                        .ok_or("generic reach member lost its source declaration")?;
                    projections.push(
                        terminal_check_tables::contracts::GenericCallbackDependency {
                            parameter,
                            requirement: *requirement,
                            member: semantic_identity(typed, member, identities)?,
                        },
                    );
                }
                let suspension = summary.suspension.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let blocking = summary.blocking.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let crashes = [
                    summary.crashes[0].substitute(|requirement| {
                        Ok(terminal_psi::ContractDependency::parameter(
                            binder_position(requirement)?,
                            true,
                        ))
                    })?,
                    summary.crashes[1].substitute(|requirement| {
                        Ok(terminal_psi::ContractDependency::parameter(
                            binder_position(requirement)?,
                            true,
                        ))
                    })?,
                ];
                let termination = summary.termination.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let checking = checking_envelopes
                    .get(machine.id)
                    .and_then(Option::as_ref)
                    .ok_or("generic template lost its known invocation and operational limits")?;
                let base_contract = declaration.contract;
                declaration.contract = terminal_semantics::static_reach::template_commitment(
                    base_contract,
                    &term.concrete,
                    projections
                        .iter()
                        .map(|projection| {
                            Ok((
                                projection.parameter,
                                identities
                                    .text(projection.member)
                                    .ok_or("generic reach member has no portable identity")?,
                            ))
                        })
                        .collect::<Result<Vec<_>, &'static str>>()?,
                    &checking.invocations,
                    &suspension,
                    &blocking,
                    &crashes,
                    &termination,
                    &None,
                    |id| {
                        services
                            .iter()
                            .find(|(service, _)| *service == id)
                            .map(|(_, identity)| identity.as_str())
                    },
                )?;
                Ok(PreparedDeclaration::Generic(
                    terminal_check_tables::contracts::GenericCallableDeclaration {
                        machine: machine.id,
                        envelope: checking.clone(),
                        declaration,
                        base_contract,
                        reach: term.clone(),
                        suspension,
                        blocking,
                        crashes,
                        termination,
                        write_frame: None,
                        projections,
                    },
                ))
            }
            (Err(_), _, _) => Err("a toolchain source has no exact identity"),
            _ => Err("the machine has no typed-tree declaration"),
        }
    };
    // The requirement stays bodyless. Keep its declaration commitment in
    // the verification unit until the checker has a verdict on the root.
    elaboration.root_witness_callees = program
        .root_witness_callees
        .iter()
        .map(|(requirement, body, signature, write_frame)| {
            let (requirement, body) = (*requirement, *body);
            let declaration = elaboration
                .module
                .machine(requirement)
                .and_then(|machine| declare_machine(machine, Some(signature), &mut identities).ok())
                .and_then(|prepared| match prepared {
                    PreparedDeclaration::Runtime(mut declaration, None) => {
                        declaration.contract = terminal_psi::commit_published_write_frame(
                            declaration.contract,
                            write_frame.as_deref(),
                        );
                        Some(declaration)
                    }
                    _ => None,
                });
            terminal_check_tables::program::RootWitnessCallee {
                requirement,
                body,
                declaration,
            }
        })
        .collect();
    let mut outcomes_list: Vec<(MachineId, Result<PreparedDeclaration, &'static str>)> =
        Vec::with_capacity(elaboration.module.machines.len());
    if parallel && !identities.is_invocation_scoped() && elaboration.module.machines.len() >= 2 {
        use rayon::prelude::*;
        let per_machine: Vec<_> = elaboration
            .module
            .machines
            .par_iter()
            .with_max_len(1)
            .map(|machine| {
                if requirements_list.contains(&machine.id) {
                    return None;
                }
                let mut local_identities = TerminalIdentityTableBuilder::default();
                let stated = declare_machine(machine, None, &mut local_identities);
                Some((machine.id, stated, local_identities))
            })
            .collect();
        for entry in per_machine.into_iter().flatten() {
            let (id, mut stated, local_identities) = entry;
            let remap = build_identity_remap(&local_identities, &mut identities);
            match &mut stated {
                Ok(PreparedDeclaration::Runtime(declaration, application)) => {
                    remap_machine_declaration(&remap, declaration);
                    if let Some(application) = application {
                        for parameter in &mut application.telescope {
                            if let PreparedParameter::Machine { selected, .. } = parameter {
                                *selected = remap_index(&remap, *selected);
                            }
                        }
                    }
                }
                Ok(PreparedDeclaration::Generic(generic)) => {
                    remap_machine_declaration(&remap, &mut generic.declaration);
                    for projection in &mut generic.projections {
                        projection.member = remap_index(&remap, projection.member);
                    }
                }
                Err(_) => {}
            }
            outcomes_list.push((id, stated));
        }
    } else {
        for machine in &elaboration.module.machines {
            if requirements_list.contains(&machine.id) {
                continue;
            }
            let stated = declare_machine(machine, None, &mut identities);
            outcomes_list.push((machine.id, stated));
        }
    }
    let mut outcome_cursor = 0;
    for machine in &mut elaboration.module.machines {
        // A requirement stands for a contract, not a source-produced body.
        if elaboration.requirements.contains(&machine.id) {
            continue;
        }
        let (owner, stated) = &mut outcomes_list[outcome_cursor];
        debug_assert_eq!(*owner, machine.id);
        outcome_cursor += 1;
        let stated = std::mem::replace(stated, Err("declaration already consumed"));
        match stated {
            Ok(PreparedDeclaration::Runtime(declaration, application)) => {
                machine.declaration = Some(declaration);
                if let Some(application) = application {
                    prepared.push((machine.id, application));
                }
            }
            Ok(PreparedDeclaration::Generic(declaration)) => {
                elaboration.generic_callable_declarations.push(declaration);
            }
            Err(reason) => elaboration.undeclared.push((machine.id, reason)),
        }
    }
    let result = (|| {
        requirement_applications::complete_callbacks(
            program,
            &mut elaboration.module,
            &mut identities,
            caller_entries,
        )?;
        installed_interrupts::publish(
            program,
            installed_interrupt_sites,
            &mut elaboration.module,
            &mut identities,
        )?;
        for definition in program.predicate_definitions.iter().flatten() {
            let declaration = semantic_identity(typed, definition.symbol, &mut identities)?;
            elaboration
                .module
                .scalars
                .scalar_predicate_definitions
                .push(terminal_psi::ScalarPredicateDefinition {
                    declaration,
                    parameters: definition.parameters.clone(),
                    type_parameters: definition.type_parameters.clone(),
                    body: definition.body.clone(),
                });
            elaboration.predicate_sources.push(crate::PredicateSource {
                declaration,
                name: typed.symbols.display_path(definition.symbol, "::"),
                machine: definition.diagnostic,
                source_span: typed
                    .symbols
                    .symbol_provenance_source_span(definition.symbol)
                    .filter(|span| *span != source_text::SourceSpan::default()),
            });
        }
        elaboration
            .module
            .scalars
            .scalar_predicate_definitions
            .sort_unstable_by_key(|definition| definition.declaration);
        if elaboration
            .module
            .scalars
            .scalar_predicate_definitions
            .windows(2)
            .any(|pair| pair[0].declaration == pair[1].declaration)
        {
            return Err("mathematical definitions share one declaration identity");
        }
        elaboration
            .predicate_sources
            .sort_unstable_by_key(|source| source.declaration);
        if elaboration
            .module
            .execution
            .declaration_contracts
            .is_empty()
            && program.applied_operations.is_empty()
            && !selected::has_direct_machine_conformers(typed, program, &elaboration.module)
        {
            return Ok(());
        }
        let sources =
            sources.map_err(|_| "a public requirement toolchain source has no exact identity")?;
        for contract in &mut elaboration.module.execution.declaration_contracts {
            let original = *program
                .declaration_representatives
                .get(contract.id)
                .ok_or("public contract lost its source representative")?;
            let row = program
                .declarations
                .get(original)
                .ok_or("public contract lost its source declaration coordinate")?;
            let requirement = row.source;
            let signature = &row.signature;
            let reach = identities_of(&contract.published_service_ceiling)?;
            let entries = identities_of(&contract.published_synchronous_entries)?;
            let (_, declaration, _) = trait_requirement(
                typed,
                sources,
                requirement,
                signature,
                Published {
                    reach: &reach,
                    entries: &entries,
                    operational: signature.operational.published([false; 2]),
                },
                &mut identities,
            )?;
            contract.declaration = Some(declaration);
        }
        let links = selected::publish(
            typed,
            program,
            sources,
            &elaboration.undeclared,
            &mut elaboration.module,
            &mut identities,
        )?;
        for (required, application, mut dispatch, result_lifetimes) in links {
            let application = elaboration
                .module
                .proofs
                .closed_conformance_applications
                .get(application)
                .ok_or("selected public contract lost its emitted application")?;
            dispatch.conformance_application_report_fingerprint = application.report_fingerprint;
            dispatch.conformance_application_commitment = application.commitment;
            let contract = elaboration
                .module
                .execution
                .declaration_contracts
                .iter_mut()
                .find(|contract| contract.id == required)
                .ok_or("selected application lost its exact public contract")?;
            if contract
                .selected_application
                .as_ref()
                .is_some_and(|known| known != &dispatch)
            {
                return Err("one public contract is associated with different closed selections");
            }
            if contract.selected_application.is_some()
                && contract.result_lifetimes != result_lifetimes
            {
                return Err("one public contract is published with different lifetime accounts");
            }
            contract.selected_application = Some(dispatch);
            contract.result_lifetimes = result_lifetimes;
        }
        elaboration
            .module
            .proofs
            .closed_conformance_applications
            .sort_unstable_by(|left, right| {
                (
                    left.owner,
                    identities.text(left.declaration_identity),
                    left.report_fingerprint,
                )
                    .cmp(&(
                        right.owner,
                        identities.text(right.declaration_identity),
                        right.report_fingerprint,
                    ))
            });
        elaboration
            .module
            .proofs
            .closed_conformance_applications
            .dedup();
        Ok(())
    })();
    elaboration.module.identities = identities.build();
    result.map(|()| prepared).map_err(DeclarationError::from)
}
