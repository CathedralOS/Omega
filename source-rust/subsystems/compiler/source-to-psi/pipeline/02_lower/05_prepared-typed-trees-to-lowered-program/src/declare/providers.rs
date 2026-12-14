use super::*;

/// Prepares each exact supplied requirement's candidate intent. The complete
/// compilation still owes its body/refinement witnesses; receiving catalog
/// formation publishes these rows after those judgments. An identical retained
/// static-provider question owns its row and its independent proof instead.
///
/// A provider plan selects its checked adapters among these rows by the
/// provider's declaration identity and each requirement's identity
/// (`target_provider_admission::TerminalTargetProviderSelection::from_plans`), so a row
/// carries the identities this module already states: the boundary's
/// callable identity, the machine's callable identity and package, the
/// provider's exact-owner identity, and its path for reports. The machine is
/// the one `supplied_slots` reads as a root and retains a refinement witness
/// for. Final publication still requires that complete judgment. The rows state
/// no receiving application: the route declares only boundaries of traits
/// with no parameters (`read/calls.rs`, `boundary`).
pub(crate) fn provider_candidates(
    typed: &TypedTrees,
    machines: &IdTable<MachineId, SymbolHandle>,
    boundaries: &IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    supplied: &[crate::SuppliedRequirement],
    static_conformances: &[terminal_check_tables::contracts::StaticConformanceQuestion],
    module: &mut terminal_psi::TerminalModule,
) -> Result<Vec<terminal_psi::ProviderCandidateConformance>, &'static str> {
    if supplied.is_empty() {
        return Ok(Vec::new());
    }
    let sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|_| "a provider toolchain source has no exact identity")?;
    let source_key = |provider: SymbolHandle, requirement: SymbolHandle| {
        (
            provider.arena_index(),
            provider.generation(),
            requirement.arena_index(),
            requirement.generation(),
        )
    };
    let mut static_providers = Vec::new();
    for (position, question) in static_conformances.iter().enumerate() {
        if question.provider.is_none() {
            continue;
        }
        if !typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(question.declaration)
            || !typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(question.requirement)
        {
            return Err("a static provider question has a stale source declaration");
        }
        static_providers.push((
            source_key(
                typed.implementation_value_head(question.declaration),
                question.requirement,
            ),
            position,
        ));
    }
    if static_providers.len() > 1 && !static_providers.is_sorted_by_key(|(key, _)| *key) {
        static_providers.sort_unstable_by_key(|(key, _)| *key);
    }
    let boundary_symbol_key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
    let boundary_index: Option<Vec<((u32, u32), semantic_vocabulary::BoundaryMachineId)>> =
        (supplied.len() > 1 && boundaries.len() > 8).then(|| {
            let mut entries: Vec<_> = boundaries
                .iter()
                .map(|(boundary, &symbol)| (boundary_symbol_key(symbol), boundary))
                .collect();
            if entries.len() > 1 && !entries.is_sorted_by_key(|(key, _)| *key) {
                entries.sort_unstable_by_key(|(key, _)| *key);
            }
            entries
        });
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let rows = (|| {
        let mut rows = Vec::with_capacity(supplied.len());
        for row in supplied {
            let boundary = match &boundary_index {
                Some(entries) => {
                    let key = boundary_symbol_key(row.requirement);
                    let start = entries.partition_point(|(entry_key, _)| *entry_key < key);
                    entries
                        .get(start)
                        .and_then(|&(entry_key, id)| (entry_key == key).then_some(id))
                }
                None => boundaries.iter().find_map(|(boundary, symbol)| {
                    (*symbol == row.requirement).then_some(boundary)
                }),
            }
            .ok_or("a supplied requirement has no boundary declaration")?;
            let requirement = module
                .boundary_machine(boundary)
                .ok_or("a supplied requirement's boundary was not published")?
                .identity;
            let machine = module
                .machine(row.machine)
                .ok_or("a provider's machine is not in the module")?;
            let callable = machine
                .declaration
                .as_ref()
                .ok_or("a provider's machine has no declaration identity")?
                .callable;
            let symbol = *machines
                .get(row.machine)
                .ok_or("a provider's machine has no typed-tree declaration")?;
            let path = typed.symbols.display_path(row.provider, "::");
            if path.is_empty() {
                return Err("a provider has no declaration path");
            }
            let provider_declaration = NominalDeclarationIdentity::new(nominal(
                typed,
                sources,
                row.provider,
                &mut identities,
            )?);
            if !static_providers.is_empty() {
                let key = source_key(
                    typed.implementation_value_head(row.provider),
                    row.requirement,
                );
                let begin = static_providers.partition_point(|(candidate, _)| *candidate < key);
                let end = begin
                    + static_providers[begin..].partition_point(|(candidate, _)| *candidate == key);
                if begin != end {
                    let mut seen_boundaries = Vec::with_capacity(end - begin);
                    for &(_, position) in &static_providers[begin..end] {
                        let question = &static_conformances[position];
                        let stated = question
                            .provider
                            .as_ref()
                            .ok_or("a static provider question lost its prepared candidate")?;
                        if seen_boundaries.contains(&stated.boundary) {
                            return Err(
                                "a supplied candidate has competing static provider questions",
                            );
                        }
                        seen_boundaries.push(stated.boundary);
                        if boundaries.get(stated.boundary) != Some(&row.requirement)
                            || stated.declaration != provider_declaration
                            || !matches!(
                                question.implementation,
                                terminal_check_tables::contracts::StaticImplementation::Machine(id)
                                    if id == row.machine
                            )
                        {
                            return Err(
                                "a static provider question changes its supplied candidate",
                            );
                        }
                    }
                    // The complete question retains this exact row and proves its
                    // required header before the one final catalog publication.
                    continue;
                }
            }
            rows.push(terminal_psi::ProviderCandidateConformance {
                boundary,
                requirement_identity: requirement,
                source_requirement_identity: requirement,
                declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: identities.intern(&path),
                provider_declaration,
                candidate_identity: callable,
                source_candidate_identity: callable,
                source_candidate_package_identity: typed.symbols.symbol_package_identity(symbol),
                candidate: row.machine,
                signature: terminal_psi::ProviderSignature {
                    parameters: machine
                        .structural_parameters
                        .iter()
                        .map(|parameter| terminal_psi::ProviderSignatureParameter {
                            position: parameter.position,
                            structural_type: parameter.structural_type,
                            multiplicity: parameter.multiplicity,
                            access: parameter.access,
                            qualifications: parameter.qualifications.clone(),
                            projected_qualifications: parameter.projected_qualifications.clone(),
                        })
                        .collect(),
                },
                refinement: terminal_psi::ProviderRefinement {
                    realized_service_ceiling: machine.published_service_ceiling.clone(),
                    ..terminal_psi::ProviderRefinement::empty()
                },
            });
        }
        Ok(rows)
    })();
    module.identities = identities.build();
    let mut rows = rows?;
    if rows.len() > 1 {
        let text = |identity: terminal_psi::TerminalIdentityIndex| {
            module.identities.text(identity).unwrap_or_default()
        };
        rows.sort_by(|left, right| {
            (
                left.boundary,
                text(left.provider_identity),
                text(left.provider_declaration.identity()),
                text(left.candidate_identity),
                left.candidate,
            )
                .cmp(&(
                    right.boundary,
                    text(right.provider_identity),
                    text(right.provider_declaration.identity()),
                    text(right.candidate_identity),
                    right.candidate,
                ))
        });
    }
    Ok(rows)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn declaration(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    symbol: SymbolHandle,
    signature: &Signature,
    machine: &TerminalMachine,
    published: Published<'_>,
    binder_reach: &BinderReach,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_identities: Option<&TerminalIdentityTableBuilder>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<(CheckedMachineDeclaration, Option<PreparedApplication>), &'static str> {
    let declared = typed
        .machine_by_symbol(symbol)
        .ok_or("the machine has no typed-tree declaration")?;
    let Some([state]) = typed
        .machine_states
        .span(declared.states)
        .ok_or("the machine's state span does not resolve")?
        .as_array()
    else {
        return Err("the machine does not have exactly one state");
    };
    let formals = typed
        .state_parameters
        .span(state.parameters)
        .ok_or("the machine's parameter span does not resolve")?;
    let callable = typed
        .machine_callable_identity_text(declared)
        .filter(|callable| !callable.is_empty())
        .ok_or("the machine has no callable identity")?;
    let semantic = semantic_identity(typed, symbol, identities)?;
    // A descriptive type identity erases reference lifetimes. Reuse the
    // complete signature normalization used by public requirement schemas so
    // these existing declaration fields retain the authored promise as well.
    let (parameter_types, result_type) = typed
        .machine_definition_types(declared)
        .ok_or("the machine has no complete declared signature identity")?;
    // A machine stage 04 generated for a static application also names the
    // generic machine it was generated from and commits to the application.
    let (specialization, prepared) = match typed.executable_application_template(symbol)? {
        Some(template) => {
            let (specialization, prepared) =
                application(typed, sources, symbol, template, binder_reach, identities)?;
            (Some(specialization), prepared)
        }
        None => (None, None),
    };
    let machine_identity = nominal(typed, sources, symbol, identities)?;
    let state_identity = nominal(typed, sources, state.symbol, identities)?;

    let contract = declaration_contract_commitment(
        typed,
        sources,
        structural_types,
        structural_identities,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &machine.contract.requires,
        machine
            .contract
            .ensures
            .iter()
            .map(|clause| &clause.proposition),
        &machine.contract.crash_routes,
        signature,
        published,
    )?;
    Ok((
        CheckedMachineDeclaration {
            crypto_round: checked_crypto_round(typed, symbol),
            machine: NominalDeclarationIdentity::new(machine_identity),
            state: NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic,
            parameter_types: parameter_types
                .iter()
                .map(|text| identities.intern(text))
                .collect(),
            callable: identities.intern(&callable),
            result_type: identities.intern(&result_type),
            contract,
            published_may_suspend: machine.published_may_suspend,
            published_may_block: machine.published_may_block,
            specialization,
        },
        prepared,
    ))
}

fn checked_crypto_round(
    typed: &TypedTrees,
    symbol: SymbolHandle,
) -> Option<terminal_psi::CheckedCryptoRound> {
    use terminal_psi::CheckedCryptoRound as Round;

    // These commits authenticate the complete portable implementations,
    // including the private helper bodies in each source file.
    const AES_IMPLEMENTATION: [u8; 32] = [
        0xac, 0xf2, 0x03, 0x52, 0x83, 0x29, 0xb4, 0x2c, 0x05, 0x7d, 0x8d, 0xa6, 0xa5, 0x1e, 0xb8,
        0x3e, 0xc0, 0x14, 0xb4, 0xe0, 0x15, 0x31, 0x0f, 0xc0, 0x05, 0xa9, 0xe3, 0xa4, 0x96, 0xe0,
        0xd6, 0x78,
    ];
    const SHA256_IMPLEMENTATION: [u8; 32] = [
        0x7b, 0x32, 0x28, 0x93, 0x6e, 0x3e, 0x13, 0x45, 0xf8, 0x2a, 0xca, 0x79, 0x90, 0xe4, 0x0d,
        0xeb, 0xb3, 0x04, 0x77, 0xf9, 0xf9, 0xf1, 0x7c, 0x0a, 0x5e, 0x27, 0x96, 0x4b, 0xa8, 0xd1,
        0xe7, 0x25,
    ];
    let span = typed.symbols.symbol_source_span(symbol)?;
    let file = typed.symbols.source_file(span)?;
    let path = file.logical_filename().ok()?;
    let name = typed.symbols.display_path(symbol, "::");
    let (round, implementation) = match (path.as_str(), name.rsplit("::").next()?) {
        ("simd/aes.omg", "aes_encrypt_round") => (Round::AesEncrypt, AES_IMPLEMENTATION),
        ("simd/aes.omg", "aes_encrypt_last_round") => (Round::AesEncryptLast, AES_IMPLEMENTATION),
        ("simd/aes.omg", "aes_decrypt_round") => (Round::AesDecrypt, AES_IMPLEMENTATION),
        ("simd/aes.omg", "aes_decrypt_last_round") => (Round::AesDecryptLast, AES_IMPLEMENTATION),
        ("simd/sha256.omg", "sha256_rounds2") => (Round::Sha256Rounds2, SHA256_IMPLEMENTATION),
        ("simd/sha256.omg", "sha256_msg1") => (Round::Sha256Message1, SHA256_IMPLEMENTATION),
        ("simd/sha256.omg", "sha256_msg2") => (Round::Sha256Message2, SHA256_IMPLEMENTATION),
        _ => return None,
    };
    (wire::crypto::sha256::Sha256::digest(file.source.as_bytes()) == implementation)
        .then_some(round)
}

/// What the declaration of `instance`, a machine stage 04 generated from the
/// generic machine `template`, states beside its own identity: the generic
/// machine's identities and a commitment to the application.
///
/// The commitment is this route's own, like the contract commitment: a
/// digest of the generic machine's callable identity and the identity of
/// each type and implementation the application binds, in parameter order.
/// Two machines generated from one generic machine at the same arguments
/// commit alike, and no other pair does. Type, implementation, callable
/// and scalar value arguments each retain their own identity.
pub(super) fn application(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    instance: SymbolHandle,
    template: SymbolHandle,
    binder_reach: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        terminal_psi::CheckedMachineSpecialization,
        Option<PreparedApplication>,
    ),
    &'static str,
> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let declared = typed
        .machine_by_symbol(template)
        .ok_or("a generated machine's generic machine has no typed-tree declaration")?;
    let callable = typed
        .machine_callable_identity_text(declared)
        .filter(|callable| !callable.is_empty())
        .ok_or("a generated machine's generic machine has no callable identity")?;
    // A closed application retains the same identity scope as its actual
    // template and arguments. Anonymous invocation source does not acquire
    // a package owner merely because stage 04 generated a specialization.
    let semantic = semantic_identity(typed, template, identities)?;
    let row = typed
        .machine_instantiation(instance)?
        .filter(|row| row.template() == template)
        .ok_or("a generated machine does not have exactly one application")?;
    let binding_application = row.binding_application();
    if !typed
        .expression_table
        .static_machine_application_is_valid(binding_application)
    {
        return Err("a generated machine has a foreign binding application");
    }
    let bindings = typed
        .expression_table
        .static_machine_application_bindings(binding_application);
    if bindings.is_empty() {
        return Err("a generated machine's application binds nothing");
    }
    let arguments = typed
        .expression_table
        .static_machine_application_arguments(binding_application);
    if arguments.len() != bindings.len() {
        return Err(
            "a generated machine's application binds other than one argument per parameter",
        );
    }
    let (parameters, enclosing_capture) =
        match row {
            MachineInstantiation::Specialization(specialization) => {
                // An enclosing application binds the inherited prefix of a nested
                // helper. The helper's own binders survive under fresh symbols;
                // authenticate both parts rather than inventing bindings for them.
                let parameters = typed
                    .data_type_parameters
                    .span(specialization.template_parameters)
                    .ok_or("a specialization lost its retained binder roster")?;
                let source = typed.machine_type_parameters(declared);
                let remaining = typed
                    .machine_by_symbol(instance)
                    .map(|machine| typed.machine_type_parameters(machine))
                    .ok_or("a specialization lost its instance declaration")?;
                if source.len() != parameters.len() + remaining.len()
                    || !source.iter().take(parameters.len()).eq(parameters.iter())
                    || !source.iter().skip(parameters.len()).zip(remaining).all(
                        |(original, copied)| {
                            typed.symbols.get(copied.symbol).generated_from == original.symbol
                                && original.kind == copied.kind
                                && original.bounds == copied.bounds
                        },
                    )
                {
                    return Err("a specialization changed its bound or remaining binder roster");
                }
                let mut bound = parameters.to_vec();
                bound.extend(
                    typed
                        .machine_callable_parameters(declared)
                        .into_iter()
                        .skip(source.len()),
                );
                (bound, false)
            }
            MachineInstantiation::Capture(selection, capture) => {
                let owner = typed
                    .captured_conformance_owner(selection, capture)
                    .ok_or("a captured application lost its exact enclosing map")?;
                if capture.normalized_template_identity != callable {
                    return Err("a captured application lost its exact source template");
                }
                (typed.conformance_type_parameters(owner).to_vec(), true)
            }
        };
    let has_runtime_value = bindings.iter().any(|binding| {
        matches!(
            binding.value,
            StaticMachineBindingValue::RuntimeValue { .. }
        )
    });
    let mut prepared = (parameters.iter().all(|parameter| {
        matches!(
            parameter.kind,
            TypeParameterKind::Type
                | TypeParameterKind::Implementation
                | TypeParameterKind::Machine { .. }
        ) || parameter.kind.is_const_or_value()
    }))
    .then(|| PreparedApplication {
        template,
        enclosing_capture,
        authored_terminates: false,
        forwarded_calls: Vec::new(),
        parameter_kinds: Vec::with_capacity(bindings.len()),
        telescope: Vec::with_capacity(bindings.len()),
    });
    if (prepared.is_some() || has_runtime_value)
        && (parameters.len() != bindings.len()
            || !parameters.iter().zip(bindings).all(|(parameter, binding)| {
                parameter.symbol == binding.parameter
                    && match binding.value {
                        StaticMachineBindingValue::Type(_) => {
                            matches!(parameter.kind, TypeParameterKind::Type)
                        }
                        StaticMachineBindingValue::Const(_) => parameter.kind.is_const_or_value(),
                        StaticMachineBindingValue::RuntimeValue { .. } => {
                            matches!(parameter.kind, TypeParameterKind::Value { .. })
                        }
                        StaticMachineBindingValue::Conformance(_) => {
                            parameter.kind == TypeParameterKind::Implementation
                        }
                        StaticMachineBindingValue::Machine(_) => {
                            matches!(parameter.kind, TypeParameterKind::Machine { .. })
                        }
                        _ => false,
                    }
            }))
    {
        return Err("a checked specialization lost its complete template binder roster");
    }
    let supplying_owner = typed
        .expression_table
        .static_machine_application(binding_application)
        .lexical_owner;
    let explicit_lifetimes = typed
        .static_application_lifetimes_for_declaration(binding_application, template)
        .ok()
        .map(std::borrow::Cow::into_owned)
        .unwrap_or_default();
    let commitment = application_bindings_commitment(
        typed,
        sources,
        &callable,
        bindings,
        supplying_owner,
        &explicit_lifetimes,
        binder_reach,
        identities,
        &mut prepared,
    )?;
    Ok((
        terminal_psi::CheckedMachineSpecialization {
            capture: None,
            template_entry: NominalDeclarationIdentity::new(nominal(
                typed,
                sources,
                typed
                    .machine_states(declared)
                    .first()
                    .ok_or("a generated machine's template has no exact entry")?
                    .symbol,
                identities,
            )?),
            template: NominalDeclarationIdentity::new(nominal(
                typed, sources, template, identities,
            )?),
            template_callable: identities.intern(&callable),
            template_semantic_declaration: semantic,
            commitment,
        },
        prepared,
    ))
}

// Checked bodies and descriptions use the same complete argument calculation.
#[allow(clippy::too_many_arguments)]
pub(super) fn application_bindings_commitment(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    callable: &str,
    bindings: &[crate::source_state::static_applications::StaticMachineBinding],
    supplying_owner: SymbolHandle,
    explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
    binder_reach: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
    identities: &mut TerminalIdentityTableBuilder,
    prepared: &mut Option<PreparedApplication>,
) -> Result<[u8; 32], &'static str> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let mut commitment =
        application_identity::conformance_identity::MachineApplicationCommitment::new(callable)?;
    let mut binder_reach = binder_reach.iter();
    for binding in bindings {
        match &binding.value {
            StaticMachineBindingValue::Type(type_reference) => {
                let argument = type_argument(typed, *type_reference)?;
                commitment.type_argument(&argument)?;
                if let Some(prepared) = prepared.as_mut() {
                    prepared.parameter_kinds.push(0);
                    prepared
                        .telescope
                        .push(PreparedParameter::Ready(ClosedReachParameter::Type {
                            argument,
                        }));
                }
            }
            // The record supplied to an implementation binder is an ordinary
            // static value. Both spellings publish its complete canonical value.
            StaticMachineBindingValue::Conformance(_) | StaticMachineBindingValue::Const(_) => {
                let argument = const_argument(
                    typed,
                    sources,
                    identities.is_invocation_scoped(),
                    binding,
                    bindings,
                    supplying_owner,
                    explicit_lifetimes,
                )?;
                commitment.const_argument(&argument)?;
                if let Some(prepared) = prepared.as_mut() {
                    prepared.parameter_kinds.push(1);
                    prepared.telescope.push(PreparedParameter::Ready(
                        ClosedReachParameter::Const { argument },
                    ));
                }
            }
            StaticMachineBindingValue::Machine(argument) => {
                if argument.application.is_some() && !argument.is_lifetime_only_application() {
                    return Err(
                        "an application's callable argument must select its declared machine",
                    );
                }
                let machine = typed
                    .machine_by_symbol(argument.symbol)
                    .or_else(|| {
                        typed
                            .unique_machine_by_entry_state_symbol(argument.symbol)
                            .map(|(machine, _)| machine)
                    })
                    .ok_or("an application's callable argument has no exact named machine")?;
                let identity = semantic_identity(typed, machine.symbol, identities)?;
                commitment.machine_argument(
                    identities
                        .text(identity)
                        .ok_or("an application's callable identity is absent from its table")?,
                )?;
                if let Some(prepared) = prepared.as_mut() {
                    let contract = typed
                        .retained_static_machine_contract(binding.parameter)
                        .ok_or("an application's callable binder lost its requirement")?;
                    let (_, upper_bound) = binder_reach
                        .next()
                        .filter(|(parameter, _)| *parameter == binding.parameter)
                        .ok_or("an application's callable binder lost its reach ceiling")?;
                    let (crashes, terminates) =
                        crate::read::services::static_callback_boolean_bounds(
                            typed,
                            contract.signature(),
                        );
                    let is_specialized_template = machine.has_specialization_parameters()
                        || typed
                            .enclosing_source_conformance(machine.symbol)
                            .is_some_and(|owner| !owner.type_parameters.is_empty());
                    prepared.parameter_kinds.push(3);
                    prepared.telescope.push(PreparedParameter::Machine {
                        selected: identity,
                        template: is_specialized_template.then_some(machine.symbol),
                        bounds: CallbackBounds {
                            reach: upper_bound.clone(),
                            may_suspend: contract.signature().suspends,
                            may_block: contract.signature().blocks,
                            crashes,
                            terminates,
                        },
                    });
                }
            }
            StaticMachineBindingValue::RuntimeValue { type_reference, .. } => {
                let carrier = crate::source_state::type_identity::portable_applied_type_identity(
                    typed,
                    *type_reference,
                    supplying_owner,
                    &[],
                )
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|text| !text.is_empty())
                .ok_or("a runtime value argument has no portable carrier identity")?;
                let argument = application_identity::type_identity::encoding::atom(
                    application_identity::type_identity::encoding::CoordinateTag::RuntimeValueCarrier,
                    &carrier,
                );
                commitment.type_argument(&argument)?;
                if let Some(prepared) = prepared.as_mut() {
                    prepared.parameter_kinds.push(0);
                    prepared
                        .telescope
                        .push(PreparedParameter::Ready(ClosedReachParameter::Type {
                            argument,
                        }));
                }
            }
            StaticMachineBindingValue::Proof(_) => {
                return Err("logical evidence is not an executable application commitment");
            }
        }
    }
    Ok(commitment.finish())
}

pub(crate) fn access_caller_route(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    selected: &crate::source_state::expression::StaticMachineArgument,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::StructuralEstablishmentRoute, &'static str> {
    use terminal_psi::{CheckedMachineDeclaration, StructuralEstablishmentRoute};
    if let Some((owner, requirement)) = typed.trait_machine_signature(selected.symbol) {
        let callable = typed.trait_requirement_callable_identity_text(owner, requirement);
        if callable.is_empty() {
            return Err("access caller requirement lost its callable identity");
        }
        let specialization = typed
            .closed_requirement_application(requirement.symbol)
            .map(|closed| requirement_application(typed, sources, &closed, identities))
            .transpose()?
            .map(|(application, _)| application);
        let identity = CheckedMachineDeclaration::callable_evidence_identity(
            &callable,
            specialization
                .as_ref()
                .map(|application| &application.commitment),
        );
        let declaration = NominalDeclarationIdentity::new(nominal(
            typed,
            sources,
            requirement.symbol,
            identities,
        )?);
        let requirement_identity = identities.intern(&identity);
        return Ok(if owner.is_boundary {
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            }
        } else {
            StructuralEstablishmentRoute::CheckedRequirement {
                declaration,
                requirement_identity,
            }
        });
    }
    let machine = typed
        .machine_by_symbol(selected.symbol)
        .or_else(|| typed.machine_holding_state(selected.symbol))
        .ok_or("access caller has no retained machine declaration")?;
    let callable = typed
        .machine_callable_identity_text(machine)
        .filter(|value| !value.is_empty())
        .ok_or("access caller has no callable identity")?;
    let (declaration, callable) = if let Some(template) =
        typed.executable_application_template(machine.symbol)?
    {
        let (application, _) =
            application(typed, sources, machine.symbol, template, &[], identities)?;
        let template_callable = identities
            .text(application.template_callable)
            .ok_or("access caller lost its template callable identity")?;
        let identity = CheckedMachineDeclaration::callable_evidence_identity(
            template_callable,
            Some(&application.commitment),
        );
        (application.template, identity)
    } else if selected.is_bare_declaration()
        && (!typed.machine_type_parameters(machine).is_empty()
            || !machine.lifetime_parameters.is_empty())
    {
        // The exact template's issuer is already checked against each
        // specialization. This is not a closed callable commitment.
        (
            NominalDeclarationIdentity::new(nominal(typed, sources, machine.symbol, identities)?),
            callable,
        )
    } else {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::{
            StaticMachineBinding, StaticMachineBindingValue,
        };
        use crate::source_state::types::TypeReferenceNode;
        let parameters = typed.machine_type_parameters(machine);
        if !typed
            .type_reference_table
            .contains_type_reference(selected.type_reference)
        {
            return Err("access caller lost its prepared declaration application");
        }
        let arguments = match typed
            .type_reference_table
            .type_reference(selected.type_reference)
        {
            TypeReferenceNode::Named { symbol, .. } if *symbol == machine.symbol => &[][..],
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } if *base_symbol == machine.symbol => typed
                .type_reference_table
                .type_reference_handles(*arguments),
            _ => return Err("access caller lost its prepared declaration application"),
        };
        if arguments.len() != parameters.len() + machine.conformance_bounds.len() {
            return Err(
                "access caller needs its complete type, value and implementation arguments",
            );
        }
        let mut bindings = Vec::with_capacity(arguments.len());
        for (parameter, reference) in parameters.iter().zip(arguments) {
            let value = match parameter.kind {
                TypeParameterKind::Type => StaticMachineBindingValue::Type(*reference),
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                    StaticMachineBindingValue::Const(*reference)
                }
                _ => return Err("access caller has an unsupported static binder"),
            };
            bindings.push(StaticMachineBinding {
                parameter: parameter.symbol,
                value,
            });
        }
        for (bound, reference) in machine
            .conformance_bounds
            .iter()
            .zip(&arguments[parameters.len()..])
        {
            let argument = typed.static_operand_from_type_reference(*reference)?;
            bindings.push(StaticMachineBinding {
                parameter: bound.binder,
                value: StaticMachineBindingValue::Conformance(argument),
            });
        }
        let identity = if bindings.is_empty() {
            callable
        } else {
            let supplying_owner = typed
                .type_reference_table
                .operand_lifetime_owner(selected.type_reference);
            let commitment = application_bindings_commitment(
                typed,
                sources,
                &callable,
                &bindings,
                supplying_owner,
                &[],
                &[],
                identities,
                &mut None,
            )?;
            CheckedMachineDeclaration::callable_evidence_identity(&callable, Some(&commitment))
        };
        (
            NominalDeclarationIdentity::new(nominal(typed, sources, machine.symbol, identities)?),
            identity,
        )
    };
    Ok(StructuralEstablishmentRoute::ExactMachine {
        declaration,
        machine_identity: identities.intern(&callable),
    })
}

pub(super) fn type_argument(
    typed: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> Result<String, &'static str> {
    typed
        .type_identity_text(typed.package_qualified_type_identity(reference))
        .filter(|text| !text.is_empty())
        .ok_or("an application's type argument has no identity")
}

#[allow(clippy::too_many_arguments)]
pub(super) fn const_argument(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    invocation_scoped: bool,
    binding: &crate::source_state::static_applications::StaticMachineBinding,
    bindings: &[crate::source_state::static_applications::StaticMachineBinding],
    supplying_owner: SymbolHandle,
    explicit_lifetimes: &[crate::source_state::static_applications::StaticMachineLifetimeBinding],
) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use application_identity::const_value::CanonicalConstValue;

    let reference = match &binding.value {
        StaticMachineBindingValue::Conformance(argument) => {
            let selected = typed
                .conformance_by_symbol(argument.symbol)
                .ok_or("an application's implementation argument names no implementation")?;
            return if invocation_scoped {
                typed.invocation_operation_record_value(selected.symbol, sources)
            } else {
                typed.canonical_operation_record_value(selected.symbol, sources)
            };
        }
        StaticMachineBindingValue::Const(reference) => *reference,
        _ => return Err("an application's value belongs to another binding kind"),
    };
    let binder = binding.parameter;
    let parameter = typed
        .data_type_parameter_by_symbol(binder)
        .ok_or("an application's value binder has no declaration")?;
    let (TypeParameterKind::Const { type_reference } | TypeParameterKind::Value { type_reference }) =
        parameter.kind
    else {
        return Err("an application's value binding belongs to another binder kind");
    };
    let owner = typed.symbols.get(binder).parent;
    let operand_owner = typed.type_reference_table.operand_lifetime_owner(reference);
    let supplying_owner = if operand_owner.is_valid() {
        operand_owner
    } else if supplying_owner.is_valid() {
        supplying_owner
    } else {
        owner
    };
    let type_bindings = || {
        bindings.iter().filter_map(|binding| match binding.value {
            StaticMachineBindingValue::Type(reference)
            | StaticMachineBindingValue::Const(reference) => reference
                .is_valid()
                .then_some((binding.parameter, reference)),
            _ => None,
        })
    };
    if let Some(raw_required) = typed.static_record_schema(type_reference, owner) {
        let type_bindings = type_bindings().collect::<Vec<_>>();
        let operand = typed.static_operand_from_type_reference(reference)?;
        let applied_conformance = operand.application.as_ref().is_some_and(|application| {
            !application.member.is_valid()
                && typed
                    .conformance_by_symbol(operand.symbol)
                    .is_some_and(|selected| {
                        application.lifetime_arguments.len() == selected.lifetime_parameters.len()
                            && application.arguments.len()
                                == typed.conformance_type_parameters(selected).len()
                    })
        });
        if (operand.application.is_some() && !applied_conformance)
            || operand.evidence_projection.is_some()
            || operand.const_literal.is_some()
        {
            return Err("an application's record argument changed its exact named operand");
        }
        if applied_conformance && !typed.implementation_is_closed_value(operand.symbol) {
            let actual = crate::source_state::trait_definition::AppliedTraitScope::from_conformance_type_reference(
                typed, reference, supplying_owner,
            )
            .ok_or("an application's record argument has no exact named value")?;
            let lifetime_bindings = if explicit_lifetimes.is_empty() {
                typed_trees::static_operand_binding::infer_owner_lifetime_bindings(
                    typed,
                    owner,
                    supplying_owner,
                    &raw_required,
                    &actual,
                )
                .ok_or("an application's record argument has another declared schema")?
            } else {
                explicit_lifetimes.to_vec()
            };
            let required = raw_required
                .under_invocation(
                    typed,
                    owner,
                    supplying_owner,
                    &type_bindings,
                    &lifetime_bindings,
                )
                .ok_or("an application's record argument lost its instantiated schema")?;
            let Some(matched) = actual.matched_schema_scope(typed, &required, true) else {
                return Err("an application's record argument has another declared schema");
            };
            let schema = matched
                .portable_application_identity(typed)
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|text| !text.is_empty())
                .ok_or("an application's record argument lost its schema identity")?;
            let applied_id = type_argument(typed, reference)?;
            return CanonicalConstValue::from_decoded(
                &application_identity::const_value::DecodedCanonicalConstValue::Record {
                    type_name: schema,
                    fields: vec![(
                        "applied".to_owned(),
                        application_identity::const_value::DecodedCanonicalConstValue::StaticCallable {
                            declaration: applied_id,
                            application: None,
                            requirement: None,
                        },
                    )],
                },
                "",
            )
            .ok_or("an application's record argument exceeds the admitted static value profile");
        }
        let required = raw_required
            .under_invocation(
                typed,
                owner,
                supplying_owner,
                &type_bindings,
                explicit_lifetimes,
            )
            .ok_or("an application's record argument lost its instantiated schema")?;
        let (target, actual, _) = typed
            .resolve_static_record_target(operand.symbol, &required, true)
            .map_err(|_| "an application's record argument has no exact named value")?;
        if actual
            .matched_schema_scope(typed, &required, true)
            .is_none()
        {
            return Err("an application's record argument has another declared schema");
        }
        return match target {
            crate::source_state::trait_definition::StaticRecordTarget::Implementation(symbol)
                if invocation_scoped =>
            {
                typed.invocation_operation_record_value(symbol, sources)
            }
            other => typed.canonical_static_record_target_value(other, sources),
        };
    }
    let resolved_type = {
        let base = typed
            .type_reference_table
            .unconstrained_type_reference(type_reference);
        match typed.type_reference_table.type_reference(base) {
            crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => bindings
                .iter()
                .find_map(|binding| match binding.value {
                    StaticMachineBindingValue::Type(actual) if binding.parameter == *symbol => {
                        Some(actual)
                    }
                    _ => None,
                })
                .unwrap_or(type_reference),
            _ => type_reference,
        }
    };
    if typed.primitive_type_reference(resolved_type).is_none() {
        if let Some(value) = callable_info_const_argument(typed, resolved_type, reference)? {
            return Ok(value);
        }
        let operand = typed.static_operand_from_type_reference(reference)?;
        let carrier = typed_trees::static_operand_binding::applied_array_carrier(
            typed,
            resolved_type,
            reference,
            type_bindings().take_while(|(symbol, _)| *symbol != binder),
        )?;
        return typed.canonical_aggregate_argument(carrier, &operand);
    }
    let carrier = typed
        .type_identity_text(typed.package_qualified_type_identity(resolved_type))
        .filter(|text| !text.is_empty())
        .ok_or("an application's value parameter type has no identity")?;
    let primitive = typed
        .primitive_type_reference(resolved_type)
        .ok_or("an application's value binder needs its admitted scalar carrier")?;
    let value = typed.static_operand_from_type_reference(reference)?;
    let decoded = typed.callable_scalar_value(primitive, &value)?;
    let mut value = CanonicalConstValue::from_decoded(&decoded, "")
        .ok_or("an application's value binding has no canonical encoding")?;
    // The outer type names the exact source binder. The encoding retains the
    // landed scalar type and value checked against that binder above.
    value.type_name = carrier;
    Ok(value)
}

fn is_callable_info_carrier(
    typed: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> Option<SymbolHandle> {
    use crate::source_state::types::TypeReferenceNode;
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return None;
    }
    let symbol = match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, .. }
        | TypeReferenceNode::Generic {
            base_symbol: symbol,
            ..
        } => *symbol,
        _ => return None,
    };
    (typed.core_vocabulary(symbol)
        == Some(CoreVocabulary::Reflection(
            ReflectionDeclaration::CallableInfo,
        )))
    .then_some(symbol)
}

fn decode_callable_info_expr(
    typed: &TypedTrees,
    expression: crate::source_state::expression::ExpressionHandle,
) -> Result<application_identity::const_value::DecodedCanonicalConstValue, &'static str> {
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::references::StaticArgumentCall;
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};

    let ExpressionNode::Call(call) = typed.expression_table.expression(expression) else {
        return Err("a callable description argument lost its reflection query");
    };
    let query = typed
        .machine_by_symbol(call.target_symbol)
        .or_else(|| typed.machine_holding_state(call.target_symbol));
    if !query.is_some_and(|query| {
        typed.core_vocabulary(query.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
    }) {
        return Err("a callable description argument lost its reflection query");
    }
    let [operand] = typed.expression_table.expression_handles(call.arguments) else {
        return Err("a callable description argument lost its declaration operand");
    };
    let selected = typed.declaration_operand_from_expression(*operand)?;
    let owner = StaticArgumentCall::Expression(expression, call).lexical_owner(typed);
    let (requirement, identities) =
        crate::source_state::reflection::construction::callable_description_identity(
            typed, &selected, owner,
        )
        .map_err(|_| "callable description lost its declaration identity")?;
    let declaration = String::from_utf8(identities[0].clone())
        .map_err(|_| "callable description declaration identity is not UTF-8")?;
    let callable = String::from_utf8(identities[1].clone())
        .map_err(|_| "callable description callable identity is not UTF-8")?;
    let mut revision = String::with_capacity(identities[2].len() * 2);
    for &byte in &identities[2] {
        use std::fmt::Write as _;
        let _ = write!(&mut revision, "{byte:02x}");
    }
    Ok(
        application_identity::const_value::DecodedCanonicalConstValue::StaticCallable {
            declaration,
            application: Some(format!("{callable}@{revision}")),
            requirement: requirement.then_some(callable),
        },
    )
}

fn callable_info_const_argument(
    typed: &TypedTrees,
    parameter_carrier: crate::source_state::types::TypeReferenceHandle,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> Result<Option<application_identity::const_value::CanonicalConstValue>, &'static str> {
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::TypeReferenceNode;
    use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};

    let TypeReferenceNode::ConstExpression(expression) =
        *typed.type_reference_table.type_reference(reference)
    else {
        return Ok(None);
    };
    if let Some(symbol) = is_callable_info_carrier(typed, parameter_carrier) {
        let carrier = typed
            .normalized_nominal_type_identity(symbol)
            .and_then(|id| typed.type_identity_text(id))
            .filter(|text| !text.is_empty())
            .ok_or("callable info carrier has no canonical identity")?;
        let decoded = decode_callable_info_expr(typed, expression)?;
        let value = CanonicalConstValue::from_decoded_in_type(carrier, &decoded, "")
            .ok_or("callable description has no canonical encoding")?;
        return Ok(Some(value));
    }
    if let TypeReferenceNode::FixedArray { element_type, .. } =
        typed.type_reference_table.type_reference(parameter_carrier)
        && let Some(symbol) = is_callable_info_carrier(typed, *element_type)
    {
        let element_carrier = typed
            .normalized_nominal_type_identity(symbol)
            .and_then(|id| typed.type_identity_text(id))
            .filter(|text| !text.is_empty())
            .ok_or("callable info carrier has no canonical identity")?;
        let ExpressionNode::ArrayLiteral(elements) = typed.expression_table.expression(expression)
        else {
            return Err("callable description array argument lost its array literal");
        };
        let handles = typed.expression_table.expression_handles(*elements);
        let mut values = Vec::with_capacity(handles.len());
        for &element in handles {
            values.push(decode_callable_info_expr(typed, element)?);
        }
        let array_type = format!("[{element_carrier}; {}]", values.len());
        let decoded = DecodedCanonicalConstValue::Array {
            type_name: array_type.clone(),
            values,
        };
        let value = CanonicalConstValue::from_decoded_in_type(array_type, &decoded, "")
            .ok_or("callable description array has no canonical encoding")?;
        return Ok(Some(value));
    }
    Ok(None)
}
