use super::*;

/// A bodyless requirement keeps the declaration identities and formal types the
/// reader resolved. Publication only adds the lowered public contract digest.
#[derive(Debug, Clone, Default)]
pub(crate) struct BoundaryDeclarationSource {
    pub callable: String,
    pub(super) machine: String,
    pub(super) state: String,
    pub(super) semantic: String,
    pub(super) parameter_types: Vec<String>,
    pub(super) parameter_modes: Vec<(bool, bool, language_core::BindingRelevance)>,
    pub(super) result_type: String,
    pub(super) may_suspend: bool,
    pub(super) may_block: bool,
    pub(super) application: Option<BoundaryApplicationSource>,
}

impl BoundaryDeclarationSource {
    pub(crate) fn empty() -> Self {
        Self::default()
    }

    /// Builds a valid, non-empty declaration identity record for a side-table-lowered
    /// boundary machine so canonical Psi roundtrip admission validates every coordinate.
    pub(crate) fn for_side_table_boundary(name: &str, signature: &Signature) -> Self {
        let machine = name.to_owned();
        let state = format!("{name}::entry");
        let semantic = format!("side_table::boundary::{name}");
        let parameter_types = signature
            .parameters
            .iter()
            .enumerate()
            .filter(|(position, _)| !signature.is_erased(*position))
            .enumerate()
            .map(|(index, (position, &ty))| {
                if signature.borrowed(position).is_none()
                    && let crate::body::ValueType::Scalar(scalar, _) = ty
                    && let Some(identity) =
                        terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                {
                    return identity;
                }
                format!("param_{index}")
            })
            .collect();
        let result_type = match signature.result {
            None => String::from("unit"),
            Some(crate::body::ValueType::Scalar(scalar, _)) => {
                terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                    .unwrap_or_else(|| String::from("result"))
            }
            Some(_) => String::from("result"),
        };
        Self {
            callable: name.to_owned(),
            machine,
            state,
            semantic,
            parameter_types,
            parameter_modes: Vec::new(),
            result_type,
            may_suspend: signature.operational.suspension.unwrap_or(false),
            may_block: signature.operational.blocking.unwrap_or(false),
            application: None,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct BoundaryApplicationSource {
    pub(super) template: String,
    pub(super) entry: String,
    pub(super) semantic: String,
    pub(super) application: RequirementApplicationSource,
}

impl BoundaryApplicationSource {
    pub(super) fn specialization(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> terminal_psi::CheckedMachineSpecialization {
        let template = identities.intern(&self.template);
        let semantic = identities.intern(&self.semantic);
        let mut closed = self
            .application
            .publish_specialization(template, semantic, identities);
        closed.template_entry = NominalDeclarationIdentity::new(identities.intern(&self.entry));
        closed
    }
}

impl BoundaryDeclarationSource {
    pub(crate) fn method_arguments(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> Vec<terminal_psi::ClosedReachArgument> {
        self.application.as_ref().map_or_else(Vec::new, |source| {
            source.application.header_arguments(identities)
        })
    }
}

pub(crate) fn boundary_source(
    typed: &TypedTrees,
    source: SymbolHandle,
    owner: SymbolHandle,
    entry: SymbolHandle,
    signature: &crate::source_state::signature::StateSignature,
    callable: String,
) -> Result<BoundaryDeclarationSource, &'static str> {
    let sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|_| "a boundary toolchain source has no exact identity")?;
    if callable.is_empty() {
        return Err("the boundary has no callable identity");
    }
    // Normalize the whole declaration in the same scope as the service schema.
    // Computing each type alone loses the relation between borrowed inputs and results.
    let (machine, parameter_types, result_type) = if let Some(machine) =
        typed.machine_by_symbol(source)
    {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err("the machine boundary has no exact entry declaration");
        };
        if entry != state.symbol
            || signature.parameters != state.parameters
            || signature.return_type != state.return_type
        {
            return Err("the machine boundary names another entry declaration");
        }
        let (parameters, result) = typed
            .machine_definition_types(machine)
            .ok_or("the machine boundary has no complete declared signature identity")?;
        (machine.symbol, parameters, result)
    } else {
        let (declaring, requirement) = typed
            .trait_machine_signature(source)
            .ok_or("the boundary requirement has no declaring trait")?;
        if requirement.symbol != source
            || entry != requirement.symbol
            || signature.symbol != requirement.symbol
        {
            return Err("the boundary requirement has another declaring trait or member");
        }
        let scope = if declaring.symbol == owner {
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(declaring)
        } else {
            let slot = typed
                .trait_definition_by_symbol(owner)
                .filter(|trait_| trait_.is_boundary)
                .ok_or("the boundary requirement has another declaring trait or member")?;
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot)
                .declaring_scope(typed, declaring.symbol)
                .ok_or("the boundary slot does not inherit the requirement's declaring trait")?
        };
        let (parameters, result, _) = typed
            .requirement_definition_types(&scope, requirement)
            .ok_or("the boundary requirement has no complete declared signature identity")?;
        (owner, parameters, result)
    };
    let formals = typed
        .state_parameters
        .span(signature.parameters)
        .ok_or("the boundary parameter span does not resolve")?;
    let nominal_text = |symbol| {
        typed
            .exact_owner_nominal_identity(symbol, sources)
            .and_then(|identity| typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("the boundary declaration has no exact package or toolchain authority")
    };
    Ok(BoundaryDeclarationSource {
        callable,
        machine: nominal_text(machine)?,
        state: nominal_text(entry)?,
        semantic: {
            let base = typed
                .normalized_hermetic_symbol_identity(source)
                .map_err(|_| "the boundary has no hermetic declaration identity")?;
            if typed
                .trait_machine_signature(source)
                .is_some_and(|(declaring, _)| declaring.symbol != owner)
            {
                let slot_id = typed
                    .normalized_hermetic_symbol_identity(owner)
                    .map_err(|_| "the boundary slot has no hermetic declaration identity")?;
                format!("{slot_id}::{base}")
            } else {
                base
            }
        },
        parameter_types,
        parameter_modes: formals
            .iter()
            .map(|formal| (formal.is_mutable, formal.is_const, formal.relevance))
            .collect(),
        result_type,
        may_suspend: signature.suspends,
        may_block: signature.blocks,
        application: typed
            .closed_requirement_application(signature.symbol)
            .map(|closed| -> Result<_, &'static str> {
                Ok(BoundaryApplicationSource {
                    template: nominal_text(closed.template)?,
                    entry: nominal_text(closed.template)?,
                    semantic: typed
                        .normalized_hermetic_symbol_identity(closed.template)
                        .map_err(
                            |_| "a closed requirement's requirement has no hermetic identity",
                        )?,
                    application: RequirementApplicationSource::read(typed, sources, &closed)?,
                })
            })
            .transpose()?,
    })
}

pub(crate) fn boundary_declaration(
    typed: Option<&TypedTrees>,
    domain_sources: &arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut commitment = Commitment(DomainDigestEncoder::new(COMMITMENT_DOMAIN));
    source.callable.hash(&mut commitment);
    for (mode, type_text) in source.parameter_modes.iter().zip(&source.parameter_types) {
        (mode.0, mode.1, mode.2, type_text).hash(&mut commitment);
    }
    source.result_type.hash(&mut commitment);
    proof.requires.len().hash(&mut commitment);
    for proposition in &proof.requires {
        let lookup = |index| identities.text(index);
        terminal_psi::types::hash_proposition_for_commitment(
            structural_types,
            &lookup,
            proposition,
            &mut commitment,
        );
    }
    let mut content_rows = 0;
    for clause in &proof.ensures {
        // The portable source commitment below resolves each domain and path by
        // identity; module-local projection ordinals may change on publication.
        if !signature.content_ensures.is_empty()
            && matches!(
                clause.proposition,
                semantic_vocabulary::Proposition::ContentConservation(_)
            )
        {
            content_rows += 1;
        } else {
            let lookup = |index| identities.text(index);
            terminal_psi::types::hash_proposition_for_commitment(
                structural_types,
                &lookup,
                &clause.proposition,
                &mut commitment,
            );
        }
    }
    if content_rows != signature.content_ensures.len() {
        return Err("boundary declaration lost an authored content guarantee");
    }
    let sources = if typed.is_none()
        || (!signature.has_structural_guarantees() && signature.membership_requires.is_empty())
    {
        &[][..]
    } else {
        typed
            .ok_or("routed membership lost its source context")?
            .symbols
            .toolchain_source_identities()
            .map_err(|_| "routed membership lost its toolchain source identity")?
    };
    commit_structural_guarantees(
        typed,
        Some(domain_sources),
        sources,
        signature,
        structural_types,
        None,
        identities,
        &mut commitment,
    )?;
    proof.crash_routes.hash(&mut commitment);
    signature.termination.hash(&mut commitment);
    let specialization = source
        .application
        .as_ref()
        .map(|source| source.specialization(identities));
    Ok(CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(identities.intern(&source.machine)),
        state: NominalDeclarationIdentity::new(identities.intern(&source.state)),
        semantic_declaration: identities.intern(&source.semantic),
        parameter_types: source
            .parameter_types
            .iter()
            .map(|identity| identities.intern(identity))
            .collect(),
        callable: identities.intern(&source.callable),
        result_type: identities.intern(&source.result_type),
        contract: commitment.0.finish(),
        published_may_suspend: source.may_suspend,
        published_may_block: source.may_block,
        specialization,
    })
}

/// A bodyless callable commits to its complete retained operational ceiling.
/// Service identities are portable declaration identities, never module slots.
#[allow(clippy::too_many_arguments)]
pub(crate) fn provider_declaration(
    typed: Option<&TypedTrees>,
    domain_sources: &arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    envelope: &terminal_psi::TerminalCallableEnvelope,
    services: &crate::publication::reach::ServiceMap,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut declaration = boundary_declaration(
        typed,
        domain_sources,
        source,
        signature,
        proof,
        structural_types,
        identities,
    )?;
    declaration.published_may_suspend = envelope.suspends;
    declaration.published_may_block = envelope.blocks;
    let mut commitment = Commitment(DomainDigestEncoder::new(
        b"omega.lowered-boundary-contract.v1\0",
    ));
    declaration.contract.hash(&mut commitment);
    for service in &envelope.service_reach {
        services
            .identity(*service)
            .ok_or("native contract service is outside its canonical map")?
            .hash(&mut commitment);
    }
    0xffu8.hash(&mut commitment);
    for invocation in &envelope.invocations {
        match invocation {
            terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path } => {
                2u8.hash(&mut commitment);
                parameter.hash(&mut commitment);
                path.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Parameter(position) => {
                0u8.hash(&mut commitment);
                position.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Service(service) => {
                1u8.hash(&mut commitment);
                services
                    .identity(*service)
                    .ok_or("native invocation is outside its canonical service map")?
                    .hash(&mut commitment);
            }
        }
    }
    envelope.suspends.hash(&mut commitment);
    envelope.blocks.hash(&mut commitment);
    match &envelope.termination {
        terminal_psi::TerminalCallableTermination::NotGuaranteed => 0u8.hash(&mut commitment),
        terminal_psi::TerminalCallableTermination::Terminates { premises } => {
            1u8.hash(&mut commitment);
            premises.len().hash(&mut commitment);
            for premise in premises {
                premise.parameter.hash(&mut commitment);
                premise.path.hash(&mut commitment);
                premise.domain.hash(&mut commitment);
            }
        }
    }
    declaration.contract = commitment.0.finish();
    Ok(declaration)
}

/// Retain the exact source header for a standalone `boundary operator` requirement.
pub(crate) fn boundary_operator_source(
    typed: &TypedTrees,
    operator: &crate::source_state::operator::OperatorDefinition,
) -> Result<BoundaryDeclarationSource, &'static str> {
    let sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|_| "a boundary toolchain source has no exact identity")?;
    let formals = typed
        .state_parameters
        .span(operator.parameters)
        .ok_or("the boundary operator parameter span does not resolve")?;
    let nominal = typed
        .exact_owner_nominal_identity(operator.symbol, sources)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or("the boundary operator declaration has no exact owner")?;
    let type_text = |reference| {
        typed
            .type_identity_text(typed.package_qualified_type_identity(reference))
            .filter(|text| !text.is_empty())
            .ok_or("the boundary operator type has no exact identity")
    };
    let result_type = if operator.return_type.is_valid() {
        type_text(operator.return_type)?
    } else {
        "unit".to_owned()
    };
    Ok(BoundaryDeclarationSource {
        callable: crate::source_state::operator::boundary_operator_requirement_identity(
            typed, operator,
        ),
        machine: nominal.clone(),
        state: nominal,
        semantic: typed
            .normalized_hermetic_symbol_identity(operator.symbol)
            .map_err(|_| "the boundary operator has no hermetic identity")?,
        parameter_types: formals
            .iter()
            .map(|formal| type_text(formal.type_reference))
            .collect::<Result<Vec<_>, _>>()?,
        parameter_modes: formals
            .iter()
            .map(|formal| (formal.is_mutable, formal.is_const, formal.relevance))
            .collect(),
        result_type,
        may_suspend: false,
        may_block: false,
        application: None,
    })
}

/// Retain the exact intrinsic source header before the publication phase.
pub(crate) fn intrinsic_boundary_source(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    binders: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
) -> Result<BoundaryDeclarationSource, &'static str> {
    if let Some(machine) = typed.machine_by_symbol(symbol) {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err("intrinsic has no exact entry");
        };
        let (declaration, signature) = typed
            .bodyless_machine_signature(symbol)?
            .ok_or("intrinsic has no exact bodyless machine header")?;
        // The authored machine owns the contracts; its sole generated state
        // supplies the entry identity and runtime telescope independently.
        if declaration != machine.symbol || signature.symbol != declaration {
            return Err("intrinsic bodyless signature has another contract declaration");
        }
        let mut header = boundary_source(
            typed,
            symbol,
            symbol,
            state.symbol,
            &signature,
            typed
                .machine_callable_identity_text(machine)
                .ok_or("intrinsic has no callable identity")?,
        )?;
        if let Some(row) = typed.machine_specialization(symbol) {
            let sources = typed
                .symbols
                .toolchain_source_identities()
                .map_err(|_| "a specialized primitive lost its source revision")?;
            let mut ids = TerminalIdentityTableBuilder::default();
            let (closed, arguments) =
                application(typed, sources, symbol, row.template, binders, &mut ids)?;
            let text = |id| {
                ids.text(id)
                    .map(str::to_owned)
                    .ok_or("a specialized primitive lost its template identity")
            };
            header.application = Some(BoundaryApplicationSource {
                template: text(closed.template.identity())?,
                entry: text(closed.template_entry.identity())?,
                semantic: text(closed.template_semantic_declaration)?,
                application: RequirementApplicationSource::primitive(
                    typed,
                    sources,
                    symbol,
                    arguments.ok_or("a specialized primitive has no closed argument record")?,
                    text(closed.template_callable)?,
                    closed.commitment,
                )?,
            });
        }
        return Ok(header);
    }
    let intrinsic =
        crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
            typed, symbol,
        )
        .ok_or("intrinsic has no exact source declaration")?;
    let sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|_| "intrinsic source has no exact identity")?;
    let nominal = typed
        .exact_owner_nominal_identity(symbol, sources)
        .and_then(|id| typed.type_identity_text(id))
        .ok_or("intrinsic declaration has no exact owner")?;
    let type_text = |reference| {
        typed
            .type_identity_text(typed.package_qualified_type_identity(reference))
            .filter(|text| !text.is_empty())
            .ok_or("intrinsic type has no exact identity")
    };
    Ok(BoundaryDeclarationSource {
        callable: intrinsic.requirement_identity,
        machine: nominal.clone(),
        state: nominal,
        semantic: typed
            .normalized_hermetic_symbol_identity(symbol)
            .map_err(|_| "intrinsic has no hermetic identity")?,
        parameter_types: intrinsic
            .parameters
            .iter()
            .map(|formal| type_text(formal.type_reference))
            .collect::<Result<Vec<_>, _>>()?,
        parameter_modes: intrinsic
            .parameters
            .iter()
            .map(|formal| (formal.is_mutable, formal.is_const, formal.relevance))
            .collect(),
        result_type: type_text(intrinsic.return_type)?,
        may_suspend: false,
        may_block: false,
        application: None,
    })
}
