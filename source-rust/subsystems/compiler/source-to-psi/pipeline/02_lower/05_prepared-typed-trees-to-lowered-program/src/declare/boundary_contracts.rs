use super::*;
use diagnostics::LoweringRefusalKind;

fn boundary_error(kind: LoweringRefusalKind, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message).with_refusal_kind(kind)
}

/// A bodyless trait method retains its actual nominal owner and signature.
/// There is no executable state to invent: the owning trait and requirement
/// occupy the existing owner/entry coordinates of the declaration record.
/// Provider checking and host installation still establish execution supply.
#[allow(clippy::too_many_arguments)]
pub(crate) fn boundary(
    typed: &TypedTrees,
    captures: &crate::SharedReading,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    use language_core::sealed_intrinsics::SealedIntrinsic;
    use terminal_psi::CheckedBoundaryExecution;

    let intrinsic = match execution {
        CheckedBoundaryExecution::EmptyRunRelease => Some(SealedIntrinsic::EmptyRunRelease),
        CheckedBoundaryExecution::RunPartition(operation) => {
            Some(SealedIntrinsic::CompilerPrimitive(
                language_core::sealed_intrinsics::CompilerPrimitive::RunPartition(operation),
            ))
        }
        CheckedBoundaryExecution::RunSlice(operation) => Some(SealedIntrinsic::CompilerPrimitive(
            language_core::sealed_intrinsics::CompilerPrimitive::RunSlice(operation),
        )),
        CheckedBoundaryExecution::ByteRun(operation) => Some(SealedIntrinsic::CompilerPrimitive(
            language_core::sealed_intrinsics::CompilerPrimitive::ByteRun(operation),
        )),
        CheckedBoundaryExecution::ZeroedRun { .. } => Some(SealedIntrinsic::CompilerPrimitive(
            language_core::sealed_intrinsics::CompilerPrimitive::ZeroedRun,
        )),
        CheckedBoundaryExecution::LayoutTargetFacts => Some(SealedIntrinsic::LayoutTargetFacts),
        CheckedBoundaryExecution::OwnedActivation(operation) => {
            Some(SealedIntrinsic::OwnedActivation(operation))
        }
        CheckedBoundaryExecution::StaticInterruptInstall => Some(SealedIntrinsic::StaticInterrupt(
            language_core::static_interrupts::StaticInterruptOperation::Install,
        )),
        CheckedBoundaryExecution::StaticInterruptContext => Some(SealedIntrinsic::StaticInterrupt(
            language_core::static_interrupts::StaticInterruptOperation::Context,
        )),
        CheckedBoundaryExecution::StaticInterruptBeginCompletion => {
            Some(SealedIntrinsic::StaticInterrupt(
                language_core::static_interrupts::StaticInterruptOperation::BeginCompletion,
            ))
        }
        CheckedBoundaryExecution::StaticInterruptFinishCompletion => {
            Some(SealedIntrinsic::StaticInterrupt(
                language_core::static_interrupts::StaticInterruptOperation::FinishCompletion,
            ))
        }
        CheckedBoundaryExecution::StaticInterruptArrivalFrame => {
            Some(SealedIntrinsic::StaticInterrupt(
                language_core::static_interrupts::StaticInterruptOperation::ArrivalFrame,
            ))
        }
        CheckedBoundaryExecution::NumericPrimitive => {
            Some(SealedIntrinsic::FloatOperationRequirement)
        }
        _ => None,
    };
    if let Some(intrinsic) = intrinsic {
        if typed.sealed_callable(symbol) != Some(intrinsic) {
            return Err(boundary_error(
                LoweringRefusalKind::BoundaryIntrinsicCatalogMismatch,
                "primitive publisher lost its exact catalog declaration",
            ));
        }
        return top_level_boundary(
            typed,
            symbol,
            header,
            execution,
            signature,
            published,
            None,
            structural_types,
            identities,
        );
    }
    if let Some(expected_operation) = match execution {
        CheckedBoundaryExecution::AccessInitialize => {
            Some(language_core::sealed_intrinsics::PlacementOperation::Initialize)
        }
        CheckedBoundaryExecution::AccessMoveOut => {
            Some(language_core::sealed_intrinsics::PlacementOperation::MoveOut)
        }
        CheckedBoundaryExecution::AccessRelocate => {
            Some(language_core::sealed_intrinsics::PlacementOperation::Relocate)
        }
        CheckedBoundaryExecution::AccessView => {
            Some(language_core::sealed_intrinsics::PlacementOperation::View)
        }
        _ => None,
    } {
        if !matches!(
            typed.sealed_callable(symbol),
            Some(SealedIntrinsic::PlacementLifecycle { operation, .. })
                if operation == expected_operation
        ) || typed.access_borrow_factory(symbol).is_some()
        {
            return Err(boundary_error(
                LoweringRefusalKind::BoundaryIntrinsicCatalogMismatch,
                "access lifecycle publisher lost its exact catalog declaration",
            ));
        }
        return top_level_boundary(
            typed,
            symbol,
            header,
            execution,
            signature,
            published,
            None,
            structural_types,
            identities,
        );
    }
    if matches!(
        execution,
        terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
    ) {
        return primitive_boundary(
            typed,
            captures,
            symbol,
            header,
            execution,
            signature,
            published,
            structural_types,
            identities,
        );
    }
    let (owner, requirement) = typed
        .trait_machine_signature(symbol)
        .filter(|(owner, requirement)| owner.is_boundary && requirement.symbol == symbol)
        .ok_or_else(|| {
            boundary_error(
                LoweringRefusalKind::InvalidBoundaryOwner,
                "boundary declaration has no exact owning trait and requirement",
            )
        })?;
    if !owner.type_parameters.is_empty()
        || !owner.lifetime_parameters.is_empty()
        || !requirement.type_parameters.is_empty()
    {
        return Err(boundary_error(
            LoweringRefusalKind::IncompleteBoundaryTelescope,
            "boundary declaration needs its complete applied telescope",
        ));
    }
    if signature.declared_crash_routes().is_none() {
        return Err(boundary_error(
            LoweringRefusalKind::MissingBoundaryCrashCeiling,
            "boundary declaration has no published crash ceiling",
        ));
    }
    let sources = typed.symbols.toolchain_source_identities().map_err(|_| {
        boundary_error(
            LoweringRefusalKind::MissingBoundarySourceIdentity,
            "a boundary toolchain source has no exact identity",
        )
    })?;
    let service_declaration = captures.service_declaration_commitment(typed, owner)?;
    let (owner, source, method_arguments) = trait_requirement(
        typed,
        sources,
        requirement,
        signature,
        published,
        structural_types,
        identities,
    )
    .map_err(|reason| {
        boundary_error(
            LoweringRefusalKind::BoundaryContractPublicationFailed,
            reason,
        )
    })?;
    Ok((
        owner,
        terminal_psi::CheckedBoundaryCallable {
            service_declaration,
            source,
            execution: terminal_psi::CheckedBoundaryExecution::Provider,
            method_arguments,
        },
    ))
}

// A primitive has a source declaration and a contract, but no source body.
// State its actual machine identities without constructing a fictitious machine.
#[allow(clippy::too_many_arguments)]
pub(super) fn primitive_boundary(
    typed: &TypedTrees,
    captures: &crate::SharedReading,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    let machine = typed.machine_by_symbol(symbol).ok_or_else(|| {
        boundary_error(
            LoweringRefusalKind::InvalidBoundaryOwner,
            "primitive has no machine declaration",
        )
    })?;
    let terminal_psi::CheckedBoundaryExecution::HostedPrimitive { operation, .. } = execution
    else {
        return Err(boundary_error(
            LoweringRefusalKind::BoundaryIntrinsicCatalogMismatch,
            "primitive publisher has no exact hosted operation",
        ));
    };
    if typed.symbols.sealed_intrinsic(symbol)
        != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedPrimitive(operation))
    {
        return Err(boundary_error(
            LoweringRefusalKind::BoundaryIntrinsicCatalogMismatch,
            "primitive publisher lost its exact catalog custody",
        ));
    }
    let mut requirements = typed
        .machine_trait_conformances(machine)
        .iter()
        .map(|edge| {
            crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        });
    let requirement = requirements.next().flatten().ok_or_else(|| {
        boundary_error(
            LoweringRefusalKind::InvalidPrimitiveServiceRequirement,
            "primitive has no exact satisfied requirement",
        )
    })?;
    if requirements.next().is_some() {
        return Err(boundary_error(
            LoweringRefusalKind::InvalidPrimitiveServiceRequirement,
            "primitive has multiple satisfied requirements",
        ));
    }
    let (service, declared) = typed
        .trait_machine_signature(requirement.symbol())
        .filter(|(owner, required)| owner.is_boundary && required.symbol == requirement.symbol())
        .ok_or_else(|| {
            boundary_error(
                LoweringRefusalKind::InvalidPrimitiveServiceRequirement,
                "primitive requirement has no exact declaring service",
            )
        })?;
    if typed
        .symbols
        .sealed_member_intrinsic(service.symbol, declared.name.as_str())
        != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedRequirement(operation))
    {
        return Err(boundary_error(
            LoweringRefusalKind::InvalidPrimitiveServiceRequirement,
            "primitive operation differs from its declared service requirement",
        ));
    }
    let service_declaration = captures.service_declaration_commitment(typed, service)?;
    top_level_boundary(
        typed,
        symbol,
        header,
        execution,
        signature,
        published,
        Some(service_declaration),
        structural_types,
        identities,
    )
}

/// Publish source callable metadata for hosted and numeric primitives here.
#[allow(clippy::too_many_arguments)]
pub(super) fn top_level_boundary(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    service_declaration: Option<[u8; 32]>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    // Named operators have their own declaration, not an executable entry.
    // Read that actual source form before sharing the metadata publication.
    let (entry, formals, return_type, callable, operational) = if let Some(machine) =
        typed.machine_by_symbol(symbol)
    {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err(boundary_error(
                LoweringRefusalKind::InvalidBoundaryOwner,
                "primitive has no exact entry state",
            ));
        };
        let callable = typed
            .machine_callable_identity_text(machine)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                boundary_error(
                    LoweringRefusalKind::InvalidBoundaryOwner,
                    "primitive has no callable identity",
                )
            })?;
        (
            state.symbol,
            typed.state_parameters(state),
            state.return_type,
            callable,
            [machine.suspends, machine.blocks],
        )
    } else {
        if execution != terminal_psi::CheckedBoundaryExecution::NumericPrimitive {
            return Err(boundary_error(
                LoweringRefusalKind::InvalidBoundaryOwner,
                "primitive has no machine declaration",
            ));
        }
        let requirement = crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(typed, symbol)
                .filter(|requirement| requirement.kind == crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirementKind::Operator)
                .ok_or_else(|| {
                    boundary_error(
                        LoweringRefusalKind::InvalidBoundaryOwner,
                        "primitive has no exact operator declaration",
                    )
                })?;
        (
            requirement.symbol,
            requirement.parameters,
            requirement.return_type,
            requirement.requirement_identity,
            [false; 2],
        )
    };
    let sources = typed.symbols.toolchain_source_identities().map_err(|_| {
        boundary_error(
            LoweringRefusalKind::MissingBoundarySourceIdentity,
            "primitive source has no exact identity",
        )
    })?;
    let owner =
        NominalDeclarationIdentity::new(nominal(typed, sources, symbol, identities).map_err(
            |reason| boundary_error(LoweringRefusalKind::MissingBoundarySourceIdentity, reason),
        )?);
    // An activation or interrupt context/arrival-frame view transports loans between its inputs
    // and result. Publish their region ordinals and the exact callable selected.
    let (parameter_types, result_type) = if matches!(
        execution,
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
    ) {
        (header.parameter_types.clone(), header.result_type.clone())
    } else {
        let type_text = |reference| {
            typed
                .type_identity_text(typed.package_qualified_type_identity(reference))
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    boundary_error(
                        LoweringRefusalKind::MissingBoundarySourceIdentity,
                        "primitive signature type has no identity",
                    )
                })
        };
        let parameters = formals
            .iter()
            .map(|formal| type_text(formal.type_reference))
            .collect::<Result<Vec<_>, _>>()?;
        (parameters, type_text(return_type)?)
    };
    let contract = declaration_contract_commitment(
        typed,
        sources,
        structural_types,
        None,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &signature.requires,
        signature.ensures.iter(),
        signature.declared_crash_routes().ok_or_else(|| {
            boundary_error(
                LoweringRefusalKind::MissingBoundaryCrashCeiling,
                "primitive has no crash ceiling",
            )
        })?,
        signature,
        published,
    )
    .map_err(|reason| {
        boundary_error(
            LoweringRefusalKind::BoundaryContractPublicationFailed,
            reason,
        )
    })?;
    let specialization = header
        .application
        .as_ref()
        .map(|source| source.specialization(identities));
    let method_arguments = header.method_arguments(identities);
    let source = CheckedMachineDeclaration {
        crypto_round: None,
        machine: owner.clone(),
        state: NominalDeclarationIdentity::new(
            nominal(typed, sources, entry, identities).map_err(|reason| {
                boundary_error(LoweringRefusalKind::MissingBoundarySourceIdentity, reason)
            })?,
        ),
        semantic_declaration: semantic_identity(typed, symbol, identities).map_err(|reason| {
            boundary_error(LoweringRefusalKind::MissingBoundarySourceIdentity, reason)
        })?,
        parameter_types: parameter_types
            .iter()
            .map(|text| identities.intern(text))
            .collect(),
        callable: identities.intern(&callable),
        result_type: identities.intern(&result_type),
        contract,
        published_may_suspend: operational[0],
        published_may_block: operational[1],
        specialization,
    };
    Ok((
        owner,
        terminal_psi::CheckedBoundaryCallable {
            service_declaration: service_declaration.unwrap_or(contract),
            source,
            execution,
            method_arguments,
        },
    ))
}

// A public requirement names its trait and declared member. Its source
// identity must not be borrowed from the body that happens to implement it.
pub(crate) fn trait_requirement(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    requirement: &crate::source_state::signature::StateSignature,
    signature: &Signature,
    published: Published<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        CheckedMachineDeclaration,
        Vec<terminal_psi::ClosedReachArgument>,
    ),
    &'static str,
> {
    let (owner, declared) = typed
        .trait_machine_signature(requirement.symbol)
        .filter(|(_, declared)| declared.symbol == requirement.symbol)
        .ok_or("requirement declaration has no exact owning trait and requirement")?;
    // Invocation lifetimes remain binders of this public callable, not
    // static arguments an application must close. Its callable and type
    // identities retain their relations; type/value arguments still need
    // the existing complete application before declaration publication.
    if !requirement.type_parameters.is_empty() {
        return Err("requirement declaration needs its complete applied arguments");
    }
    let owner_identity = nominal(typed, sources, owner.symbol, identities)?;
    let requirement_identity = nominal(typed, sources, declared.symbol, identities)?;
    let semantic = semantic_identity(typed, requirement.symbol, identities)?;
    let formals = typed
        .state_parameters
        .span(requirement.parameters)
        .ok_or("boundary requirement lost its complete parameter span")?;
    let scope = crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(owner);
    let (parameter_types, result_type, _) = typed
        .requirement_definition_types(&scope, requirement)
        .ok_or("boundary requirement has no complete declared signature identity")?;
    let callable = typed.trait_requirement_callable_identity_text(owner, requirement);
    if callable.is_empty() {
        return Err("boundary requirement has no canonical callable identity");
    }
    let contract = declaration_contract_commitment(
        typed,
        sources,
        structural_types,
        None,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &signature.requires,
        signature.ensures.iter(),
        signature.declared_crash_routes().unwrap_or_default(),
        signature,
        published,
    )?;
    let (specialization, method_arguments) =
        match typed.closed_requirement_application(requirement.symbol) {
            Some(closed) => {
                let (specialization, arguments) =
                    requirement_application(typed, sources, &closed, identities)?;
                (Some(specialization), arguments)
            }
            None => (None, Vec::new()),
        };
    let source = CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(owner_identity),
        state: NominalDeclarationIdentity::new(requirement_identity),
        semantic_declaration: semantic,
        parameter_types: parameter_types
            .iter()
            .map(|identity| identities.intern(identity))
            .collect(),
        callable: identities.intern(&callable),
        result_type: identities.intern(&result_type),
        contract,
        published_may_suspend: requirement.suspends,
        published_may_block: requirement.blocks,
        specialization,
    };
    Ok((
        NominalDeclarationIdentity::new(owner_identity),
        source,
        method_arguments,
    ))
}

/// What the declaration of a closed requirement states beside its own
/// identity: the requirement it was closed from, the arguments its
/// parameters were given, in parameter order, and a commitment to that
/// application. The commitment is formed as a generated machine's is
/// (`application`): the generic declaration's callable identity, then each
/// argument's kind and identity. A selected machine argument carries its
/// declaration identity and checked body contract once body headers are available.
pub(super) fn requirement_application(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    closed: &crate::source_state::ClosedRequirementApplication<'_>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        terminal_psi::CheckedMachineSpecialization,
        Vec<terminal_psi::ClosedReachArgument>,
    ),
    &'static str,
> {
    let application = RequirementApplicationSource::read(typed, sources, closed)?;
    // Keep the existing invocation-local owner when this is a private call.
    let semantic = match invocation_local(typed, closed.template, identities)? {
        Some(identity) => identity,
        None => identities.intern(
            &typed
                .normalized_hermetic_symbol_identity(closed.template)
                .map_err(|_| "a closed requirement's requirement has no hermetic identity")?,
        ),
    };
    let arguments = application.header_arguments(identities);
    let template = nominal(typed, sources, closed.template, identities)?;
    Ok((
        application.publish_specialization(template, semantic, identities),
        arguments,
    ))
}

pub(super) fn commit_structural_guarantees(
    typed: Option<&TypedTrees>,
    domain_sources: Option<
        &arena::IdTable<
            semantic_vocabulary::DomainSemanticId,
            terminal_check_tables::program::DomainSource,
        >,
    >,
    sources: &[(source_text::SourceId, [u8; 32])],
    signature: &Signature,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_identities: Option<&TerminalIdentityTableBuilder>,
    identities: &mut TerminalIdentityTableBuilder,
    commitment: &mut Commitment,
) -> Result<(), &'static str> {
    if !signature.content_ensures.is_empty() {
        content_contracts::commit(
            typed.ok_or("content guarantee lost its authored domain declarations")?,
            sources,
            signature,
            identities,
            commitment,
        )?;
    }
    for (tag, memberships) in [
        (&b"entry-memberships.v1"[..], &signature.membership_requires),
        (
            &b"normal-result-memberships.v1"[..],
            &signature.membership_ensures,
        ),
    ] {
        if memberships.is_empty() {
            continue;
        }
        tag.hash(commitment);
        memberships.len().hash(commitment);
        for membership in memberships {
            use crate::body::RuntimeMembershipSubject;
            let identity = if let Some(typed) = typed {
                crate::qualifications::domain_identity(
                    typed,
                    sources,
                    membership.domain,
                    identities,
                )?
            } else {
                let source = domain_sources
                    .and_then(|rows| {
                        rows.iter()
                            .find(|(_, row)| row.application == membership.domain)
                    })
                    .ok_or("membership contract lost its exact source declaration context")?;
                identities.intern(&source.1.label)
            };
            identities
                .text(identity)
                .ok_or("routed membership lost its canonical domain application")?
                .hash(commitment);
            match &membership.subject {
                RuntimeMembershipSubject::Scalar(subject) => {
                    0u8.hash(commitment);
                    subject.hash(commitment);
                }
                RuntimeMembershipSubject::Structural {
                    root,
                    path,
                    version,
                    ..
                } => {
                    1u8.hash(commitment);
                    root.hash(commitment);
                    let table = structural_identities.unwrap_or(identities);
                    let lookup = |index| table.text(index);
                    terminal_psi::types::hash_structural_path_for_commitment(
                        structural_types,
                        &lookup,
                        path,
                        commitment,
                    );
                    version.hash(commitment);
                }
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn declaration_contract_commitment<'a>(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_identities: Option<&TerminalIdentityTableBuilder>,
    identities: &mut TerminalIdentityTableBuilder,
    callable: &str,
    formals: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    parameter_types: &[String],
    result_type: &str,
    requires: &[semantic_vocabulary::Proposition],
    ensures: impl IntoIterator<Item = &'a semantic_vocabulary::Proposition>,
    crash_routes: &[terminal_psi::CrashRouteBucket],
    signature: &Signature,
    published: Published<'_>,
) -> Result<[u8; 32], &'static str> {
    let mut commitment = Commitment(DomainDigestEncoder::new(COMMITMENT_DOMAIN));
    callable.hash(&mut commitment);
    for (formal, type_text) in formals.iter().zip(parameter_types) {
        (
            formal.is_mutable,
            formal.is_const,
            formal.relevance,
            type_text,
        )
            .hash(&mut commitment);
    }
    result_type.hash(&mut commitment);
    requires.len().hash(&mut commitment);
    {
        let table = structural_identities.unwrap_or(identities);
        let lookup = |index| table.text(index);
        for proposition in requires {
            terminal_psi::types::hash_proposition_for_commitment(
                structural_types,
                &lookup,
                proposition,
                &mut commitment,
            );
        }
        for proposition in ensures {
            terminal_psi::types::hash_proposition_for_commitment(
                structural_types,
                &lookup,
                proposition,
                &mut commitment,
            );
        }
    }
    commit_structural_guarantees(
        Some(typed),
        None,
        sources,
        signature,
        structural_types,
        structural_identities,
        identities,
        &mut commitment,
    )?;
    crash_routes.hash(&mut commitment);
    // A caller relies on the promise, never on how it is discharged:
    // termination.md, "Ranking subjects, view, rank range, cyclic-component
    // mapping, and proof evidence remain private. Changing a valid
    // witness revalidates the provider and its proof state, not
    // caller/requirement identity". So a witness commits as its promise.
    signature.termination.hash(&mut commitment);
    // Open requirements and explicit empty promises must not share identity.
    (
        matches!(signature.reaches, crate::Ceiling::Authored(_)),
        matches!(signature.invokes, crate::Ceiling::Authored(_)),
        signature.declared_crash_routes().is_some(),
    )
        .hash(&mut commitment);
    // The published service reach is part of what a caller relies on. An
    // empty row adds nothing, so a contract with no reach commits as it
    // did before reach was read; a nonempty one is hashed with its length.
    if !published.reach.is_empty() {
        published.reach.hash(&mut commitment);
    }
    // So are the published synchronous entries. The axis is hashed before
    // the row, so `invokes A` never commits as `reaches A`.
    if !published.entries.is_empty() {
        ("synchronous entries", published.entries).hash(&mut commitment);
    }
    published.operational.hash(&mut commitment);
    Ok(commitment.0.finish())
}

/// Portable service identities on each of a declaration's two ceiling axes.
#[derive(Clone, Copy)]
pub(crate) struct Published<'a> {
    reach: &'a [&'a str],
    entries: &'a [&'a str],
    operational: [bool; 2],
}

impl<'a> Published<'a> {
    pub(super) fn new(
        reach: &'a mut [&'a str],
        entries: &'a mut [&'a str],
        operational: [bool; 2],
    ) -> Self {
        // A root and its witness can discover the same services in different
        // orders. Their local ServiceIds order the lowered sets, but only
        // portable identities can order a declaration's contract commitment.
        reach.sort_unstable();
        entries.sort_unstable();
        Self {
            reach,
            entries,
            operational,
        }
    }
}

/// Reuse the declaration owner's existing scoped identity for application
/// constituents too; portable publication still requires a hermetic owner.
pub(crate) fn semantic_identity(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    if let Some(identity) = invocation_local(typed, symbol, identities)? {
        return Ok(identity);
    }
    let identity = typed
        .normalized_hermetic_symbol_identity(symbol)
        .map_err(|_| "the declaration has no hermetic identity")?;
    Ok(identities.intern(&identity))
}

/// The exact-owner identity of `symbol`: its package's, or its toolchain
/// source's. A declaration neither owns has no portable identity.
pub(crate) fn nominal(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    if let Some(identity) = invocation_local(typed, symbol, identities)? {
        return Ok(identity);
    }
    let text = typed
        .exact_owner_nominal_identity(symbol, sources)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|text| !text.is_empty())
        .ok_or("the declaration has no exact package or toolchain owner")?;
    Ok(identities.intern(&text))
}

/// Anonymous source and generated invocation declarations belong to this one
/// activation. A generated call over concrete arguments must not acquire a
/// portable identity from its temporary name. Its exact retained derivation
/// must still end at a captured source token before local identity is minted.
pub(crate) fn invocation_local(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<Option<terminal_psi::TerminalIdentityIndex>, &'static str> {
    if !symbol.is_valid() || !identities.is_invocation_scoped() {
        return Ok(None);
    }
    if !typed.symbols.symbols().nodes().is_valid(symbol) {
        return Err("an invocation declaration is foreign to its retained symbols");
    }
    // An implicit source entry has no name token of its own. Its lexical
    // owner's retained source still gives it an ordinary nominal identity;
    // only an actual generated declaration requires a derivation chain.
    if typed.symbols.get(symbol).generated_from.is_valid() {
        let mut origin = symbol;
        loop {
            let declaration = typed.symbols.get(origin);
            // Generated initial states can derive from an authored implicit
            // state, whose retained token belongs to its lexical machine.
            // The first link remains the mandatory generated_from edge;
            // subsequent lexical ancestry uses the same provenance owner as
            // ordinary implicit source entries.
            let previous = if declaration.generated_from.is_valid() {
                declaration.generated_from
            } else {
                declaration.parent
            };
            if !previous.is_valid() {
                return Err("a generated invocation declaration has no derivation origin");
            }
            if !typed.symbols.symbols().nodes().is_valid(previous) {
                return Err("a generated invocation declaration has a foreign derivation origin");
            }
            if previous.arena_index() >= origin.arena_index() {
                return Err(
                    "a generated invocation declaration has a nonpreceding derivation origin",
                );
            }
            origin = previous;
            let Some(span) = typed.symbols.symbol_source_span(origin) else {
                continue;
            };
            let source = typed
                .symbols
                .source_file(span)
                .ok_or("a generated invocation declaration names a foreign source")?;
            if span.span.start >= span.span.end
                || source.source.get(span.span.start..span.span.end).is_none()
            {
                return Err("a generated invocation declaration has an invalid source token");
            }
            break;
        }
    } else {
        let span = typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .ok_or("an invocation declaration has no retained source provenance")?;
        let source = typed
            .symbols
            .source_file(span)
            .ok_or("an invocation declaration names a foreign source")?;
        if span.span.start >= span.span.end
            || source.source.get(span.span.start..span.span.end).is_none()
        {
            return Err("an invocation declaration has an invalid source token");
        }
        if typed.symbols.symbol_package_identity(symbol).is_some()
            || typed.symbols.symbol_source_origin(symbol)
                != Some(source_admission::SourceOrigin::User)
        {
            return Ok(None);
        }
    }
    identities
        .intern_invocation_local(&format!(
            "invocation-declaration({}:{})",
            symbol.arena_index(),
            symbol.generation()
        ))
        .map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use diagnostics::RefusalKind;

    fn empty_header() -> BoundaryDeclarationSource {
        BoundaryDeclarationSource {
            callable: String::new(),
            machine: String::new(),
            state: String::new(),
            semantic: String::new(),
            parameter_types: Vec::new(),
            parameter_modes: Vec::new(),
            result_type: String::new(),
            may_suspend: false,
            may_block: false,
            application: None,
        }
    }

    #[test]
    fn boundary_contract_refusals_attach_structured_lowering_kinds() {
        let typed = TypedTrees::default();
        let header = empty_header();
        let signature = Signature::unread();
        let published = Published {
            reach: &[],
            entries: &[],
            operational: [false, false],
        };
        let mut identities = TerminalIdentityTableBuilder::default();
        let shared = crate::shared_reading(&typed);

        let intrinsic_err = boundary(
            &typed,
            &shared,
            SymbolHandle::default(),
            &header,
            terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts,
            &signature,
            published,
            &[],
            &mut identities,
        )
        .unwrap_err();
        assert_eq!(
            intrinsic_err.refusal_kind,
            Some(RefusalKind::Lowering(
                LoweringRefusalKind::BoundaryIntrinsicCatalogMismatch
            ))
        );

        let owner_err = boundary(
            &typed,
            &shared,
            SymbolHandle::default(),
            &header,
            terminal_psi::CheckedBoundaryExecution::Provider,
            &signature,
            published,
            &[],
            &mut identities,
        )
        .unwrap_err();
        assert_eq!(
            owner_err.refusal_kind,
            Some(RefusalKind::Lowering(
                LoweringRefusalKind::InvalidBoundaryOwner
            ))
        );
    }
}
