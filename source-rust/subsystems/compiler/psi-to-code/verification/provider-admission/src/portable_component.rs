// Publishes a component's identity, retained provider receipts, outgoing authority inventory, and stack-demand obligations from a canonical Terminal artifact.
use component_description::encode_component_description_checked;
use component_description::inventory::{
    DerivedInventory, derive_component_inventory_for_artifact, port_mechanism_assumption,
    register_mechanism_assumption, requirement_contract_identity,
};
use component_description::records::*;
use terminal_psi::TerminalModule;
use wire::digest_encoder::hex;

/// A standalone package publishes its portable closure before an installation
/// selects native export locations and stack provisions.
pub fn describe_portable_component(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    plans: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<Vec<u8>, DescribeError> {
    let module = artifact.semantic_module();
    let description = describe_decoded_component_facts(artifact, plans, module)?;
    encode_component_description_checked(&description)
}

fn component_references_requirement(
    module: &TerminalModule,
    inventory: &DerivedInventory,
    plan: &build_providers::plans::ProviderPlan,
    requirement: &str,
) -> bool {
    inventory
        .called_requirement_identities
        .iter()
        .any(|called| called.as_ref() == requirement)
        || module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| {
                module
                    .identities
                    .text(candidate.source_requirement_identity)
                    == Some(requirement)
                    && module.identities.text(candidate.provider_identity)
                        == Some(plan.provider_type.as_ref())
            })
}

fn describe_decoded_component_facts(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    module: &TerminalModule,
) -> Result<ComponentDescription, DescribeError> {
    let artifact_bytes = artifact.to_bytes();
    let inventory = derive_component_inventory_for_artifact(artifact)?;

    let providers: Vec<RetainedProvider> = selected
        .plans()
        .iter()
        .filter_map(|plan| {
            let mut requirement_identities: Vec<std::sync::Arc<str>> = plan
                .rows
                .iter()
                .map(|row| plan.identities.text(row.requirement_identity))
                .filter(|requirement| {
                    component_references_requirement(module, &inventory, plan, requirement)
                })
                .map(std::sync::Arc::from)
                .collect();
            if requirement_identities.is_empty() {
                return None;
            }
            requirement_identities.sort_unstable();
            requirement_identities.dedup();
            Some(RetainedProvider {
                report_identity: plan.report_fingerprint(),
                plan_digest: *plan.identity_digest().as_bytes(),
                plan_input: plan.identity_preimage(),
                requirement_identities,
            })
        })
        .collect();

    let sealed_capacity: usize = providers
        .iter()
        .map(|provider| provider.requirement_identities.len())
        .sum();
    let mut sealed: Vec<(&str, [u8; 32])> = Vec::with_capacity(sealed_capacity);
    for provider in &providers {
        for requirement in &provider.requirement_identities {
            sealed.push((requirement.as_ref(), provider.plan_digest));
        }
    }
    sealed.sort_by_key(|(requirement, _)| *requirement);
    sealed.dedup_by_key(|(requirement, _)| *requirement);

    let mut imports = Vec::new();
    let mut outgoing = Vec::with_capacity(
        inventory.called_requirement_identities.len()
            + inventory.port_writes.len()
            + inventory.register_accesses.len()
            + inventory.concrete_service_reach.len(),
    );
    let mut assumptions =
        Vec::with_capacity(inventory.port_writes.len() + inventory.register_accesses.len());

    for requirement_identity in &inventory.called_requirement_identities {
        let sealed_digest = sealed
            .binary_search_by_key(&requirement_identity.as_ref(), |(requirement, _)| {
                *requirement
            })
            .ok()
            .map(|index| sealed[index].1);
        let evidence = match sealed_digest {
            Some(plan_digest) => OutgoingEvidence::ProviderSealed(plan_digest),
            None => OutgoingEvidence::ModuleDerived,
        };
        outgoing.push(OutgoingAuthority {
            class: OutgoingAuthorityClass::BoundaryRequirement,
            identity: requirement_identity.clone(),
            evidence,
        });
        // Requirements not sealed by a retained provider plan remain open import slots that installation must bind.
        if sealed_digest.is_none() {
            let slot = u32::try_from(imports.len())
                .map_err(|_| DescribeError::BoundExceeded("import slot count"))?;
            imports.push(ImportSlot {
                slot,
                requirement_identity: requirement_identity.clone(),
                contract_identity: requirement_contract_identity(requirement_identity),
            });
        }
    }

    for (service, port, value) in &inventory.port_writes {
        let assumption = port_mechanism_assumption(*service, *port, *value);
        assumptions.push(assumption);
        outgoing.push(OutgoingAuthority {
            class: OutgoingAuthorityClass::PortSpaceWrite,
            identity: format!("port-write:{}:{port}:{value}", service.get()).into(),
            evidence: OutgoingEvidence::PhysicalMechanism(assumption),
        });
    }

    for (service, operation) in &inventory.register_accesses {
        let assumption = register_mechanism_assumption(*service, *operation);
        assumptions.push(assumption);
        outgoing.push(OutgoingAuthority {
            class: OutgoingAuthorityClass::RegisterAccess,
            identity: format!(
                "register-access:{}:{}",
                service.get(),
                operation.catalog_tag()
            )
            .into(),
            evidence: OutgoingEvidence::PhysicalMechanism(assumption),
        });
    }

    for service in &inventory.concrete_service_reach {
        outgoing.push(OutgoingAuthority {
            class: OutgoingAuthorityClass::ServiceCeiling,
            identity: format!("service-ceiling:{}", service.get()).into(),
            evidence: OutgoingEvidence::ModuleDerived,
        });
    }

    let mut obligations =
        Vec::with_capacity(imports.len() + providers.len() + inventory.custody.len());
    for import in &imports {
        obligations.push(InstallationObligation {
            kind: ObligationKind::ImportBinding,
            identity: import.requirement_identity.clone(),
            detail: std::sync::Arc::from("bind one exact provider occurrence for this import"),
        });
    }
    for provider in &providers {
        obligations.push(InstallationObligation {
            kind: ObligationKind::ProviderOccurrence,
            identity: format!("provider-occurrence:{}", hex(&provider.plan_digest)).into(),
            detail: std::sync::Arc::from(
                "admit one retained provider occurrence under a fresh profile",
            ),
        });
    }
    for row in &inventory.custody {
        if row.kind == CustodyKind::ProgramLocalRootIntroduction {
            obligations.push(InstallationObligation {
                kind: ObligationKind::ResourceAdmission,
                identity: row.identity.clone(),
                detail: std::sync::Arc::from(
                    "admit the per-occurrence resource capacity of this schema",
                ),
            });
        }
    }

    assumptions.sort_unstable();
    assumptions.dedup();
    imports.sort_unstable();
    outgoing.sort_unstable();
    obligations.sort_unstable();
    obligations.dedup();

    Ok(ComponentDescription {
        schema: COMPONENT_DESCRIPTION_SCHEMA,
        frontier: DescriptionFrontier::TerminalArtifactClosure,
        artifact_bytes,
        imports,
        exports: inventory
            .export_contracts
            .iter()
            .map(|contract| ExportSurface {
                identity: contract.identity.clone(),
            })
            .collect(),
        entries: inventory.entries,
        outgoing,
        service_bounds: inventory.service_bounds,
        custody: inventory.custody,
        providers,
        provider_closure_digest: *selected.identity_digest().as_bytes(),
        obligations,
        assumptions,
        realization_identity: None,
    })
}
