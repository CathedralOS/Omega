//! Native provider intent becomes a checked conformance only after the same
//! signature, permission and kernel refinement judgments as ordinary code.

use semantic_vocabulary::ObligationId;
use terminal_check_tables::{Checked, Refusal, RefusalReason, RefusalSite};
use terminal_check_tables::{
    contracts::CallableHeader as ProviderContractHeader, program::Elaboration,
};
use terminal_semantics::calls::callable_refinement::{
    contract_refinement_context, contract_refinement_goals,
};

use crate::static_contracts::{declarations, view};

fn header_matches_boundary(
    header: &ProviderContractHeader,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    header.parameter_order == boundary.parameter_order
        && header
            .scalar_parameters
            .iter()
            .map(|formal| formal.scalar_type)
            .eq(boundary.scalar_parameters.iter().copied())
        && header.structural_parameters == boundary.structural_parameters
        && terminal_psi::StructuralDomainRequirement::declared_roots(&header.structural_parameters)
            .eq(boundary.requires.iter().cloned())
        && boundary.result.matches_machine_result(&header.result)
        && header.proof.requires == boundary.scalar_requires
        && header
            .proof
            .ensures
            .iter()
            .map(|clause| &clause.proposition)
            .eq(boundary.scalar_ensures.iter())
        && header.proof.crash_routes == boundary.crash_routes
        && header.proof.source_checked_requires.is_empty()
        && header.proof.erased_scalar_formals.is_empty()
        && header.proof.erased_proof_formals.is_empty()
        && header.proof.outcome_specific_ensures.is_empty()
}

pub(crate) fn publish(elaboration: &mut Elaboration) -> Checked<()> {
    if elaboration.external_provider_candidates.is_empty()
        && elaboration.module.interfaces.external_providers.is_empty()
    {
        return Ok(());
    }
    let refuse = |detail| Refusal::at(RefusalReason::ForeignIdentity, RefusalSite::Program, detail);
    if !elaboration.module.interfaces.external_providers.is_empty() {
        return Err(refuse("checked native conformances were already published"));
    }
    let mut checked = Vec::with_capacity(elaboration.external_provider_candidates.len());
    for candidate in &elaboration.external_provider_candidates {
        let module = &elaboration.module;
        if candidate.required.crash_policy
            != terminal_semantics::calls::callable_refinement::CallableCrashPolicy::Closed
            || candidate.supplied.crash_policy
                != terminal_semantics::calls::callable_refinement::CallableCrashPolicy::Closed
        {
            return Err(refuse(
                "native conformance cannot publish an open runtime crash contract",
            ));
        }
        let required = module
            .boundary_machine(candidate.requirement)
            .ok_or_else(|| refuse("native conformance has no exact required boundary header"))?;
        let declaration = required
            .declaration
            .as_ref()
            .ok_or_else(|| refuse("native requirement has no exact source declaration"))?;
        if required.role != terminal_psi::BoundaryDeclarationRole::Callable
            || declaration.source.machine != candidate.conformance.requirement
            || required.identity != candidate.conformance.requirement_identity
            || required.completion != candidate.completion
            || declaration.source.parameter_types
                != candidate.conformance.realization.parameter_types
            || declaration.source.result_type != candidate.conformance.realization.result_type
            || !header_matches_boundary(&candidate.required, required)
            || candidate.required_envelope.service_reach != required.published_service_ceiling
            || candidate.required_envelope.suspends != declaration.source.published_may_suspend
            || candidate.required_envelope.blocks != declaration.source.published_may_block
        {
            return Err(refuse(
                "native conformance changed its required public header",
            ));
        }
        if !required.normal_qualifications.is_empty()
            || !required.scalar_domain_requirements.is_empty()
            || !required.reference_outputs.is_empty()
            || !required.content_guarantees.is_empty()
            || !required.result_reference_regions.is_empty()
            || !required.program_local_root_introductions.is_empty()
        {
            return Err(Refusal::at(
                RefusalReason::Unsupported,
                RefusalSite::Program,
                "native conformance needs the complete retained structural boundary contract",
            ));
        }
        for (header, envelope) in [
            (&candidate.required, &candidate.required_envelope),
            (&candidate.supplied, &candidate.supplied_envelope),
        ] {
            terminal_semantics::callable_envelopes::validate_callable_envelope(
                module,
                envelope,
                &header.parameter_order,
                &header.scalar_parameters,
                &header.structural_parameters,
            )
            .map_err(refuse)?;
        }
        terminal_semantics::callable_envelopes::callable_envelope_refines(
            &candidate.required_envelope,
            &candidate.supplied_envelope,
        )
        .map_err(|detail| Refusal::at(RefusalReason::Conflict, RefusalSite::Program, detail))?;
        if candidate.conformance.realization.published_may_suspend
            != candidate.supplied_envelope.suspends
            || candidate.conformance.realization.published_may_block
                != candidate.supplied_envelope.blocks
        {
            return Err(refuse(
                "native conformance changed its supplied operational declaration",
            ));
        }
        // The header reader currently publishes these as exact source shapes.
        // Reference origins are part of that shape, never inferred from a body.
        for (required, supplied) in candidate
            .required
            .structural_parameters
            .iter()
            .zip(&candidate.supplied.structural_parameters)
        {
            if required.qualifications != supplied.qualifications
                || required.projected_qualifications != supplied.projected_qualifications
                || required.additional_input_qualifications
                    != supplied.additional_input_qualifications
            {
                return Err(refuse(
                    "native conformance changes a structural formal qualification",
                ));
            }
        }
        if let (
            terminal_psi::TerminalMachineResult::Structural(required),
            terminal_psi::TerminalMachineResult::Structural(supplied),
        ) = (&candidate.required.result, &candidate.supplied.result)
            && (required.qualifications != supplied.qualifications
                || required.projected_qualifications != supplied.projected_qualifications
                || required.reference_sources != supplied.reference_sources)
        {
            return Err(refuse(
                "native conformance changes its result qualification or reference origin",
            ));
        }
        let required_view = view(&candidate.required);
        let goals = contract_refinement_goals(module, required_view, view(&candidate.supplied))
            .map_err(refuse)?;
        let proof_context = contract_refinement_context(required_view).map_err(refuse)?;
        let declarations = declarations(&candidate.required);
        for (position, goal) in goals.iter().enumerate() {
            let obligation = u64::try_from(position)
                .ok()
                .and_then(|position| position.checked_add(1))
                .and_then(ObligationId::new)
                .ok_or_else(|| {
                    refuse("internal compiler error: native conformance goal namespace exceeds its ID limit")
                })?;
            crate::derive_contract_obligation(
                RefusalSite::Program,
                &proof_context,
                obligation,
                &goal.proposition,
                &declarations,
                &mut Default::default(),
            )?;
        }
        let mut matching_headers = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| {
                boundary.declaration.as_ref().is_some_and(|declaration| {
                    declaration.source.machine == candidate.conformance.realization.machine
                })
            });
        let first_header = matching_headers.next();
        let second_header = matching_headers.next();
        match (candidate.native_boundary, first_header, second_header) {
            (None, None, _) => {}
            (Some(id), Some(boundary), None) if id == boundary.id => {
                let actual = boundary
                    .declaration
                    .as_ref()
                    .ok_or_else(|| refuse("native call lost its exact source declaration"))?;
                if boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Machine
                    || actual.source != candidate.conformance.realization
                    || boundary.completion != candidate.completion
                    || !header_matches_boundary(&candidate.supplied, boundary)
                    || boundary.published_service_ceiling
                        != candidate.supplied_envelope.service_reach
                {
                    return Err(refuse(
                        "native invocation header differs from its proven conformance",
                    ));
                }
            }
            _ => {
                return Err(refuse(
                    "native conformance lost its exact boundary header association",
                ));
            }
        }
        candidate
            .conformance
            .validate(&module.identities)
            .map_err(refuse)?;
        checked.push(candidate.conformance.clone());
    }
    checked.sort();
    if checked.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(refuse(
            "native conformance has duplicate exact source candidates",
        ));
    }
    elaboration.module.interfaces.external_providers = checked;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ContractId, ExternalBindingIdentity, ScalarDomainId};
    use terminal_check_tables::contracts::ExternalProviderCandidate;
    use terminal_psi::{
        ExternalProviderConformance, MachineContract, ScalarDomainRequirement,
        TerminalCallableEnvelope, TerminalCallableTermination, TerminalMachineResult,
    };

    #[test]
    fn publish_retains_unsupported_for_unimplemented_structural_boundary_contract() {
        let source = r#"
boundary trait Svc {
    machine op() reaches none;
}
machine entry() reaches Svc {
    Svc::op();
}
"#;
        let typed = crate::tests::rankings::typed_with_ranking_catalog(source);
        let frozen = crate::prepare_fixture(typed);
        let root = frozen
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let prepared = crate::lowering::prepare_compilation(
            &frozen,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[root],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("lower boundary fixture")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("prepare boundary fixture");
        };
        let mut elaboration = prepared
            .closure
            .unwrap_or_else(|refusal| panic!("{}", refusal.detail));

        // Empty candidate set passes cleanly.
        publish(&mut elaboration).unwrap();

        let boundary = &mut elaboration.module.interfaces.boundary_machines[0];
        let boundary_id = boundary.id;
        let requirement_identity = boundary.identity;
        let completion = boundary.completion;
        let decl = boundary
            .declaration
            .as_ref()
            .expect("boundary declaration expected")
            .source
            .clone();
        boundary
            .scalar_domain_requirements
            .push(ScalarDomainRequirement {
                argument_index: 0,
                domain: ScalarDomainId::new(1).unwrap(),
            });

        let header = ProviderContractHeader {
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            crash_policy:
                terminal_semantics::calls::callable_refinement::CallableCrashPolicy::Closed,
        };
        let envelope = TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: decl.published_may_suspend,
            blocks: decl.published_may_block,
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        let conformance = ExternalProviderConformance {
            requirement: decl.machine.clone(),
            requirement_identity,
            requirement_package: None,
            numeric_intrinsic: None,
            sealed_intrinsic: None,
            requirement_schema: None,
            target: None,
            realization: decl,
            realization_package: None,
            provider: None,
            binding: ExternalBindingIdentity::CompilerIntrinsic,
        };
        elaboration
            .external_provider_candidates
            .push(ExternalProviderCandidate {
                source: root,
                state: root,
                requirement: boundary_id,
                required: header.clone(),
                supplied: header,
                required_envelope: envelope.clone(),
                supplied_envelope: envelope,
                conformance: conformance.clone(),
                completion,
                native_boundary: None,
            });

        // Retained Unsupported soundness boundary when the required boundary
        // carries structural contract fields not yet verified by `publish`.
        let refused = publish(&mut elaboration).unwrap_err();
        assert_eq!(refused.reason, RefusalReason::Unsupported);
        assert_eq!(
            refused.detail,
            "native conformance needs the complete retained structural boundary contract"
        );

        // Pre-populated `external_providers` reports ForeignIdentity.
        elaboration
            .module
            .interfaces
            .external_providers
            .push(conformance);
        let duplicate = publish(&mut elaboration).unwrap_err();
        assert_eq!(duplicate.reason, RefusalReason::ForeignIdentity);
    }
}
