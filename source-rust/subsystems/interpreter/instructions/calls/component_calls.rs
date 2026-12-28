// We invoke an admitted component provider binding, propagate yields/waits,
// and validate and commit the component's returned value and claims.

use semantic_vocabulary::StructuralDomainId;
use terminal_psi::{BoundaryMachineResult, OperationKind, OperationResult};
use terminal_work::ExecutionMeter;

use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{AdmittedBoundarySupply, TerminalEffect, TerminalEffectRejection};
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
use crate::boundary::values::TerminalScalarValue;
use crate::embedding::instance::ComponentBindings;
use crate::engine::execution::{OperationFlow, TerminalExecution};

impl<'artifact> TerminalExecution<'artifact> {
    pub(crate) fn execute_component_call(
        &mut self,
        operation: &terminal_psi::Operation,
        arguments: &[TerminalScalarValue],
        meter: &mut (impl ExecutionMeter + ?Sized),
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let reject = |reason| TerminalInterpretError::EffectRejected {
            operation: operation.id,
            rejection: TerminalEffectRejection::new(reason),
        };
        let OperationKind::BoundaryCall {
            boundary,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(reject(
                "component dispatch reached another operation".to_owned(),
            ));
        };
        let binding = components.get_mut(boundary).ok_or_else(|| {
            reject("component invocation has no established producing instance binding".to_owned())
        })?;
        let caller = self.component_call_scope();
        let selected = binding.selected();
        let expected_supply = AdmittedBoundarySupply::ComponentProvider {
            provider: selected.provider(),
            provider_boundary: selected.provider_boundary(),
            candidate: selected.candidate(),
        };
        if selected.receiver() != &self.program.identity
            || selected.receiving_boundary() != *boundary
            || self.boundary_supplies.get(boundary) != Some(&expected_supply)
        {
            return Err(reject(
                "component invocation differs from the exact receiving installation".to_owned(),
            ));
        }
        // Stage inputs and retire caller custody only on first entry to this
        // site; resumptions after a budget or readiness yield re-enter `invoke`.
        if !binding.pending_at(operation.id) {
            let declarations = self.program.clone();
            let receiver = declarations.verified_boundary_machine(boundary)?;
            let prepared = self.prepare_component_arguments(
                structural_arguments,
                completion_receipts,
                receiver,
                binding.provider_program(),
                selected,
            )?;
            binding
                .prepare(
                    caller,
                    operation.id,
                    arguments,
                    structural_arguments,
                    prepared.custody,
                    self.account.as_ref(),
                )
                .map_err(&reject)?;
            self.live_affine_frontier = prepared.remaining_affine;
            self.live_claims = prepared.remaining_claims;
            for home in prepared.borrowed_mutations {
                self.invalidate_stored_provenance(&home);
            }
            for place in prepared.retired_sources {
                self.structural_values
                    .remove(&place)
                    .expect("owned source was staged without parent mutation");
            }
        }
        match binding
            .invoke(caller, operation.id, arguments, structural_arguments, meter)
            .map_err(|rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            })? {
            Some(
                status @ (TerminalExecutionStatus::SponsorExhausted(_)
                | TerminalExecutionStatus::HostComputationPending(_)),
            ) => {
                return Ok(OperationFlow::Yield(status));
            }
            Some(status @ TerminalExecutionStatus::AwaitingEffect(_)) => {
                if operation.suspension_crossing.is_none() {
                    return Err(reject(
                        "component readiness requires the caller's checked suspension crossing"
                            .to_owned(),
                    ));
                }
                return Ok(OperationFlow::Yield(status));
            }
            Some(_) => {
                return Err(reject(
                    "component invocation did not return normally".to_owned(),
                ));
            }
            None => {}
        }
        let completed = binding
            .completed()
            .ok_or_else(|| reject("component invocation lost its owned completion".to_owned()))?;
        let selected = binding.selected();
        if completed.provider() != selected.provider()
            || completed.candidate() != selected.candidate()
            || Some(completed.instance_namespace())
                == self.local_structural_identities.exposure_namespace
        {
            return Err(reject(
                "component completion has another provider, entry or instance namespace".to_owned(),
            ));
        }
        let program = std::sync::Arc::clone(&self.program);
        let receiver_boundary = program.verified_boundary_machine(boundary)?;
        let receiver = &receiver_boundary.result;
        let provider = binding.provider_program();
        let supplied = &provider
            .program
            .verified_boundary_machine(&selected.provider_boundary())?
            .result;
        let mut result_claims = None;
        let returned = match (receiver, supplied, completed.value()) {
            (
                BoundaryMachineResult::Unit,
                BoundaryMachineResult::Unit,
                TerminalExecutionResult::Unit,
            ) => Some(TerminalEffectResult::Unit),
            (
                BoundaryMachineResult::Scalar(left),
                BoundaryMachineResult::Scalar(right),
                TerminalExecutionResult::Scalar(value),
            ) if left == right && value.scalar_type() == left.scalar_type => {
                Some(TerminalEffectResult::Scalar(value.clone()))
            }
            (
                BoundaryMachineResult::Structural(left),
                BoundaryMachineResult::Structural(right),
                TerminalExecutionResult::ScalarCase(case),
            ) if left.multiplicity == right.multiplicity
                && left.multiplicity != terminal_psi::StructuralMultiplicity::Linear
                && left.qualifications.is_empty()
                && right.qualifications.is_empty()
                && left.projected_qualifications.is_empty()
                && right.projected_qualifications.is_empty()
                && case.value().structural_type == right.structural_type
                && matches!(&operation.result, OperationResult::Structural(result) if result.claims.is_empty())
                && completed.returned_claims().is_some_and(<[_]>::is_empty) =>
            {
                Some(TerminalEffectResult::Aggregate(
                    self.receive_component_case(provider, case.value(), left.structural_type)?,
                ))
            }
            (
                BoundaryMachineResult::Structural(left),
                BoundaryMachineResult::Structural(right),
                TerminalExecutionResult::Structural(returned),
            ) => {
                let types = self.structural_types();
                let receiver_type = types
                    .get(&left.structural_type)
                    .ok_or_else(|| reject("component receiver lost its result type".to_owned()))?;
                let provider_types = provider.program.structural_types();
                let provider_type = provider_types
                    .get(&right.structural_type)
                    .ok_or_else(|| reject("component producer lost its result type".to_owned()))?;
                let borrowed_claims = !returned.claims.is_empty()
                    && left.multiplicity == terminal_psi::StructuralMultiplicity::Affine
                    && receiver_type.nominal_cleanup.is_none()
                    && !receiver_type.descriptor_cleanup
                    && provider_type.nominal_cleanup.is_none()
                    && !provider_type.descriptor_cleanup;
                if returned.value.structural_type != right.structural_type
                    || left.multiplicity != right.multiplicity
                    || returned.value.projected_qualifications != right.projected_qualifications
                    || receiver_type.owns_linear_claim
                        != (left.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
                    || provider_type.owns_linear_claim != receiver_type.owns_linear_claim
                    || (!receiver_type.owns_linear_claim
                        && !borrowed_claims
                        && (!receiver_type.no_code_affine_cleanup
                            || !provider_type.no_code_affine_cleanup))
                    || !self
                        .program
                        .catalogs
                        .identities
                        .text(receiver_type.identity)
                        .zip(
                            provider
                                .program
                                .catalogs
                                .identities
                                .text(provider_type.identity),
                        )
                        .is_some_and(|(left, right)| !left.is_empty() && left == right)
                {
                    return Err(reject(
                        "component result lacks exact closed type or transferable Inert custody"
                            .to_owned(),
                    ));
                }
                let mut value = returned.value.clone();
                value.structural_type = left.structural_type;
                for domain in &mut value.qualifications {
                    *domain = selected.result_membership(*domain).ok_or_else(|| {
                        reject("component returned an unmapped membership".to_owned())
                    })?;
                }
                if value.qualifications.len() > 1 && !value.qualifications.is_sorted() {
                    value.qualifications.sort_unstable();
                }
                let domains = &self.program.catalogs.types.structural_domains;
                let entails = |actual: &[StructuralDomainId], required: &[StructuralDomainId]| {
                    required.iter().all(|identity| {
                        let domain = usize::try_from(identity.get())
                            .ok()
                            .and_then(|raw| raw.checked_sub(1))
                            .and_then(|slot| domains.get(slot))
                            .filter(|domain| domain.id == *identity)
                            .or_else(|| {
                                let first = domains.first()?;
                                if *identity < first.id {
                                    return None;
                                }
                                if *identity == first.id {
                                    return Some(first);
                                }
                                let last_index = domains.len() - 1;
                                if last_index == 0 {
                                    return None;
                                }
                                let last = &domains[last_index];
                                if *identity > last.id {
                                    return None;
                                }
                                if *identity == last.id {
                                    return Some(last);
                                }
                                if last_index <= 1 {
                                    return None;
                                }
                                let first_raw = first.id.get();
                                let offset = (identity.get() - first_raw) as usize;
                                if last.id.get() - first_raw == last_index as u64 {
                                    return Some(&domains[offset]);
                                }
                                if offset < last_index && domains[offset].id == *identity {
                                    return Some(&domains[offset]);
                                }
                                domains[1..last_index]
                                    .binary_search_by_key(identity, |domain| domain.id)
                                    .ok()
                                    .map(|domain_index| &domains[domain_index + 1])
                            });
                        domain.is_some_and(|domain| {
                            domain.carrier == left.structural_type
                                && domain
                                    .missing_membership_requirements(domains, actual)
                                    .is_some_and(|missing| missing.is_empty())
                        })
                    })
                };
                // When the remapped and receiving domain lists differ syntactically,
                // verify mutual entailment so equivalent closures still pass.
                let closures_match = if value.qualifications == left.qualifications {
                    entails(&value.qualifications, &left.qualifications)
                } else {
                    entails(&value.qualifications, &left.qualifications)
                        && entails(&left.qualifications, &value.qualifications)
                };
                if !closures_match {
                    return Err(reject(format!(
                        "component result membership closures differ: returned={:?}, receiving={:?}",
                        value.qualifications, left.qualifications,
                    )));
                }
                value.qualifications.clone_from(&left.qualifications);
                let claims = completed.returned_claims().ok_or_else(|| {
                    reject("component return lost its owned claim bindings".to_owned())
                })?;
                let OperationResult::Structural(result) = &operation.result else {
                    return Err(reject(
                        "component structural result has no receiving home".to_owned(),
                    ));
                };
                let frontier_start = terminal_psi::StructuralAffineDiscard {
                    place: result.place,
                    path: Vec::new(),
                    structural_type: semantic_vocabulary::StructuralTypeId::new(1)
                        .expect("1 is nonzero"),
                };
                if self.structural_values.contains_key(&result.place)
                    || crate::engine::custody::place_is_claimed(&self.live_claims, result.place)
                    || self
                        .live_affine_frontier
                        .range(frontier_start..)
                        .next()
                        .is_some_and(|value| value.place == result.place)
                {
                    return Err(reject(
                        "component receiving result place still owns custody".to_owned(),
                    ));
                }
                if receiver_type.owns_linear_claim {
                    if claims.len() != 1
                        || !claims[0].path.is_empty()
                        || returned.claims != [claims[0].claim]
                        || result.claims.len() != 1
                        || !result.claims[0].path.is_empty()
                    {
                        return Err(reject(
                            "linear component result lacks exactly one whole returned claim"
                                .to_owned(),
                        ));
                    }
                } else if borrowed_claims {
                    // The provider has relinquished each claim. Rebind only
                    // after its exact field and active case map to the caller.
                    let mut remaining = result.claims.iter().collect::<Vec<_>>();
                    for binding in claims {
                        let (path, leaf) = self.component_result_path(
                            completed.execution(),
                            right.structural_type,
                            left.structural_type,
                            &binding.path,
                        )?;
                        let Some(index) = remaining
                            .iter()
                            .position(|claim| claim.path.as_ref() == path.as_slice())
                        else {
                            return Err(reject("component result claim path differs".to_owned()));
                        };
                        if !types.declaration(&leaf)?.owns_linear_claim {
                            return Err(reject("component result claim has no owner".to_owned()));
                        }
                        remaining.swap_remove(index);
                    }
                    if !remaining.is_empty() {
                        return Err(reject("component result omitted a linear claim".to_owned()));
                    }
                } else if !claims.is_empty()
                    || !returned.claims.is_empty()
                    || !result.claims.is_empty()
                {
                    return Err(reject(
                        "nonlinear component result carries unexpected claims".to_owned(),
                    ));
                }
                if !result.claims.is_empty() {
                    let mut updated_claims = self.live_claims.clone();
                    for claim in &result.claims {
                        crate::engine::custody::bind_result_claim(
                            &mut updated_claims,
                            claim,
                            result,
                        )?;
                    }
                    result_claims = Some(updated_claims);
                }
                if result.structural_type != left.structural_type
                    || result.multiplicity != left.multiplicity
                    || result.qualifications != left.qualifications
                    || result.projected_qualifications != left.projected_qualifications
                {
                    return Err(reject(
                        "component result differs from the receiving declaration".to_owned(),
                    ));
                }
                if let Some(references) = self.receive_component_references(
                    completed.execution(),
                    completed.candidate(),
                    &returned.value,
                    result,
                    &receiver_boundary.structural_parameters,
                    structural_arguments,
                )? {
                    self.commit_component_references(result, references)?;
                    None
                } else {
                    if borrowed_claims || !result.projected_qualifications.is_empty() {
                        return Err(reject(
                            "component result requires borrowed storage".to_owned(),
                        ));
                    }
                    self.local_structural_identities.reserve_host_at_cursor(
                        &value,
                        self.local_structural_identities.cursor(),
                    )?;
                    Some(TerminalEffectResult::Structural(value))
                }
            }
            _ => {
                return Err(reject(
                    "component completion disagrees with the checked receiving result".to_owned(),
                ));
            }
        };
        let provider = completed.provider();
        let candidate = completed.candidate();
        let instance_namespace = completed.instance_namespace();
        if let Some(returned) = returned {
            self.commit_boundary_result(&operation.result, receiver, returned)?;
        }
        if let Some(updated_claims) = result_claims {
            self.live_claims = updated_claims;
        }
        self.effects.push(TerminalEffect::ComponentCall {
            site: crate::TerminalEffectWait {
                program: self.program.identity.clone(),
                machine: self.current_machine,
                block: self.current,
                operation: operation.id,
                boundary: *boundary,
            },
            provider,
            candidate,
            instance_namespace,
            effects: binding.acknowledge(),
        });
        Ok(OperationFlow::Advance)
    }
}
