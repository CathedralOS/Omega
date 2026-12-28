// Defines checked callable contracts, operational envelopes, and closed machine
// descriptors in `TerminalCallableCatalog`.

use crate::{
    BoundaryMachineResult, BoundaryParameterKind, MachineContract, StructuralParameterDeclaration,
    StructuralPathSegment, TerminalDynamicClaimPath, TerminalDynamicReferenceRegion,
    TerminalIdentityIndex, ValueDeclaration,
};
use semantic_vocabulary::{
    BoundaryMachineId, CallableContractId, ContractId, MachineDescriptorId, MachineId,
    ObligationId, ServiceId, StructuralDomainId,
};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TerminalCallableCatalog {
    pub contracts: Vec<TerminalCallableContract>, // Indexed by 1-based `CallableContractId - 1`.
    pub descriptors: Vec<TerminalMachineDescriptor>, // Indexed by 1-based `MachineDescriptorId - 1`.
    pub machine_envelopes: Vec<Option<TerminalMachineEnvelope>>, // Indexed by 1-based `MachineId - 1`.
    pub boundary_envelopes: Vec<Option<TerminalBoundaryEnvelope>>, // Indexed by 1-based `BoundaryMachineId - 1`.
    pub declaration_envelopes: Vec<TerminalDeclarationEnvelope>, // Sorted by `ContractId`; duplicates fail lookup closed.
}

/// Named declarations publish their own operational contract independently of
/// the structural callable contracts to which a value may be assigned.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalMachineEnvelope {
    pub machine: MachineId,
    pub envelope: TerminalCallableEnvelope,
}

/// A bodyless requirement retains its complete operational contract, including
/// which callable parameters it may enter before returning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalBoundaryEnvelope {
    pub boundary: BoundaryMachineId,
    pub envelope: TerminalCallableEnvelope,
}

/// A selected requirement keeps its complete public effects beside its own
/// contract, independently of the executable body chosen to implement it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalDeclarationEnvelope {
    pub contract: ContractId,
    pub envelope: TerminalCallableEnvelope,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallableContract {
    pub id: CallableContractId,
    pub identity: TerminalIdentityIndex,
    /// A named requirement admits only descriptors already bound to its route.
    /// A structural callable has no such restriction on its supplier.
    pub requirement: Option<TerminalIdentityIndex>,
    pub scalar_parameters: Vec<ValueDeclaration>,
    pub parameter_order: Vec<BoundaryParameterKind>,
    pub structural_parameters: Vec<StructuralParameterDeclaration>,
    pub result: BoundaryMachineResult,
    pub proof_result: crate::TerminalMachineResult,
    pub entry_claim_paths: Vec<TerminalDynamicClaimPath>,
    pub result_claim_paths: Vec<Vec<StructuralPathSegment>>,
    pub result_reference_regions: Vec<TerminalDynamicReferenceRegion>,
    pub proof: MachineContract,
    pub evidence_contract: Vec<TerminalCallableEvidenceLane>,
    pub envelope: TerminalCallableEnvelope,
}

/// The public evidence contract retains its complete checked proposition and
/// formal subjects independently of the module's supplied lane table.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TerminalCallableEvidenceLane {
    pub kind: crate::EvidenceContractLaneKind,
    pub position: u32,
    pub declaration: crate::PropositionDeclaration,
    pub application: crate::PropositionApplicationIdentity,
    pub term: crate::EvidenceTermDeclaration,
    pub argument_subjects: Vec<crate::EvidenceArgumentSubject>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalMachineDescriptor {
    pub id: MachineDescriptorId,
    pub contract: CallableContractId,
    pub machine: MachineId,
    pub origin: TerminalMachineDescriptorOrigin,
    pub refinement_obligations: Vec<ObligationId>,
    pub refinement_evidence: Vec<crate::ProofEvidenceEnvelope>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalMachineDescriptorOrigin {
    pub application: TerminalIdentityIndex,
    pub conformance: Option<TerminalIdentityIndex>,
    pub requirement: Option<TerminalIdentityIndex>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallableEnvelope {
    pub service_reach: Vec<ServiceId>,
    pub invocations: Vec<TerminalCallableInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}

pub type TerminalCallableInvocation = semantic_vocabulary::SynchronousInvocation<ServiceId>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalCallableTermination {
    NotGuaranteed,
    Terminates {
        premises: Vec<TerminalCallableTerminationPremise>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallableTerminationPremise {
    pub parameter: u32,
    pub path: Vec<StructuralPathSegment>,
    pub domain: StructuralDomainId,
}

impl TerminalCallableCatalog {
    // Look up by `ContractId` in `declaration_envelopes`, checking adjacent
    // entries so duplicate rows for the same contract fail closed as `None`.
    pub fn declaration_envelope(&self, contract: ContractId) -> Option<&TerminalCallableEnvelope> {
        let rows = &self.declaration_envelopes;
        let first = rows.first()?;
        if contract < first.contract {
            return None;
        }
        if contract == first.contract {
            return rows
                .get(1)
                .is_none_or(|next| next.contract != contract)
                .then_some(&first.envelope);
        }
        let last_index = rows.len() - 1;
        let last = &rows[last_index];
        if contract > last.contract {
            return None;
        }
        if contract == last.contract {
            return (rows[last_index - 1].contract != contract).then_some(&last.envelope);
        }
        if last_index <= 1 {
            return None;
        }
        let position = 1 + rows[1..last_index].partition_point(|row| row.contract < contract);
        let row = rows.get(position)?;
        if row.contract != contract
            || rows
                .get(position + 1)
                .is_some_and(|next| next.contract == contract)
        {
            return None;
        }
        Some(&row.envelope)
    }

    pub fn validate_scalar_type(
        &self,
        scalar: semantic_vocabulary::ScalarType,
    ) -> Result<(), &'static str> {
        if let semantic_vocabulary::ScalarType::Callable(contract) = scalar
            && self.contract(contract).is_none()
        {
            return Err("callable scalar type names an absent or stale contract");
        }
        Ok(())
    }

    pub fn contract(&self, id: CallableContractId) -> Option<&TerminalCallableContract> {
        let ordinal = usize::try_from(id.get().checked_sub(1)?).ok()?;
        self.contracts
            .get(ordinal)
            .filter(|contract| contract.id == id)
    }

    pub fn machine_envelope(&self, machine: MachineId) -> Option<&TerminalCallableEnvelope> {
        let ordinal = usize::try_from(machine.get().checked_sub(1)?).ok()?;
        self.machine_envelopes
            .get(ordinal)?
            .as_ref()
            .filter(|row| row.machine == machine)
            .map(|row| &row.envelope)
    }

    pub fn boundary_envelope(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&TerminalCallableEnvelope> {
        let ordinal = usize::try_from(boundary.get().checked_sub(1)?).ok()?;
        self.boundary_envelopes
            .get(ordinal)?
            .as_ref()
            .filter(|row| row.boundary == boundary)
            .map(|row| &row.envelope)
    }

    pub fn descriptor(&self, id: MachineDescriptorId) -> Option<&TerminalMachineDescriptor> {
        let ordinal = usize::try_from(id.get().checked_sub(1)?).ok()?;
        self.descriptors
            .get(ordinal)
            .filter(|descriptor| descriptor.id == id)
    }

    /// Whether a runtime callable value of contract `actual` may widen into
    /// structural contract `destination` without rebinding. Only a structural
    /// destination (`requirement.is_none()`) is eligible; a requirement-bound
    /// destination always requires its exact route.
    pub fn structural_widens_from(
        &self,
        destination: CallableContractId,
        actual: CallableContractId,
    ) -> bool {
        // Widening is only defined between distinct contracts, and never across
        // contracts carrying proof obligations because widening does not re-check them.
        if destination == actual {
            return false;
        }
        let (Some(target_contract), Some(source_contract)) =
            (self.contract(destination), self.contract(actual))
        else {
            return false;
        };
        if target_contract.requirement.is_some()
            || (source_contract.envelope.suspends && !target_contract.envelope.suspends)
            || (source_contract.envelope.blocks && !target_contract.envelope.blocks)
            || source_contract.scalar_parameters.len() != target_contract.scalar_parameters.len()
            || source_contract.structural_parameters.len()
                != target_contract.structural_parameters.len()
            || !source_contract.proof.requires.is_empty()
            || !target_contract.proof.requires.is_empty()
            || !source_contract.proof.source_checked_requires.is_empty()
            || !target_contract.proof.source_checked_requires.is_empty()
            || !source_contract.proof.ensures.is_empty()
            || !target_contract.proof.ensures.is_empty()
            || !source_contract.proof.outcome_specific_ensures.is_empty()
            || !target_contract.proof.outcome_specific_ensures.is_empty()
            || !source_contract.proof.membership_requires.is_empty()
            || !target_contract.proof.membership_requires.is_empty()
            || !source_contract.proof.membership_ensures.is_empty()
            || !target_contract.proof.membership_ensures.is_empty()
            || !source_contract.proof.entry_claims.is_empty()
            || !target_contract.proof.entry_claims.is_empty()
            || !source_contract.proof.content_entry_claims.is_empty()
            || !target_contract.proof.content_entry_claims.is_empty()
            || !source_contract.proof.erased_scalar_formals.is_empty()
            || !target_contract.proof.erased_scalar_formals.is_empty()
            || !source_contract.proof.erased_proof_formals.is_empty()
            || !target_contract.proof.erased_proof_formals.is_empty()
            || source_contract.parameter_order != target_contract.parameter_order
            || source_contract.result != target_contract.result
            || source_contract.proof_result != target_contract.proof_result
            || source_contract.proof.result_lifetimes != target_contract.proof.result_lifetimes
            || !published_writes_widen(
                &target_contract.proof.published_writes,
                &source_contract.proof.published_writes,
            )
            || (!matches!(
                target_contract.envelope.termination,
                TerminalCallableTermination::NotGuaranteed
            ) && (source_contract.envelope.termination != target_contract.envelope.termination
                || source_contract.proof.termination_premises
                    != target_contract.proof.termination_premises))
            || source_contract.proof.crash_routes != target_contract.proof.crash_routes
        {
            return false;
        }
        source_contract
            .scalar_parameters
            .iter()
            .zip(&target_contract.scalar_parameters)
            .all(|(source_parameter, target_parameter)| {
                source_parameter.value_type() == target_parameter.value_type()
            })
            && source_contract
                .structural_parameters
                .iter()
                .zip(&target_contract.structural_parameters)
                .all(|(source_parameter, target_parameter)| {
                    source_parameter.position == target_parameter.position
                        && source_parameter.structural_type == target_parameter.structural_type
                        && source_parameter.multiplicity == target_parameter.multiplicity
                        && source_parameter.access == target_parameter.access
                        && source_parameter.qualifications == target_parameter.qualifications
                        && source_parameter.projected_qualifications
                            == target_parameter.projected_qualifications
                        && source_parameter.additional_input_qualifications
                            == target_parameter.additional_input_qualifications
                })
            && source_contract.entry_claim_paths == target_contract.entry_claim_paths
            && source_contract.result_claim_paths == target_contract.result_claim_paths
            && source_contract.result_reference_regions == target_contract.result_reference_regions
            && source_contract.evidence_contract == target_contract.evidence_contract
            && source_contract
                .envelope
                .service_reach
                .iter()
                .all(|service| target_contract.envelope.service_reach.contains(service))
            && source_contract
                .envelope
                .invocations
                .iter()
                .all(|invocation| target_contract.envelope.invocations.contains(invocation))
    }
}

fn published_writes_widen(
    destination: &crate::PublishedWriteFrame,
    actual: &crate::PublishedWriteFrame,
) -> bool {
    match (destination, actual) {
        (None, _) => true,
        (Some(dst_writes), Some(src_writes)) => {
            src_writes.iter().all(|write| dst_writes.contains(write))
        }
        (Some(_), None) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeclaredResultLifetime, RuntimeDomainMembership, TerminalMachineResult};
    use semantic_vocabulary::{ScalarDomainId, ScalarTerm};

    fn structural_contract(id: u64) -> TerminalCallableContract {
        TerminalCallableContract {
            id: CallableContractId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(id).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        }
    }

    #[test]
    fn structural_widening_enforces_result_lifetimes_write_frames_and_termination_premises() {
        let dst_id = CallableContractId::new(1).unwrap();
        let src_id = CallableContractId::new(2).unwrap();

        // 1. Mismatched `result_lifetimes` must not widen.
        let mut destination = structural_contract(1);
        let mut source = structural_contract(2);
        destination.proof.result_lifetimes = Some(Vec::new());
        source.proof.result_lifetimes = Some(vec![DeclaredResultLifetime {
            inputs: Vec::new(),
            results: Vec::new(),
        }]);
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(!catalog.structural_widens_from(dst_id, src_id));

        // 2. Write-frame widening: conservative src cannot widen into restricted dst; subset widens safely.
        let mut destination = structural_contract(1);
        let mut source = structural_contract(2);
        destination.proof.published_writes = Some(Vec::new());
        source.proof.published_writes = None;
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(!catalog.structural_widens_from(dst_id, src_id));

        source.proof.published_writes = Some(vec![(0, Vec::new())]);
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(!catalog.structural_widens_from(dst_id, src_id));

        destination.proof.published_writes = Some(vec![(0, Vec::new()), (1, Vec::new())]);
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(catalog.structural_widens_from(dst_id, src_id));

        destination.proof.published_writes = None;
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(catalog.structural_widens_from(dst_id, src_id));

        // 3. Mismatched `termination_premises` fails when dst guarantees termination, passes when dst is NotGuaranteed.
        let mut destination = structural_contract(1);
        let mut source = structural_contract(2);
        source
            .proof
            .termination_premises
            .push(RuntimeDomainMembership::Scalar {
                subject: ScalarTerm::boolean(true),
                domain: ScalarDomainId::new(1).unwrap(),
            });
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination.clone(), source.clone()],
            ..Default::default()
        };
        assert!(!catalog.structural_widens_from(dst_id, src_id));

        destination.envelope.termination = TerminalCallableTermination::NotGuaranteed;
        let catalog = TerminalCallableCatalog {
            contracts: vec![destination, source],
            ..Default::default()
        };
        assert!(catalog.structural_widens_from(dst_id, src_id));
    }
}
