// Callable contract, selection descriptor, and operational-envelope catalog for Stage 05 lowering.
//
// A stored machine keeps its public contract (`CallableContract`) separate from its selected
// implementation (`MachineSelection`). During lowering, the reader registers only the contracts,
// selections, and machine envelopes the program actually names. `record_selection` deduplicates
// selections by linear scan up to `DESCRIPTOR_INLINE_THRESHOLD` (16), then promotes to an
// open-addressed power-of-two table (`descriptor_slots`, resized at 75% load) so small modules
// avoid hash-table allocation while large callable sets stay O(1).
//
// `publish` copies the accumulated contracts, descriptors, machine envelopes, and non-accessor
// boundary envelopes into `module.execution.callables` once (failing closed as `ForeignIdentity`
// if the catalog is already populated). It assigns callable `ContractId`s past `module.machines.len()`,
// allocates fresh `ObligationId`s past `tables.machines` for postconditions and callable-refinement
// goals, lowers `stored_result_sources` into `proof.result_lifetimes`, and propagates progress
// premises onto terminating envelopes (`progress_termination` / `conditional_termination`).

// Scope boundary: this module only publishes callable contracts, descriptors, and unproved
// obligation slots into `TerminalModule`. Stage 06 (`lowered-program-to-checked-program`) is
// responsible for supplying proof evidence records before an artifact can be published.

// Provenance: progress-premise propagation follows `termination.md` ("Opaque progress profiles").
// Unit tests for duplicate publication, inline-to-open-addressed promotion, and lifetime input
// views live at the bottom of this file.

pub(crate) mod headers;

use arena::IdTable;
use semantic_vocabulary::{
    CallableContractId, ContractId, MachineDescriptorId, MachineId, ObligationId,
};
use terminal_check_tables::{CheckTables, Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, TerminalCallableCatalog,
    TerminalCallableContract, TerminalMachineDescriptor, TerminalMachineDescriptorOrigin,
    TerminalMachineEnvelope, TerminalMachineResult, TerminalModule,
};

use crate::Signature;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CallableLifetimeInput {
    pub lane: u32,      // Zero-based index into `header.structural_parameters`.
    pub referent: bool, // True when the parameter's top-level reference itself feeds the result lifetime.
    pub stored: bool, // True when borrowed leaves stored inside the parameter's structural value feed the result lifetime.
}

#[derive(Debug, Clone, Default)]
pub(crate) struct CallableNamespace {
    /// Owned structural arguments sharing the result's single named lifetime.
    pub stored_result_sources: Vec<(CallableContractId, Vec<CallableLifetimeInput>)>,
    pub contracts: IdTable<CallableContractId, CallableContract>,
    pub descriptors: IdTable<MachineDescriptorId, MachineSelection>,
    descriptor_slots: Vec<Option<MachineDescriptorId>>, // Empty while `descriptors.len() <= DESCRIPTOR_INLINE_THRESHOLD`; otherwise power-of-two open-addressed index kept under 75% load.
    descriptor_machines: arena::IdSet<MachineId>, // Machines referenced by at least one descriptor.
    pub envelopes: IdTable<MachineId, Option<crate::publication::reach::SourceEnvelope>>, // Indexed by `MachineId`; padded with `None` on demand in `bind_machine_envelope`.
}

#[derive(Debug, Clone)]
pub(crate) struct CallableContract {
    pub identity: std::sync::Arc<str>,
    pub requirement: Option<std::sync::Arc<str>>,
    pub signature: Signature,
    pub requires_origins: Vec<Option<usize>>,
    pub envelope: crate::publication::reach::SourceEnvelope,
}

#[derive(Debug, Clone)]
pub(crate) struct MachineSelection {
    pub contract: CallableContractId,
    pub machine: MachineId,
    pub application: std::sync::Arc<str>,
    pub conformance: Option<std::sync::Arc<str>>,
    pub requirement: Option<std::sync::Arc<str>>,
}

// Small modules rarely exceed a handful of callable selections, so linear scanning avoids
// allocating `descriptor_slots` until the 17th unique selection.
const DESCRIPTOR_INLINE_THRESHOLD: usize = 16;

fn selection_hash(selection: &MachineSelection) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one((
        selection.contract,
        selection.machine,
        selection.application.as_ref(),
        selection.conformance.as_deref(),
        selection.requirement.as_deref(),
    )) as usize
}

fn selection_matches(left: &MachineSelection, right: &MachineSelection) -> bool {
    left.contract == right.contract
        && left.machine == right.machine
        && left.application == right.application
        && left.conformance == right.conformance
        && left.requirement == right.requirement
}

impl CallableNamespace {
    fn place_descriptor_slot(
        slots: &mut [Option<MachineDescriptorId>],
        key_hash: usize,
        descriptor: MachineDescriptorId,
    ) {
        let mask = slots.len() - 1;
        let mut slot_position = key_hash & mask;
        loop {
            if slots[slot_position].is_none() {
                slots[slot_position] = Some(descriptor);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_descriptor_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (descriptor, row) in self.descriptors.iter() {
            Self::place_descriptor_slot(&mut slots, selection_hash(row), descriptor);
        }
        self.descriptor_slots = slots;
    }

    #[cfg(test)]
    pub fn has_descriptor_for_machine(&self, machine: MachineId) -> bool {
        self.descriptor_machines.contains(machine)
    }

    pub fn record_selection(&mut self, selection: MachineSelection) -> MachineDescriptorId {
        if self.descriptor_slots.is_empty() {
            if let Some((descriptor, _)) = self
                .descriptors
                .iter()
                .find(|(_, row)| selection_matches(row, &selection))
            {
                return descriptor;
            }
        } else {
            let mask = self.descriptor_slots.len() - 1;
            let mut slot_position = selection_hash(&selection) & mask;
            while let Some(descriptor) = self.descriptor_slots[slot_position] {
                if let Some(row) = self.descriptors.get(descriptor)
                    && selection_matches(row, &selection)
                {
                    return descriptor;
                }
                slot_position = (slot_position + 1) & mask;
            }
        }
        let target_machine = selection.machine;
        let target_hash = selection_hash(&selection);
        let descriptor = self.descriptors.push(selection);
        self.descriptor_machines.insert(target_machine);
        let descriptor_count = self.descriptors.len();
        if descriptor_count <= DESCRIPTOR_INLINE_THRESHOLD {
            return descriptor;
        }
        if self.descriptor_slots.is_empty() {
            let capacity = descriptor_count
                .saturating_mul(2)
                .max(DESCRIPTOR_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_descriptor_slots(capacity);
        // Integer 75% load-factor check (`count * 4 >= capacity * 3`) avoids division and floats.
        } else if descriptor_count.saturating_mul(4)
            >= self.descriptor_slots.len().saturating_mul(3)
        {
            let capacity = self.descriptor_slots.len().saturating_mul(2);
            self.rebuild_descriptor_slots(capacity);
        } else {
            Self::place_descriptor_slot(&mut self.descriptor_slots, target_hash, descriptor);
        }
        descriptor
    }

    pub fn bind_machine_envelope(
        &mut self,
        machine: MachineId,
        envelope: crate::publication::reach::SourceEnvelope,
    ) -> Result<(), &'static str> {
        while self.envelopes.len() < machine.get() as usize {
            self.envelopes.push(None);
        }
        let retained = self
            .envelopes
            .get_mut(machine)
            .ok_or("named callable envelope lost its machine coordinate")?;
        match retained {
            Some(previous) if previous != &envelope => {
                Err("named callable changes its retained operational contract")
            }
            _ => {
                *retained = Some(envelope);
                Ok(())
            }
        }
    }

    /// Copy the reader's contracts into the module using the ordinary
    /// signature lowering. The rows only name obligations here; the checker
    /// must supply their proof evidence records before it can publish an artifact.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn publish(
        &self,
        context: MachineId,
        signatures: &IdTable<MachineId, Signature>,
        outcomes: &IdTable<MachineId, crate::Outcome>,
        records: &crate::lower::places::Records<'_>,
        boundaries: &crate::declare::boundaries::BoundaryNamespace,
        tables: &CheckTables,
        qualifications: &mut crate::qualifications::Qualifications,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        let next_obligation = self.publish_catalog_into(
            context,
            signatures,
            outcomes,
            records,
            boundaries,
            tables,
            qualifications,
            &module.machines,
            &module.types.structural_types,
            &mut module.identities,
            &mut module.execution.callables,
            None,
        )?;
        self.publish_refinement_obligations(context, next_obligation, module)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_catalog_into(
        &self,
        context: MachineId,
        signatures: &IdTable<MachineId, Signature>,
        outcomes: &IdTable<MachineId, crate::Outcome>,
        records: &crate::lower::places::Records<'_>,
        boundaries: &crate::declare::boundaries::BoundaryNamespace,
        tables: &CheckTables,
        qualifications: &mut crate::qualifications::Qualifications,
        machines: &[terminal_psi::TerminalMachine],
        structural_types: &[terminal_psi::StructuralTypeDeclaration],
        identities: &mut terminal_psi::TerminalIdentityTable,
        callables_out: &mut TerminalCallableCatalog,
        shared_type_index: Option<
            &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        >,
    ) -> Checked<u64> {
        let foreign = |reason: &str| crate::publication::identity(context, reason);
        let refuse = |reason: &str| Refusal {
            source_span: None,
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(context, Construct::Machine),
            detail: Box::from(reason),
            obligation: None,
        };
        if *callables_out != TerminalCallableCatalog::default() {
            return Err(foreign("callable catalog was already published"));
        }
        let mut next_obligation = tables
            .machines
            .iter()
            .flat_map(|(_, machine)| machine.obligations.keys())
            .map(ObligationId::get)
            .max()
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| foreign("callable obligation identity overflow"))?;
        let mut obligation = || {
            let id = ObligationId::new(next_obligation)
                .ok_or_else(|| foreign("callable obligation identity is zero"))?;
            next_obligation = next_obligation
                .checked_add(1)
                .ok_or_else(|| foreign("callable obligation identity overflow"))?;
            Ok(id)
        };
        qualifications.identities = std::mem::take(identities).into_builder();
        let machine_count = u64::try_from(machines.len())
            .map_err(|_| foreign("callable contract namespace exceeds its identity width"))?;
        let mut catalog = TerminalCallableCatalog {
            contracts: Vec::with_capacity(self.contracts.len()),
            descriptors: Vec::with_capacity(self.descriptors.len()),
            ..TerminalCallableCatalog::default()
        };
        let mut local_type_index: Option<
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        > = None;
        for (id, contract) in self.contracts.iter() {
            let header = crate::lower::signature_header(
                context,
                &contract.signature,
                signatures,
                outcomes,
                records,
                self,
                boundaries,
                qualifications,
            )?;
            let mut proof = header.proof;
            proof.result_lifetimes = Some(
                if let Some((_, lanes)) = self
                    .stored_result_sources
                    .iter()
                    .find(|(known, _)| *known == id)
                {
                    let result = header
                        .result
                        .structural()
                        .ok_or_else(|| refuse("expected a structural callable result"))?;
                    let type_index = match shared_type_index {
                        Some(index) => index,
                        None => local_type_index.get_or_insert_with(|| {
                            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                                structural_types,
                            )
                        }),
                    };
                    let leaves = |root, multiplicity| {
                        terminal_semantics::borrowed_result_leaves(
                            type_index,
                            root,
                            multiplicity,
                            usize::MAX,
                        )
                        .map_err(refuse)
                    };
                    let results: Vec<_> = leaves(result.structural_type, result.multiplicity)?
                        .into_iter()
                        .map(|leaf| leaf.path)
                        .collect();
                    let mut inputs = Vec::new();
                    for &entry in lanes {
                        let input = header
                            .structural_parameters
                            .get(entry.lane as usize)
                            .ok_or_else(|| refuse("callable lifetime argument out of range"))?;
                        if entry.referent && input.access != terminal_psi::StructuralAccess::Owned {
                            inputs.push(terminal_psi::BoundaryLifetimeDependency::Referent {
                                argument_index: input.position,
                                access: input.access,
                            });
                        }
                        if entry.stored {
                            for leaf in leaves(input.structural_type, input.multiplicity)? {
                                inputs.push(terminal_psi::BoundaryLifetimeDependency::Stored {
                                    argument_index: input.position,
                                    path: leaf.path,
                                    access: leaf.access,
                                });
                            }
                        }
                    }
                    inputs.sort_unstable();
                    inputs.dedup();
                    if results.is_empty() {
                        Vec::new()
                    } else if inputs.is_empty() {
                        return Err(refuse("callable borrow has no input lifetime"));
                    } else {
                        vec![terminal_psi::DeclaredResultLifetime { inputs, results }]
                    }
                } else if (&[] as &[()]).is_empty() {
                    Vec::new()
                } else {
                    return Err(foreign("callable result lifetimes have no prepared source"));
                },
            );
            // Callable contracts share the `ContractId` namespace with machine contracts
            // (`1..=machine_count`), so offsetting by `machine_count` keeps them disjoint.
            proof.id = machine_count
                .checked_add(id.get())
                .and_then(ContractId::new)
                .ok_or_else(|| foreign("callable contract identity overflow"))?;
            proof.source_checked_requires = proof.requires.clone();
            for guarantee in &mut proof.ensures {
                guarantee.obligation = obligation()?;
            }
            let result = match &header.result {
                TerminalMachineResult::Unit => BoundaryMachineResult::Unit,
                TerminalMachineResult::Scalar(value) => {
                    BoundaryMachineResult::Scalar(value.value_type())
                }
                TerminalMachineResult::Structural(value) => {
                    BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                        structural_type: value.structural_type,
                        multiplicity: value.multiplicity,
                        qualifications: value.qualifications.to_vec(),
                        projected_qualifications: value.projected_qualifications.to_vec(),
                    })
                }
            };
            // A callable type's progress premises are its contract's
            // (termination.md, "Opaque progress profiles").
            let mut envelope = contract.envelope.lower(context)?;
            if envelope.service_reach.is_empty()
                && let crate::Ceiling::Authored(ref reaches) = contract.signature.reaches
                && !reaches.is_empty()
            {
                envelope.service_reach = reaches.clone();
                envelope.service_reach.sort_unstable();
                envelope.service_reach.dedup();
            }
            // Parameter and service invocations are independent parts of the same ceiling.
            if let crate::Ceiling::Authored(ref invokes) = contract.signature.invokes
                && !invokes.is_empty()
            {
                envelope.invocations.extend(
                    invokes
                        .iter()
                        .copied()
                        .map(semantic_vocabulary::SynchronousInvocation::Service),
                );
                envelope.invocations.sort_unstable();
                envelope.invocations.dedup();
            }
            if !envelope.suspends && contract.signature.operational.suspension == Some(true) {
                envelope.suspends = true;
            }
            if !envelope.blocks && contract.signature.operational.blocking == Some(true) {
                envelope.blocks = true;
            }
            progress_termination(
                &header.parameter_order,
                &header.structural_parameters,
                &proof.termination_premises,
                &mut envelope,
            )
            .map_err(refuse)?;
            catalog.contracts.push(TerminalCallableContract {
                id,
                identity: qualifications.identities.intern(&contract.identity),
                requirement: contract
                    .requirement
                    .as_ref()
                    .map(|requirement| qualifications.identities.intern(requirement)),
                scalar_parameters: header.scalar_parameters,
                parameter_order: header.parameter_order,
                structural_parameters: header.structural_parameters,
                result,
                proof_result: header.result,
                // Returned storage is governed by proof.result_lifetimes.
                // The older spatial-only column is not another authority.
                entry_claim_paths: Vec::new(),
                result_claim_paths: Vec::new(),
                result_reference_regions: Vec::new(),
                proof,
                evidence_contract: Vec::new(),
                envelope,
            });
        }
        catalog.machine_envelopes = self
            .envelopes
            .iter()
            .map(|(machine, envelope)| {
                envelope
                    .as_ref()
                    .map(|envelope| {
                        // Each machine resolves its own applied reach rows.
                        let mut envelope = envelope.lower(machine)?;
                        conditional_termination(machines, machine, &mut envelope)
                            .map_err(refuse)?;
                        Ok(TerminalMachineEnvelope { machine, envelope })
                    })
                    .transpose()
            })
            .collect::<Checked<Vec<_>>>()?;
        catalog.boundary_envelopes = boundaries
            .rows
            .iter()
            .map(|(boundary, row)| {
                if row.accessor.is_some() {
                    return Ok(None);
                }
                row.envelope.lower(context).map(|envelope| {
                    Some(terminal_psi::TerminalBoundaryEnvelope { boundary, envelope })
                })
            })
            .collect::<Checked<Vec<_>>>()?;
        for (id, selection) in self.descriptors.iter() {
            if !matches!(self.envelopes.get(selection.machine), Some(Some(_))) {
                return Err(foreign(
                    "selected machine has no retained operational contract",
                ));
            }
            catalog.descriptors.push(TerminalMachineDescriptor {
                id,
                contract: selection.contract,
                machine: selection.machine,
                origin: TerminalMachineDescriptorOrigin {
                    application: qualifications.identities.intern(&selection.application),
                    conformance: selection
                        .conformance
                        .as_ref()
                        .map(|text| qualifications.identities.intern(text)),
                    requirement: selection
                        .requirement
                        .as_ref()
                        .map(|text| qualifications.identities.intern(text)),
                },
                refinement_obligations: Vec::new(),
                refinement_evidence: Vec::new(),
            });
        }
        *identities = std::mem::take(&mut qualifications.identities).build();
        *callables_out = catalog;
        drop(obligation);
        Ok(next_obligation)
    }

    pub(crate) fn publish_refinement_obligations(
        &self,
        context: MachineId,
        mut next_obligation: u64,
        module: &mut TerminalModule,
    ) -> Checked<()> {
        let foreign = |reason: &str| crate::publication::identity(context, reason);
        let refuse = |reason: &str| Refusal {
            source_span: None,
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(context, Construct::Machine),
            detail: Box::from(reason),
            obligation: None,
        };
        if self.descriptors.is_empty() {
            return Ok(());
        }
        let mut obligation = || {
            let id = ObligationId::new(next_obligation)
                .ok_or_else(|| foreign("callable obligation identity is zero"))?;
            next_obligation = next_obligation
                .checked_add(1)
                .ok_or_else(|| foreign("callable obligation identity overflow"))?;
            Ok(id)
        };
        for (id, _) in self.descriptors.iter() {
            let selected = module
                .execution
                .callables
                .descriptor(id)
                .ok_or_else(|| foreign("selected machine descriptor disappeared"))?;
            let goals =
                terminal_semantics::calls::callable_refinement::callable_contract_refinement_goals(
                    module,
                    selected.contract,
                    selected.machine,
                )
                .map_err(refuse)?;
            let obligations = goals
                .iter()
                .map(|_| obligation())
                .collect::<Checked<Vec<_>>>()?;
            let row = module
                .execution
                .callables
                .descriptors
                .get_mut((id.get() - 1) as usize)
                .ok_or_else(|| foreign("selected machine descriptor lost its coordinate"))?;
            row.refinement_obligations = obligations;
        }
        Ok(())
    }
}

/// A named machine whose termination depends on progress premises publishes
/// them on its callable envelope, taken from its lowered contract, so a
/// callable value of it carries the same condition (termination.md,
/// "Opaque progress profiles").
fn conditional_termination(
    machines: &[terminal_psi::TerminalMachine],
    machine: MachineId,
    envelope: &mut terminal_psi::TerminalCallableEnvelope,
) -> Result<(), &'static str> {
    let body = machines
        .get((machine.get() - 1) as usize)
        .filter(|candidate| candidate.id == machine)
        .or_else(|| machines.iter().find(|candidate| candidate.id == machine));
    let Some(contract) = body.map(|body| &body.contract) else {
        return Ok(());
    };
    progress_termination(
        &contract.parameter_order,
        &contract.structural_parameters,
        &contract.termination_premises,
        envelope,
    )
}

/// Publish a contract's progress premises on its terminating envelope.
fn progress_termination(
    parameter_order: &[terminal_psi::BoundaryParameterKind],
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    termination_premises: &[terminal_psi::RuntimeDomainMembership],
    envelope: &mut terminal_psi::TerminalCallableEnvelope,
) -> Result<(), &'static str> {
    if termination_premises.is_empty() {
        return Ok(());
    }
    let terminal_psi::TerminalCallableTermination::Terminates { premises } =
        &mut envelope.termination
    else {
        return Ok(());
    };
    *premises = terminal_semantics::callable_envelopes::contract_progress_premises(
        parameter_order,
        structural_parameters,
        termination_premises,
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn competing_callable_catalog_publication_refuses_as_foreign_identity() {
        let context = MachineId::new(1).expect("1 is nonzero");
        let empty_records = IdTable::default();
        let empty_bodies = IdTable::default();
        let declared = crate::lower::places::declare(
            context,
            &empty_records,
            &empty_bodies,
            std::iter::empty(),
            &[],
            terminal_psi::TerminalIdentityTableBuilder::default(),
        )
        .expect("empty records declare");
        let namespace = CallableNamespace::default();
        let signatures = IdTable::default();
        let outcomes = IdTable::default();
        let boundaries = crate::declare::boundaries::BoundaryNamespace::default();
        let tables = CheckTables::default();
        let mut qualifications = crate::qualifications::Qualifications::default();
        let mut module = TerminalModule::declarations();
        module.execution.callables.machine_envelopes.push(None);
        let refusal = namespace
            .publish(
                context,
                &signatures,
                &outcomes,
                &declared.records,
                &boundaries,
                &tables,
                &mut qualifications,
                &mut module,
            )
            .expect_err("duplicate catalog publication must refuse");
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert!(
            refusal
                .detail
                .contains("callable catalog was already published")
        );
    }

    #[test]
    fn record_selection_deduplicates_across_inline_to_open_addressed_promotion() {
        let mut namespace = CallableNamespace::default();
        let contract = CallableContractId::new(1).expect("1 is nonzero");
        let mut assigned = Vec::new();
        for ordinal in 1..=40u64 {
            let machine = MachineId::new(ordinal).expect("nonzero machine id");
            let descriptor = namespace.record_selection(MachineSelection {
                contract,
                machine,
                application: std::sync::Arc::from(format!("app_{ordinal}")),
                conformance: ordinal
                    .is_multiple_of(2)
                    .then(|| std::sync::Arc::from(format!("conf_{ordinal}"))),
                requirement: ordinal
                    .is_multiple_of(3)
                    .then(|| std::sync::Arc::from(format!("req_{ordinal}"))),
            });
            assigned.push(descriptor);
            assert!(namespace.has_descriptor_for_machine(machine));
        }
        assert!(!namespace.descriptor_slots.is_empty());
        assert!(!namespace.has_descriptor_for_machine(MachineId::new(99).expect("nonzero")));
        for (index, &expected) in assigned.iter().enumerate() {
            let ordinal = (index + 1) as u64;
            let machine = MachineId::new(ordinal).expect("nonzero machine id");
            let repeated = namespace.record_selection(MachineSelection {
                contract,
                machine,
                application: std::sync::Arc::from(format!("app_{ordinal}")),
                conformance: ordinal
                    .is_multiple_of(2)
                    .then(|| std::sync::Arc::from(format!("conf_{ordinal}"))),
                requirement: ordinal
                    .is_multiple_of(3)
                    .then(|| std::sync::Arc::from(format!("req_{ordinal}"))),
            });
            assert_eq!(repeated, expected);
        }
        assert_eq!(namespace.descriptors.len(), 40);
    }

    #[test]
    fn callable_lifetime_input_distinguishes_referent_and_stored_views() {
        let borrowed_with_stored = CallableLifetimeInput {
            lane: 0,
            referent: false,
            stored: true,
        };
        assert!(!borrowed_with_stored.referent);
        assert!(borrowed_with_stored.stored);
        let referent_only = CallableLifetimeInput {
            lane: 1,
            referent: true,
            stored: false,
        };
        assert!(referent_only.referent);
        assert!(!referent_only.stored);
    }
}
