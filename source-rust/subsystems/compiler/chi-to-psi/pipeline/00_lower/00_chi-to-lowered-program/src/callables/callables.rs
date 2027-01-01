// Publishes callable contracts, selection descriptors, and operational
// envelopes from `chi_internal::callables::CallableNamespace` into `TerminalModule`.

pub(crate) mod headers;
pub(crate) use chi_internal::callables::CallableNamespace;

use arena::IdTable;
use semantic_vocabulary::{ContractId, MachineId, ObligationId};
use terminal_check_tables::{CheckTables, Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, TerminalCallableCatalog,
    TerminalCallableContract, TerminalMachineDescriptor, TerminalMachineDescriptorOrigin,
    TerminalMachineEnvelope, TerminalMachineResult, TerminalModule,
};

use crate::Signature;

pub(crate) trait PublishCallableNamespace {
    #[allow(clippy::too_many_arguments)]
    fn publish_catalog_into(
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
    ) -> Checked<u64>;

    fn publish_refinement_obligations(
        &self,
        context: MachineId,
        next_obligation: u64,
        module: &mut TerminalModule,
    ) -> Checked<()>;
}

impl PublishCallableNamespace for CallableNamespace {
    /// Copy the reader's contracts into the module using the ordinary
    /// signature lowering. The rows only name obligations here; the checker
    /// must supply their proof evidence records before it can publish an artifact.
    #[allow(clippy::too_many_arguments)]
    fn publish_catalog_into(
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
                proof,
                evidence_contract: Vec::new(),
                envelope,
            });
        }
        let mut machine_rows = arena::FlatFnvMap::new();
        if !self.envelopes.is_empty() {
            for body in machines {
                machine_rows.insert(body.id.get(), body);
            }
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
                        conditional_termination(&machine_rows, machine, &mut envelope)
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

    fn publish_refinement_obligations(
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
    machines: &arena::FlatFnvMap<u64, &terminal_psi::TerminalMachine>,
    machine: MachineId,
    envelope: &mut terminal_psi::TerminalCallableEnvelope,
) -> Result<(), &'static str> {
    let body = machines.get(machine.get());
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
    use chi_internal::callables::CallableLifetimeInput;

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
            .publish_catalog_into(
                context,
                &signatures,
                &outcomes,
                &declared.records,
                &boundaries,
                &tables,
                &mut qualifications,
                &module.machines,
                &module.types.structural_types,
                &mut module.identities,
                &mut module.execution.callables,
                None,
            )
            .and_then(|next| namespace.publish_refinement_obligations(context, next, &mut module))
            .expect_err("duplicate catalog publication must refuse");
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert!(
            refusal
                .detail
                .contains("callable catalog was already published")
        );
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
