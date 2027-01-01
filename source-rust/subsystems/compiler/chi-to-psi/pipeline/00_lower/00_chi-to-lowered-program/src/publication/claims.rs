// Publishes logical linear claim names, call/cleanup transfers, and boundary
// completion compositions after storage lowering; Stage 06 reconstructs and
// checks them independently.

use crate::{MachineNames, MachineSources};
use semantic_vocabulary::{ClaimId, MachineId};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    EntryClaim, MachineContract, StructuralAccess, StructuralDomainDeclaration,
    StructuralTypeDeclaration, TerminalModule,
};
use terminal_semantics::plain_affine::{ClaimsPlan, Error as ClaimError};

pub(crate) struct ClaimOrigins<'a> {
    pub(crate) sources: &'a terminal_check_tables::CheckingRows<MachineId, MachineSources>,
    pub(crate) names: &'a terminal_check_tables::CheckingRows<MachineId, MachineNames>,
}

pub(crate) fn preparation_error(
    machine: MachineId,
    error: terminal_semantics::plain_affine::Error,
    origins: Option<&ClaimOrigins<'_>>,
) -> Refusal {
    let refusal = crate::lower::machine_order::WalkRefusal::new(&error);
    Refusal {
        reason: refusal.reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, refusal.concerns),
        source_span: origins.and_then(|origins| {
            refusal
                .origin(origins.sources.get(machine))
                .and_then(|origin| origin.span())
                .or_else(|| origins.names.get(machine)?.declared)
        }),
        detail: format!("preparing logical claim transport: {}", refusal.detail).into_boxed_str(),
        obligation: None,
    }
}

pub(crate) fn publish_headers(
    diagnostic: MachineId,
    module: &mut TerminalModule,
    finished_slots: &[bool],
) -> Checked<()> {
    let mut headers: Vec<(MachineId, &mut MachineContract)> = module
        .execution
        .declaration_contracts
        .iter_mut()
        .map(|contract| (diagnostic, contract))
        .chain(
            module
                .machines
                .iter_mut()
                .enumerate()
                .filter(|(slot, _)| !finished_slots.get(*slot).copied().unwrap_or(false))
                .map(|(_, machine)| (machine.id, &mut machine.contract)),
        )
        .collect();
    publish_header_claims(
        &mut headers,
        &module.types.structural_types,
        &module.types.structural_domains,
        &module.identities,
    )?;
    terminal_semantics::plain_affine::publish_callable_claims(
        &mut module.execution.callables.contracts,
        &module.types.structural_types,
    )
    .map_err(|error| preparation_error(diagnostic, error, None))?;
    Ok(())
}
/// Prepare the same guarded paths as plain_affine::publish_contract_claims
/// once per owned type. Each contract numbers its claims in parameter order.
/// Keep lookup failures with their type until the first header that needs it.
fn publish_header_claims(
    headers: &mut [(MachineId, &mut MachineContract)],
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Checked<()> {
    use terminal_semantics::content_transformations::entry_claims::{
        has_content_projection_domains, publish_declared_entry_contents,
    };
    use terminal_semantics::owned_structure::{ClaimTypes, claim_catalogue};
    let Some(&(first, _)) = headers.first() else {
        return Ok(());
    };
    let malformed = |machine, detail| {
        preparation_error(
            machine,
            terminal_semantics::plain_affine::Error::Malformed { detail, site: None },
            None,
        )
    };
    let mut paths: Vec<_> = types.iter().map(|row| (row.id, None)).collect();
    if !paths.is_sorted_by_key(|row| row.0) {
        paths.sort_unstable_by_key(|row| row.0);
    }
    if paths.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(malformed(
            first,
            "claim catalogue repeats a structural type",
        ));
    }
    let catalogue = ClaimTypes::new(types).map_err(|detail| malformed(first, detail))?;
    for (_, contract) in headers.iter() {
        for formal in &contract.structural_parameters {
            if formal.access == StructuralAccess::Owned
                && let Ok(slot) = paths.binary_search_by_key(&formal.structural_type, |row| row.0)
            {
                let _ = paths[slot].1.get_or_insert_with(|| {
                    claim_catalogue(&catalogue, formal.structural_type, usize::MAX)
                });
            }
        }
    }
    let any_content_projection = has_content_projection_domains(domains);
    let mut domain_content_flags: Vec<(semantic_vocabulary::StructuralDomainId, bool)> =
        if any_content_projection {
            domains
                .iter()
                .map(|domain| (domain.id, domain.content_projection.is_some()))
                .collect()
        } else {
            Vec::new()
        };
    if !domain_content_flags.is_sorted_by_key(|row| row.0) {
        domain_content_flags.sort_unstable_by_key(|row| row.0);
    }
    let needs_content_publish = |contract: &MachineContract| -> bool {
        if !contract.content_entry_claims.is_empty() {
            return true;
        }
        if !any_content_projection {
            return false;
        }
        contract
            .structural_parameters
            .iter()
            .filter(|formal| formal.access == StructuralAccess::Owned)
            .any(|formal| {
                formal
                    .qualifications
                    .iter()
                    .chain(
                        formal
                            .projected_qualifications
                            .iter()
                            .chain(&formal.additional_input_qualifications)
                            .map(|row| &row.domain),
                    )
                    .any(|domain_id| {
                        match domain_content_flags.binary_search_by_key(domain_id, |row| row.0) {
                            Ok(slot) => domain_content_flags[slot].1,
                            Err(_) => true,
                        }
                    })
            })
    };
    let parallel = worker_budget::current_workers() > 1 && headers.len() > 1;
    let outcomes =
        crate::lower::machine_order::map_ordered(parallel, headers, |(machine, contract)| {
            let mut entries = Vec::new();
            let mut next = 1u64;
            for formal in &contract.structural_parameters {
                if formal.access != StructuralAccess::Owned {
                    continue;
                }
                let slot = paths
                    .binary_search_by_key(&formal.structural_type, |row| row.0)
                    .map_err(|_| {
                        malformed(*machine, "claim catalogue names an absent structural type")
                    })?;
                let owned_paths = paths[slot]
                    .1
                    .as_ref()
                    .ok_or_else(|| malformed(*machine, "owned parameter has no claim catalogue"))?
                    .as_ref()
                    .map_err(|&detail| malformed(*machine, detail))?;
                for path in owned_paths {
                    let claim = ClaimId::new(next)
                        .ok_or_else(|| malformed(*machine, "claim identity overflows"))?;
                    next = next
                        .checked_add(1)
                        .ok_or_else(|| malformed(*machine, "claim identity overflows"))?;
                    entries.push(EntryClaim {
                        claim,
                        input: formal.place,
                        path: (path.clone()).into(),
                    });
                }
            }
            contract.entry_claims = entries;
            if needs_content_publish(contract) {
                publish_declared_entry_contents(types, domains, identities, contract).map_err(
                    |detail| Refusal {
                        reason: RefusalReason::ForeignIdentity,
                        site: terminal_check_tables::RefusalSite::Machine(
                            *machine,
                            Construct::Machine,
                        ),
                        source_span: None,
                        detail: detail.into(),
                        obligation: None,
                    },
                )
            } else {
                Ok(())
            }
        });
    outcomes.into_iter().collect()
}

pub(crate) struct ClaimPublishInputs<'a> {
    pub origins: ClaimOrigins<'a>,
    pub nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub finished_slots: &'a [bool],
}

fn install_claim_wave(
    module: &mut TerminalModule,
    origins: &ClaimOrigins<'_>,
    plans: impl Iterator<Item = (usize, Result<ClaimsPlan, ClaimError>)>,
) -> Checked<crate::lower::machine_order::DirtySlots> {
    let mut receipt_changes = Vec::new();
    for (slot, result) in plans {
        let machine = &mut module.machines[slot];
        let machine_id = machine.id;
        let plan = match result {
            Ok(plan) => plan,
            // Stage 06 reports unavailable storage at the ownership obligation.
            Err(ClaimError::Unavailable(_)) => continue,
            Err(error) => return Err(preparation_error(machine_id, error, Some(origins))),
        };
        if plan.entry_claims != machine.contract.entry_claims {
            return Err(crate::publication::identity(
                machine.id,
                "claim walk disagrees with the published entry claims",
            ));
        }
        if plan
            .install(machine)
            .map_err(|error| preparation_error(machine_id, error, Some(origins)))?
        {
            receipt_changes.push(slot);
        }
    }
    // Receipts can change a provider's write effect. The next wave, or
    // write-frame inference after the last wave, must invalidate summaries
    // of transitive callers as well as the edited machine's descriptor row.
    Ok(crate::lower::machine_order::DirtySlots {
        summary_changed: receipt_changes.into(),
        ..Default::default()
    })
}

/// Returns the carried analyses with the slots they have not seen edited yet:
/// the machines whose completion receipts changed here, and `dirty` when no
/// walk consumed it.
pub(crate) fn publish(
    diagnostic: MachineId,
    inputs: ClaimPublishInputs<'_>,
    module: &mut TerminalModule,
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    mut dirty: crate::lower::machine_order::DirtySlots,
    prepublished_headers: bool,
    claims_installed: &[bool],
) -> Checked<(
    Option<terminal_semantics::ReusableModuleAnalyses>,
    crate::lower::machine_order::DirtySlots,
)> {
    let ClaimPublishInputs {
        origins,
        nominal_calls,
        finished_slots,
    } = inputs;
    if !prepublished_headers {
        publish_headers(diagnostic, module, finished_slots)?;
    }
    let missing_slots: Vec<_> = (0..module.machines.len())
        .filter(|&slot| {
            !finished_slots.get(slot).copied().unwrap_or(false)
                && !claims_installed.get(slot).copied().unwrap_or(false)
                && carried
                    .as_ref()
                    .and_then(|bundle| bundle.tiles().get(slot))
                    .into_iter()
                    .all(|row| row.claims_work())
        })
        .collect();
    let mut carried_out = carried;
    let parallel = worker_budget::current_workers() > 1;
    let default_tiles = Default::default();
    let waves = if missing_slots.len() > crate::MACHINE_WAVE {
        carried_out
            .as_ref()
            .map(|bundle| bundle.tiles())
            .unwrap_or(&default_tiles)
            .bottom_up_slot_waves_from_tiles(module, &missing_slots, crate::MACHINE_WAVE)
    } else {
        missing_slots
            .chunks(crate::MACHINE_WAVE)
            .map(<[usize]>::to_vec)
            .collect()
    };
    let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
        module,
        carried_out
            .as_ref()
            .map(|bundle| bundle.tiles())
            .unwrap_or(&default_tiles),
        &waves,
    );
    for wave_slots in &waves {
        let (computed, returned_carried): (
            Vec<_>,
            Option<terminal_semantics::ReusableModuleAnalyses>,
        ) = {
            let mut walks = crate::lower::machine_order::ModuleWalks::from_reusable_split(
                module,
                nominal_calls,
                carried_out.take(),
                &dirty.local_only,
                &dirty.summary_changed,
            );
            let planning = walks.planning_wave(wave_slots.iter().copied());
            let plan = |&slot: &usize| planning.affine(module.machines[slot].id)?.plan_claims();
            let out = crate::lower::machine_order::map_ordered(
                parallel && wave_slots.len() > 1,
                wave_slots,
                plan,
            );
            walks.finish_storage_wave(&mut evictor, wave_slots);
            (out, walks.into_reusable())
        };
        carried_out = returned_carried;
        dirty = install_claim_wave(module, &origins, wave_slots.iter().copied().zip(computed))?;
    }
    if !terminal_semantics::content_transformations::boundary_calls::has_declared_conservation(
        module,
    ) {
        return Ok((carried_out, dirty));
    }
    for ordinal in 0..module.machines.len() {
        if carried_out
            .as_ref()
            .and_then(|bundle| bundle.tiles().get(ordinal))
            .is_some_and(terminal_semantics::module_analyses::MachineSummary::is_pure_scalar_tile)
        {
            continue;
        }
        let caller = &module.machines[ordinal];
        let mut rows = Vec::new();
        for operation in caller.operations() {
            // An affine value may carry a declared mathematical law without owning
            // any resource claim. That case still lowers for declaration checking.
            // Stage 06 independently requires evidence at each actual invocation.
            if !matches!(&operation.kind, terminal_psi::OperationKind::BoundaryCall { completion_receipts, .. } if !completion_receipts.is_empty())
                || !operation
                    .result
                    .as_structural()
                    .is_some_and(|result| !result.claims.is_empty())
            {
                continue;
            }
            rows.extend(
                terminal_semantics::content_transformations::boundary_calls::compositions(
                    module, caller, operation,
                )
                .map_err(|detail| Refusal {
                    reason: RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        caller.id,
                        Construct::Operation(operation.id),
                    ),
                    source_span: None,
                    detail: detail.into(),
                    obligation: None,
                })?,
            );
        }
        rows.sort_unstable();
        module.machines[ordinal]
            .content_partition_compositions
            .extend(rows);
    }
    Ok((carried_out, dirty))
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{BlockId, EdgeId, OperationId};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
        Terminator,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    #[test]
    fn claim_refusals_locate_the_walk_before_falling_back_to_its_declaration() {
        use crate::{SourceOrigin, Unpositioned};
        use source_text::{SourceId, SourceSpan, Span};
        use terminal_semantics::plain_affine::{Error, Site};

        let source = SourceId(2);
        let declared = SourceSpan::new(source, Span::new(1, 8));
        let branch = SourceSpan::new(source, Span::new(10, 15));
        let call = SourceSpan::new(source, Span::new(30, 34));
        let mut body = MachineSources::default();
        let edge = body.edges.push(SourceOrigin::Authored(branch).into());
        let operation = body.operations.push(SourceOrigin::Authored(call).into());
        let synthetic = body
            .edges
            .push(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent).into());
        let mut sources = terminal_check_tables::CheckingRows::default();
        let machine = sources.push(body);
        let mut names = terminal_check_tables::CheckingRows::default();
        names.push(MachineNames {
            declared: Some(declared),
            ..Default::default()
        });
        let origins = ClaimOrigins {
            sources: &sources,
            names: &names,
        };

        for (site, expected) in [
            (Some(Site::Edge(edge)), branch),
            (Some(Site::Operation(operation)), call),
            (Some(Site::Edge(synthetic)), declared),
            (None, declared),
        ] {
            let error = || Error::Unsupported {
                detail: "claim disagreement",
                site,
            };
            let refusal = preparation_error(machine, error(), Some(&origins));
            assert_eq!(refusal.source_span, Some(expected));
            // Module contracts use a diagnostic id which need not own the contract.
            assert_eq!(preparation_error(machine, error(), None).source_span, None);
        }
    }

    fn unit_machine(machine_id: u64, operations: Vec<Operation>) -> TerminalMachine {
        let mut block = Block::plain(
            id::<BlockId>(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id::<EdgeId>(1),
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations = operations.into();
        TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: id::<MachineId>(machine_id),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: id::<BlockId>(1),
            blocks: vec![block].into(),
            contract: MachineContract::empty(id(machine_id)),
        }
    }

    fn claiming_callers(callees: impl IntoIterator<Item = u64>) -> TerminalModule {
        use terminal_psi::{
            BoundaryParameterKind, StructuralAccess, StructuralArgument,
            StructuralParameterDeclaration, StructuralPlaceDeclaration,
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(structural_type(
            1,
            StructuralMultiplicity::Affine,
            true,
            false,
            true,
            StructuralTypeShape::Opaque,
        ));
        let call = |callee| {
            Operation::unsuspended(
                id::<OperationId>(1),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: id(callee),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: vec![StructuralArgument {
                        place: id(1),
                        path: Vec::new().into(),
                        access: StructuralAccess::Owned,
                    }]
                    .into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    crash_continuations: Vec::new().into(),
                },
            )
        };
        module.machines = callees
            .into_iter()
            .enumerate()
            .map(|(slot, callee)| unit_machine(slot as u64 + 1, vec![call(callee)]))
            .collect();
        for machine in &mut module.machines {
            machine
                .contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            machine
                .contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place: id(1),
                    position: 0,
                    structural_type: id(1),
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: id(1),
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            });
        }
        module
    }

    #[test]
    fn finished_storage_and_claims_match_across_worker_counts() {
        for count in [12, 330] {
            let run = |workers| {
                worker_budget::ExecutionBudget::with_workers(workers)
                    .unwrap()
                    .run(|| {
                        let mut program = crate::elaboration::lower_side_table_program(
                            &mut Default::default(),
                            &mut Default::default(),
                            Default::default(),
                        )
                        .unwrap();
                        program.module =
                            claiming_callers((1..=count).map(|owner| (owner + 1).min(count)));
                        for machine in &program.module.machines {
                            let mut sources = MachineSources::default();
                            let absent = || {
                                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
                            };
                            sources.operations.push(absent().into());
                            sources.edges.push(absent().into());
                            assert_eq!(program.sources.push(sources), machine.id);
                            program.tables.machines.push(Default::default());
                            program.names.push(Default::default());
                        }
                        crate::elaboration::finish_side_table_storage(
                            id(1),
                            &mut program,
                            Default::default(),
                        )
                        .unwrap();
                        for machine in &program.module.machines {
                            assert_eq!(
                                machine.blocks[0].operations[0].kind.claim_transfers().len(),
                                1
                            );
                        }
                        (
                            program.module,
                            format!("{:?}{:?}", program.tables, program.sources),
                        )
                    })
            };
            let serial = run(1);
            for workers in [4, 16] {
                assert_eq!(serial, run(workers));
            }
        }
    }

    #[test]
    fn layered_claims_and_plans_match_across_worker_counts() {
        use crate::lower::machine_order::{
            ApplyOutcome, MachineOrderPass, plan_then_apply_speculative_outcomes,
        };
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    // All callers share the last two machines. The leaf consumes its
                    // affine input through a self-call, just as in the cyclic test.
                    let middle = crate::PLAN_WAVE as u64 + 1;
                    let leaf = middle + 1;
                    let mut module = claiming_callers(
                        (1..=leaf).map(|owner| if owner < middle { middle } else { leaf }),
                    );
                    let parallel = workers > 1;
                    let analyses =
                        terminal_semantics::ModuleAnalyses::new_for_storage(&module, parallel)
                            .unwrap();
                    let mut applied = Vec::new();
                    let types = module.types.structural_types.clone();
                    let carried = analyses.into_reusable();
                    let (carried, dirty) = plan_then_apply_speculative_outcomes(
                        MachineOrderPass {
                            module: &mut module,
                            nominal_calls: &[],
                            parallel,
                            carried: Some(carried),
                            local_only_dirty: &[],
                            summary_changed_dirty: &[],
                            apply_local_is_cleanup_only: false,
                        },
                        |_, _| None,
                        |walks, machine| {
                            let callee = machine
                                .operations()
                                .next()
                                .unwrap()
                                .kind
                                .direct_callee()
                                .unwrap();
                            let ready = !walks.module().machines[callee.get() as usize - 1]
                                .contract
                                .entry_claims
                                .is_empty();
                            assert!(
                                ready || machine.id.get() == leaf,
                                "caller planned before its callee"
                            );
                            ([callee], ready)
                        },
                        |(reads, _)| Some(reads),
                        |machine, (_, ready)| {
                            assert!(ready || machine.id.get() == leaf);
                            applied.push(machine.id);
                            terminal_semantics::plain_affine::publish_contract_claims(
                                &mut machine.contract,
                                &types,
                            )
                            .unwrap();
                            Ok::<_, ()>(ApplyOutcome::AffectsCallers)
                        },
                    )
                    .unwrap();
                    publish(
                        id(1),
                        ClaimPublishInputs {
                            origins: ClaimOrigins {
                                sources: &Default::default(),
                                names: &Default::default(),
                            },
                            nominal_calls: &[],
                            finished_slots: &[],
                        },
                        &mut module,
                        carried,
                        dirty,
                        true,
                        &[],
                    )
                    .unwrap();
                    assert!(module.machines.iter().all(|machine| {
                        machine.blocks[0].operations[0].kind.claim_transfers().len() == 1
                    }));
                    (module, applied)
                })
        };
        let serial = run(1);
        assert_eq!(serial, run(4));
        assert_eq!(serial, run(16));
    }

    #[test]
    fn callers_receive_the_same_claims_before_and_after_the_callee() {
        let mut module = claiming_callers([2, 3, 1]);
        let run = |module: &mut TerminalModule| {
            publish(
                id(1),
                ClaimPublishInputs {
                    origins: ClaimOrigins {
                        sources: &terminal_check_tables::CheckingRows::default(),
                        names: &terminal_check_tables::CheckingRows::default(),
                    },
                    nominal_calls: &[],
                    finished_slots: &[],
                },
                module,
                None,
                crate::lower::machine_order::DirtySlots::default(),
                false,
                &[],
            )
            .unwrap();
        };
        let mut sequential = module.clone();
        run(&mut sequential);
        run(&mut module);
        assert_eq!(module, sequential);
        for machine in &module.machines {
            let transfers = machine.blocks[0].operations[0].kind.claim_transfers();
            assert_eq!(transfers.len(), 1);
            assert_eq!(transfers[0].claim, machine.contract.entry_claims[0].claim);
        }
        run(&mut module);
        assert_eq!(module, sequential);
    }

    fn structural_type(
        raw_id: u64,
        multiplicity: StructuralMultiplicity,
        no_code_affine_cleanup: bool,
        descriptor_cleanup: bool,
        owns_linear_claim: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: id(raw_id),
            identity: terminal_psi::TerminalIdentityIndex::default(),
            owns_linear_claim,
            multiplicity,
            no_code_affine_cleanup,
            descriptor_cleanup,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn shared_header_paths_match_independent_publication_and_refuse_the_first_bad_owner() {
        let mut module = TerminalModule::declarations();
        let types = [
            structural_type(
                9,
                StructuralMultiplicity::Linear,
                false,
                false,
                true,
                StructuralTypeShape::Opaque,
            ),
            structural_type(
                3,
                StructuralMultiplicity::Linear,
                false,
                false,
                false,
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: id(8),
                        identity: Default::default(),
                        field_type: StructuralFieldType::Structural(id(9)),
                        relevance: language_core::BindingRelevance::Relevant,
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        module.types.structural_types.extend(types);
        for owner in 1..=4 {
            let mut machine = unit_machine(owner, Vec::new());
            for (position, raw) in [3, 9, 3].into_iter().enumerate() {
                machine.contract.structural_parameters.push(
                    terminal_psi::StructuralParameterDeclaration {
                        place: id(position as u64 + 1),
                        position: position as u32,
                        structural_type: id(raw),
                        access: StructuralAccess::Owned,
                        multiplicity: StructuralMultiplicity::Linear,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    },
                );
            }
            module.machines.push(machine);
        }
        let mut expected = module.machines[0].contract.clone();
        terminal_semantics::plain_affine::publish_contract_claims(
            &mut expected,
            &module.types.structural_types,
        )
        .unwrap();
        assert_eq!(expected.entry_claims.len(), 3);
        let workers = worker_budget::ExecutionBudget::with_workers(3).unwrap();
        workers
            .run(|| publish_headers(id(1), &mut module, &[]))
            .unwrap();
        for machine in &module.machines {
            assert_eq!(machine.contract.entry_claims, expected.entry_claims);
        }
        for machine in &mut module.machines[1..] {
            machine.contract.structural_parameters[1].structural_type = id(99);
        }
        let refused = workers
            .run(|| publish_headers(id(1), &mut module, &[]))
            .unwrap_err();
        assert_eq!(
            refused.site,
            terminal_check_tables::RefusalSite::Machine(id(2), Construct::Machine)
        );
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn machine_needs_claim_walk_distinguishes_claim_free_from_claim_bearing_machines() {
        use semantic_vocabulary::StructuralFieldId;
        let plain_type = structural_type(
            1,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
            false,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        );
        let claimed_leaf = structural_type(
            2,
            StructuralMultiplicity::Linear,
            false,
            false,
            true,
            StructuralTypeShape::Opaque,
        );
        let wrapper = structural_type(
            3,
            StructuralMultiplicity::Linear,
            false,
            false,
            false,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: terminal_psi::TerminalIdentityIndex::default(),
                    inline_carrier: None,
                    id: id::<StructuralFieldId>(1),
                    identity: terminal_psi::TerminalIdentityIndex::default(),
                    field_type: StructuralFieldType::Structural(id(2)),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![plain_type, claimed_leaf, wrapper];
        let plain = unit_machine(1, Vec::new());
        let mut claiming = unit_machine(2, Vec::new());
        claiming
            .contract
            .entry_claims
            .push(terminal_psi::EntryClaim {
                claim: id(1),
                input: id(1),
                path: Vec::new().into(),
            });
        let call_claiming = Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::Call {
                callee: id(2),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        let caller = unit_machine(3, vec![call_claiming]);
        module.machines = vec![plain, claiming, caller];
        let analyses = terminal_semantics::ModuleAnalyses::new_for_storage(&module, false).unwrap();
        assert!(!analyses.tiles().get(0).unwrap().claims_work());
        assert!(analyses.tiles().get(1).unwrap().claims_work());
        assert!(analyses.tiles().get(2).unwrap().claims_work());
    }

    fn boundary_call(structural_arguments: Vec<terminal_psi::StructuralArgument>) -> Operation {
        Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: id(1),
                arguments: Vec::new().into(),
                structural_arguments: structural_arguments.into(),
                requirement_obligations: Vec::new().into(),
                completion_receipts: Vec::new().into(),
            },
        )
    }

    #[test]
    fn changed_boundary_receipts_invalidate_caller_summaries() {
        let mut module = TerminalModule::declarations();
        let call = boundary_call(vec![terminal_psi::StructuralArgument::whole(
            id(1),
            StructuralAccess::Owned,
        )]);
        module.machines = vec![unit_machine(1, Vec::new()), unit_machine(2, vec![call])];
        let mut plan = ClaimsPlan::default();
        plan.record_completion_receipts(
            semantic_vocabulary::InvocationSite::Operation(id(1)),
            vec![terminal_psi::CompletionReceipt {
                claim: id(1),
                argument_index: 0,
                path: Vec::new().into(),
            }],
        );
        let mut install = |plan| {
            install_claim_wave(
                &mut module,
                &ClaimOrigins {
                    sources: &terminal_check_tables::CheckingRows::default(),
                    names: &terminal_check_tables::CheckingRows::default(),
                },
                std::iter::once((1, Ok(plan))),
            )
            .unwrap()
        };
        let added = install(plan.clone());
        assert_eq!(added.summary_changed.as_ref(), &[1]);
        assert!(added.local_only.is_empty());
        assert!(install(plan).is_empty());
        let removed = install(ClaimsPlan::default());
        assert_eq!(removed.summary_changed.as_ref(), &[1]);
        assert!(removed.local_only.is_empty());
    }

    #[test]
    fn plain_boundary_without_receipts_skips_claims_and_duplicate_owners_fail() {
        let mut module = TerminalModule::declarations();
        module.machines = vec![unit_machine(1, vec![boundary_call(Vec::new())])];
        let analyses = terminal_semantics::ModuleAnalyses::new_for_storage(&module, false).unwrap();
        assert!(!analyses.tiles().get(0).unwrap().claims_work());
        module.machines.push(unit_machine(1, Vec::new()));
        assert!(terminal_semantics::ModuleAnalyses::new_for_storage(&module, false).is_err());
    }
}
