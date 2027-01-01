// Boundary declaration contracts and proof-application scope population over
// frontend-free `SourceOriginMap`.

use super::*;

pub(super) fn publish_boundary_declaration_contracts(
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    let diagnostic = MachineId::new(1).expect("entry machine id");
    let mut next_contract_id = module
        .execution
        .declaration_contracts
        .iter()
        .map(|contract| contract.id.get())
        .chain(
            module
                .machines
                .iter()
                .map(|machine| machine.contract.id.get()),
        )
        .max()
        .unwrap_or(0);
    let mut published_contracts = Vec::new();
    let mut published_envelopes = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        if boundary.content_guarantees.is_empty() {
            continue;
        }
        let Some(boundary_decl) = boundary.declaration.as_ref() else {
            continue;
        };
        if boundary_decl.source.contract == [0; 32] {
            continue;
        }
        next_contract_id += 1;
        let contract_id =
            semantic_vocabulary::ContractId::new(next_contract_id).expect("nonzero contract id");
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                secrecy: boundary.scalar_parameter_secrecy(index),
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                    secrecy: qualified_scalar.secrecy,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: (structural.qualifications.clone()).into(),
                        projected_qualifications: (structural.projected_qualifications.clone())
                            .into(),
                        reference_sources: terminal_psi::ThinList::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let mut contract = terminal_psi::MachineContract {
            id: contract_id,
            declaration: Some(boundary_decl.source.clone()),
            selected_application: Default::default(),
            parameters: scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary_decl.source.published_may_suspend,
            published_may_block: boundary_decl.source.published_may_block,
            closed_reach_application: Default::default(),
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        terminal_semantics::plain_affine::publish_contract_claims(
            &mut contract,
            &module.types.structural_types,
        )
        .map_err(|error| {
            let refusal = crate::lower::machine_order::WalkRefusal::new(&error);
            Unserved::Contract(refusal.detail).at_machine(diagnostic)
        })?;
        terminal_semantics::content_transformations::entry_claims::publish_declared_entry_contents(
            &module.types.structural_types,
            &module.types.structural_domains,
            &module.identities,
            &mut contract,
        )
        .map_err(|error| Unserved::Contract(error).at_machine(diagnostic))?;
        let invocations = module
            .execution
            .callables
            .boundary_envelope(boundary.id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = terminal_psi::TerminalDeclarationEnvelope {
            contract: contract_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: boundary.published_service_ceiling.clone(),
                invocations,
                suspends: boundary_decl.source.published_may_suspend,
                blocks: boundary_decl.source.published_may_block,
                termination: if boundary.unconditional_termination {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                },
            },
        };
        published_contracts.push(contract);
        published_envelopes.push(envelope);
    }
    module
        .execution
        .declaration_contracts
        .extend(published_contracts);
    module
        .execution
        .callables
        .declaration_envelopes
        .extend(published_envelopes);
    Ok(())
}

pub fn ensure_side_table_structural_scalar(
    structural_types: &mut Vec<terminal_psi::StructuralTypeDeclaration>,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    scalar: semantic_vocabulary::ScalarType,
    name: &str,
) -> semantic_vocabulary::StructuralTypeId {
    if let Some(existing) = structural_types
        .iter()
        .find(|row| row.shape == terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar))
    {
        return existing.id;
    }
    let next_id = semantic_vocabulary::StructuralTypeId::new((structural_types.len() as u64) + 1)
        .expect("nonzero structural type id");
    let identity = identities.intern(name);
    structural_types.push(terminal_psi::StructuralTypeDeclaration {
        declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id: next_id,
        identity,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar),
        scalar_restriction: None,
        requires: Vec::new(),
    });
    next_id
}

// Generated IDs are normally one-based. Keep sparse imported identities
// separate so a single large coordinate cannot determine the allocation.
struct ProofDeclarations {
    dense: Box<[Option<terminal_psi::ProofDeclarationId>]>,
    sparse: arena::FlatFnvMap<u64, terminal_psi::ProofDeclarationId>,
}

impl ProofDeclarations {
    fn new(count: usize) -> Self {
        Self {
            dense: vec![None; count + 1].into_boxed_slice(),
            sparse: arena::FlatFnvMap::new(),
        }
    }

    fn assign(&mut self, raw: u64, declaration: terminal_psi::ProofDeclarationId) {
        if raw < self.dense.len() as u64 {
            self.dense[raw as usize] = Some(declaration);
        } else {
            self.sparse.insert(raw, declaration);
        }
    }

    fn lookup(&self, raw: u64) -> Option<terminal_psi::ProofDeclarationId> {
        if raw < self.dense.len() as u64 {
            self.dense[raw as usize]
        } else {
            self.sparse.get(raw).copied()
        }
    }
}

fn locally_terminates(machine: &terminal_psi::TerminalMachine) -> bool {
    let blocks = &machine.blocks;
    if blocks.len() == 1 {
        return blocks[0].id == machine.entry
            && blocks[0]
                .terminator
                .successor_target_iter()
                .next()
                .is_none();
    }
    // In dense forward order, every block after entry must have an
    // incoming edge. This also proves reachability without a graph walk.
    if blocks
        .first()
        .is_some_and(|block| block.id == machine.entry)
    {
        let mut reached = vec![false; blocks.len()];
        reached[0] = true;
        let forward = blocks.iter().enumerate().all(|(position, block)| {
            reached[position]
                && block.id.get().checked_sub(machine.entry.get()) == Some(position as u64)
                && block.terminator.successor_target_iter().all(|target| {
                    let Some(offset) = target.get().checked_sub(machine.entry.get()) else {
                        return false;
                    };
                    if offset <= position as u64 || offset >= blocks.len() as u64 {
                        return false;
                    }
                    reached[offset as usize] = true;
                    true
                })
        });
        if forward {
            return true;
        }
    }
    terminal_semantics::control_graph::control_cycle_members(machine)
        .is_ok_and(|cycles| cycles.is_empty())
}

/// Publish the checked callable associations needed by native roots, including
/// exported machines in a library that has no program entry contract.
pub fn populate_side_table_proof_scope(
    elaboration: &mut Elaboration,
    policy_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    origins: Option<(&SideTableLoweredRoots, &SourceOriginMap)>,
) {
    use proof_applications::{ProofApplicationCall, ProofApplicationMachine, ProofCallMachine};
    use semantic_vocabulary::compiler_evaluation::{
        CompilerEvaluationDeclaration, CompilerEvaluationEffects,
    };
    use terminal_psi::{
        ProofApplicationScope, ProofCallableAssociation, ProofCallableHeader, ProofDeclarationId,
        ProofScopeDeclaration, TargetMachineCallable, TerminalAffineCleanupAction, Terminator,
    };

    if elaboration.module.scalars.scalar_applications.proof_scope
        != ProofApplicationScope::default()
    {
        return;
    }

    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    let source_custody = |source| {
        let Some((_, sources)) = origins else {
            return policy_custody;
        };
        let Some(file) = sources.get(source) else {
            return DeclarationCustody::Missing;
        };
        file.origin.custody(file.package_identity, policy_custody)
    };
    let mut scope = ProofApplicationScope::default();
    use worker_budget::prelude::*;
    // Reserve declaration numbers before scanning edges, including forward calls.
    let machines = &elaboration.module.machines;
    let boundaries = &elaboration.module.interfaces.boundary_machines;
    let mut machine_index = ProofDeclarations::new(machines.len());
    let mut boundary_index = ProofDeclarations::new(boundaries.len());
    let mut declarations = Vec::with_capacity(machines.len());
    let mut next = 0u32;
    for machine in machines {
        if let Some(saved) = &machine.declaration {
            let Some(number) = next.checked_add(1) else {
                return;
            };
            next = number;
            let id = ProofDeclarationId(number);
            machine_index.assign(machine.id.get(), id);
            declarations.push((machine, saved, id));
        }
    }
    for boundary in boundaries {
        if boundary.declaration.is_some() {
            let Some(number) = next.checked_add(1) else {
                return;
            };
            next = number;
            boundary_index.assign(boundary.id.get(), ProofDeclarationId(number));
        }
    }
    let declaration_for = |machine: MachineId| machine_index.lookup(machine.get());
    let boundary_declaration_for =
        |boundary: semantic_vocabulary::BoundaryMachineId| boundary_index.lookup(boundary.get());
    // Amortize edge storage across neighboring machines. Each chunk owns
    // two flat streams and records how much of each stream belongs to a row.
    let chunks: Vec<_> = declarations
        .par_chunks(16)
        .map(|chunk| {
            let mut rows = Vec::with_capacity(chunk.len());
            let mut calls = Vec::new();
            let mut cleanup = Vec::new();
            for &(machine, saved, id) in chunk {
                let call_start = calls.len();
                let cleanup_start = cleanup.len();
                let local_terminates = locally_terminates(machine);
                let name = elaboration
                    .module
                    .identities
                    .text(saved.callable)
                    .unwrap_or("side_table_machine");
                let custody = origins
                    .and_then(|(roots, _)| *roots.machine_sources.get(machine.id)?)
                    .map_or(policy_custody, source_custody);
                let evaluation = Ok(CompilerEvaluationDeclaration {
                    name: name.into(),
                    custody,
                    effects: CompilerEvaluationEffects {
                        services: Vec::new(),
                        may_suspend: saved.published_may_suspend,
                        may_block: saved.published_may_block,
                    },
                    local_terminates,
                    entry_requires: !machine.contract.requires.is_empty()
                        || !machine.contract.source_checked_requires.is_empty(),
                    linear_carrier: None,
                    invocation_refusal: None,
                    selections: Ok(Vec::new()),
                });
                let header = ProofCallableHeader {
                    declaration: id,
                    callable: Ok(saved.callable),
                    package: custody.package_identity(),
                    product_eligible: true,
                    supplies_checked_body: false,
                    type_parameter_count: 0,
                    compiler_evaluation: evaluation,
                    synchronous_invocations: Ok(Vec::new()),
                };
                for block in &machine.blocks {
                    for operation in &block.operations {
                        if let Some(callee) = operation.kind.direct_callee()
                            && let Some(callee_decl) = declaration_for(callee)
                        {
                            calls.push(ProofApplicationCall {
                                callee: callee_decl,
                                ..ProofApplicationCall::default()
                            });
                        } else if let Some(terminal_psi::ExternalReach::Boundary(boundary_id)) =
                            operation.kind.external_reach()
                            && let Some(callee_decl) = boundary_declaration_for(boundary_id)
                        {
                            calls.push(ProofApplicationCall {
                                callee: callee_decl,
                                ..ProofApplicationCall::default()
                            });
                        }
                    }
                    if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator
                        && let Some(callee_decl) = declaration_for(*callee)
                    {
                        calls.push(ProofApplicationCall {
                            callee: callee_decl,
                            ..ProofApplicationCall::default()
                        });
                    }
                    for (_, actions) in block.terminator.cleanup_rosters() {
                        for action in actions {
                            if let TerminalAffineCleanupAction::InvokeOwned(action) = action
                                && let Some(target_decl) = declaration_for(action.cleanup_machine)
                            {
                                cleanup.push(target_decl);
                            }
                        }
                    }
                }
                rows.push((
                    ProofScopeDeclaration::Callable(saved.clone()),
                    header,
                    calls.len() - call_start,
                    cleanup.len() - cleanup_start,
                ));
            }
            (rows, calls, cleanup)
        })
        .collect();
    // Commit ordered streams independently of completion order. Headers
    // precede boundary headers, but associations use the opposite order.
    for (rows, calls, cleanup) in chunks {
        let mut calls = calls.into_iter();
        let mut cleanup = cleanup.into_iter();
        for (declaration, header, call_count, cleanup_count) in rows {
            let id = header.declaration;
            scope.declarations.insert(declaration);
            scope.callable_headers.insert(header);
            scope.plan.machines.insert(ProofApplicationMachine {
                machine: id,
                product_selected: true,
                ..ProofApplicationMachine::default()
            });
            let calls = scope
                .calls
                .calls
                .insert_many(calls.by_ref().take(call_count));
            let cleanup = scope
                .calls
                .cleanup
                .insert_many(cleanup.by_ref().take(cleanup_count));
            scope.calls.insert_machine(ProofCallMachine {
                machine: id,
                calls,
                cleanup,
            });
        }
    }
    for boundary in &elaboration.module.interfaces.boundary_machines {
        let Some(saved) = boundary.declaration.as_ref() else {
            continue;
        };
        let Some(id) = u32::try_from(scope.declarations.len())
            .ok()
            .and_then(|count| count.checked_add(1))
            .map(ProofDeclarationId)
        else {
            return;
        };
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(saved.source.clone()));
        let base_name = elaboration
            .module
            .identities
            .text(saved.source.callable)
            .unwrap_or("side_table_boundary");
        let name = origins
            .and_then(|(roots, sources)| {
                let source = roots.boundary_source(boundary.id)?;
                let file = sources.get(source)?;
                let file_name = file.file_name.as_deref()?;
                Some(std::sync::Arc::from(format!("{file_name}::{base_name}")))
            })
            .unwrap_or_else(|| std::sync::Arc::from(base_name));
        let boundary_custody = origins
            .and_then(|(roots, _)| roots.boundary_source(boundary.id))
            .map_or(policy_custody, source_custody);
        let evaluation = Ok(CompilerEvaluationDeclaration {
            name,
            custody: boundary_custody,
            effects: CompilerEvaluationEffects {
                services: Vec::new(),
                may_suspend: saved.source.published_may_suspend,
                may_block: saved.source.published_may_block,
            },
            local_terminates: boundary.unconditional_termination,
            entry_requires: !boundary.scalar_requires.is_empty(),
            linear_carrier: None,
            invocation_refusal: None,
            selections: Ok(Vec::new()),
        });
        scope.callable_headers.insert(ProofCallableHeader {
            declaration: id,
            callable: Ok(saved.source.callable),
            package: boundary_custody.package_identity(),
            product_eligible: true,
            supplies_checked_body: false,
            type_parameter_count: 0,
            compiler_evaluation: evaluation,
            synchronous_invocations: Ok(Vec::new()),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Boundary(boundary.id),
        });
    }
    for &(machine, _, id) in &declarations {
        let machine_id = machine.id;
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Machine(machine_id),
        });
    }
    scope.calls.index_machines();
    scope.plan.declarations = scope
        .plan
        .symbols
        .insert_many(declarations.iter().map(|(_, _, declaration)| *declaration));
    scope.plan.obligation_owners = scope
        .plan
        .symbols
        .insert_many(declarations.iter().filter_map(|(machine, _, declaration)| {
            elaboration
                .tables
                .machines
                .get(machine.id)
                .filter(|table| !table.obligations.is_empty())
                .map(|_| *declaration)
        }));
    scope.plan.has_obligations = !scope.plan.obligation_owners.is_empty();
    elaboration.module.scalars.scalar_applications.proof_scope = scope;
}
