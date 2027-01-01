// Entry contracts, proof-scope population, and boundary declaration contracts for side-table lowering.

use super::*;

pub(in crate::side_table_lowering) fn publish_boundary_declaration_contracts(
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
                secrecy: semantic_vocabulary::ScalarSecrecy::Public,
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
                    secrecy: semantic_vocabulary::ScalarSecrecy::Public,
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

pub(in crate::side_table_lowering) fn ensure_side_table_structural_scalar(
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

pub(in crate::side_table_lowering) fn collect_record_declaration_identities(
    context: &context::SideTableContext<'_>,
) -> Vec<RecordDeclarationIdentity> {
    let Some(sources) = context.sources else {
        return Vec::new();
    };
    let mut rows = Vec::new();
    for (record_id, record) in context.records.iter() {
        let layout = context
            .layout_storage_records
            .iter()
            .find(|layout| layout.record_id == record_id);
        if layout.is_none()
            && matches!(
                record.declaration_identity,
                crate::body::RecordIdentity::Named(_)
            )
        {
            continue;
        }
        let schema_id = layout.map_or(record_id, |layout| layout.schema_record_id);
        let Some(metadata) = context.record_metadata_for(schema_id) else {
            continue;
        };
        let Some(owner) = metadata.owner else {
            continue;
        };
        let Some(item_handle) = context.item_for_symbol(owner.raw()) else {
            continue;
        };
        let syntax_trees::item::Item::Data(data) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let source_id = data.name.source_span().source_id;
        let name = data.name.as_str(context.syntax);
        if !sources.source_is_selected(source_id) {
            continue;
        }
        let (declaration, field_names) = if layout.is_none()
            && sources.bundled_core_file(source_id).is_some()
        {
            (
                format!("toolchain::{name}"),
                metadata
                    .field_names
                    .iter()
                    .map(|field| format!("toolchain::{name}::{field}"))
                    .collect(),
            )
        } else {
            let Ok((file, path)) =
                declaration_identities::source_path(sources, data.name.source_span(), name)
            else {
                continue;
            };
            let Ok(owner) = declaration_identities::declaration_identity(file, &path) else {
                continue;
            };
            let Ok(fields) = metadata
                .field_names
                .iter()
                .map(|field| {
                    declaration_identities::declaration_identity(file, &format!("{path}::{field}"))
                })
                .collect::<Result<Vec<_>, _>>()
            else {
                continue;
            };
            (owner, fields)
        };
        rows.push(RecordDeclarationIdentity {
            record_id,
            declaration: std::sync::Arc::from(declaration),
            field_names: field_names.into_iter().map(std::sync::Arc::from).collect(),
            case_names: std::sync::Arc::from(metadata.case_names.as_slice()),
            case_field_names: metadata.case_field_names.clone(),
        });
    }
    rows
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
    origins: Option<(
        &SideTableLoweredRoots,
        &source_symbol_table::source_inputs::SourceMap,
    )>,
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
    use source_admission::SourceOrigin;
    let source_custody = |source| {
        let Some((_, sources)) = origins else {
            return policy_custody;
        };
        let Some(file) = sources.get(source) else {
            return DeclarationCustody::Missing;
        };
        match file.origin {
            SourceOrigin::ToolchainContract => DeclarationCustody::ToolchainContract,
            SourceOrigin::Toolchain | SourceOrigin::ToolchainLibrary => {
                DeclarationCustody::Toolchain
            }
            SourceOrigin::User => file
                .package_identity
                .map_or(policy_custody, DeclarationCustody::Package),
        }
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
                let file_name = file.path.file_name()?.to_str()?;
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

pub(in crate::side_table_lowering) fn arrival_integer(
    type_id: typed_trees::side_table::TypeId,
    address: IntegerType,
) -> Option<IntegerType> {
    use semantic_vocabulary::IntegerSign;
    use typed_trees::side_table::TypeId;
    match type_id {
        TypeId::ADDRESS => Some(address),
        TypeId::I32 => IntegerType::new(IntegerSign::Signed, 32).ok(),
        TypeId::I64 => IntegerType::new(IntegerSign::Signed, 64).ok(),
        TypeId::U32 => IntegerType::new(IntegerSign::Unsigned, 32).ok(),
        TypeId::U64 => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
        _ => None,
    }
}

// An omitted result is the canonical Unit type. An explicitly empty
// type identity is malformed and must be rejected by the encoder.
pub(in crate::side_table_lowering) fn declared_service_signature(
    parameters: &[&str],
    result: Option<&str>,
) -> Result<[u8; 32], &'static str> {
    service_surface::declared_type_signature(parameters.iter().copied(), result.unwrap_or("unit"))
}

/// Attach canonical [`terminal_psi::TerminalProgramEntryContract`], matching
/// [`terminal_psi::TerminalServiceSchema`], [`terminal_psi::CallingAbiDeclaration`],
/// [`terminal_psi::CallingPolicyRequest`], and proof-scope rows to a side-table
/// [`Elaboration`] for each bound target deployment.
pub fn attach_side_table_program_entry_contracts(
    elaboration: &mut Elaboration,
    entries: &[SideTableEntryContractInput<'_>],
    address_type: IntegerType,
) -> Result<(), &'static str> {
    let Some(terminal_psi::TargetMachineCallable::Machine(entry_machine)) =
        elaboration.module.entry
    else {
        return Ok(());
    };
    if entries.is_empty()
        || !elaboration
            .module
            .interfaces
            .program_entry_contracts
            .is_empty()
    {
        return Ok(());
    }

    let first_custody = entries[0].custody;
    let has_any_policy = entries.iter().any(|entry| entry.policy_machine.is_some());
    if has_any_policy {
        populate_side_table_proof_scope(elaboration, first_custody, None);
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut seen_targets: Vec<&str> = Vec::new();
    for entry in entries {
        if entry.boundary_schema.is_empty() || entry.physical_source_digest == [0; 32] {
            return Err("program entry lost its boundary schema or physical source digest");
        }
        if seen_targets.contains(&entry.target_name) {
            continue;
        }
        // The service surface and calling storage describe the same arrivals.
        // A shared physical/semantic requirement has only one declaration.
        let is_linux_cli =
            entry.entry_schema == semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication;
        let existing_cli_type = is_linux_cli
            .then(|| {
                elaboration
                    .module
                    .types
                    .structural_types
                    .iter()
                    .find_map(|decl| {
                        let terminal_psi::StructuralTypeShape::ElementView {
                            element,
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        } = decl.shape
                        else {
                            return None;
                        };
                        let elem = terminal_psi::find_structural_type(
                            &elaboration.module.types.structural_types,
                            element,
                        )?;
                        if elem.shape.is_shared_readable_byte_view() {
                            let text = identities.text(decl.identity)?.to_owned();
                            Some((decl.id, text))
                        } else {
                            None
                        }
                    })
            })
            .flatten();
        let cli_arg_type = is_linux_cli.then(|| {
            existing_cli_type
                .as_ref()
                .map(|(_, text)| text.clone())
                .unwrap_or_else(|| "@[@[u8]]".to_owned())
        });
        let target_entry_id = entry.entry_machine.unwrap_or(entry_machine);
        let is_direct_physical =
            entry.physical_arrival_requirement == Some(entry.semantic_arrival_requirement);
        let target_entry_pos = elaboration.module.machine_position(target_entry_id);
        let visible_entry_signature = target_entry_pos.and_then(|position| {
            let machine = &elaboration.module.machines[position];
            if !is_direct_physical
                && (machine.structural_parameters.is_empty() || !machine.parameters.is_empty())
            {
                return None;
            }
            let checked = machine.declaration.as_ref()?;
            if checked.parameter_types.len() != machine.parameter_order.len() {
                return None;
            }
            let param_names: Option<Vec<String>> = checked
                .parameter_types
                .iter()
                .map(|&ty| identities.text(ty).map(str::to_owned))
                .collect();
            let param_names = param_names?;
            let result_name = match machine.result {
                terminal_psi::TerminalMachineResult::Unit => None,
                _ => Some(identities.text(checked.result_type)?.to_owned()),
            };
            let mut scalar_storage = |scalar| {
                ensure_side_table_structural_scalar(
                    &mut elaboration.module.types.structural_types,
                    &mut identities,
                    scalar,
                    &contracts::format_scalar_carrier_name(scalar),
                )
            };
            let mut scalars = machine.parameters.iter();
            let mut records = machine.structural_parameters.iter();
            let mut abi_params = Vec::with_capacity(machine.parameter_order.len());
            for kind in &machine.parameter_order {
                abi_params.push(match kind {
                    terminal_psi::BoundaryParameterKind::Scalar => (
                        scalar_storage(scalars.next()?.scalar_type),
                        terminal_psi::StructuralAccess::Owned,
                    ),
                    terminal_psi::BoundaryParameterKind::Structural => {
                        let parameter = records.next()?;
                        (parameter.structural_type, parameter.access)
                    }
                });
            }
            if scalars.next().is_some() || records.next().is_some() {
                return None;
            }
            let abi_result = match &machine.result {
                terminal_psi::TerminalMachineResult::Structural(value) => {
                    Some(value.structural_type)
                }
                terminal_psi::TerminalMachineResult::Scalar(value) => {
                    Some(scalar_storage(value.scalar_type))
                }
                terminal_psi::TerminalMachineResult::Unit => None,
            };
            Some((param_names, result_name, abi_params, abi_result))
        });
        let (semantic_param_names, semantic_result_name, semantic_abi_override): (
            Vec<String>,
            Option<String>,
            Option<(
                Vec<(
                    semantic_vocabulary::StructuralTypeId,
                    terminal_psi::StructuralAccess,
                )>,
                Option<semantic_vocabulary::StructuralTypeId>,
            )>,
        ) = if is_direct_physical {
            if let Some((param_names, result_name, abi_params, abi_result)) =
                visible_entry_signature
                    .as_ref()
                    .filter(|(params, _, _, _)| params.len() == entry.physical_parameters.len())
            {
                (
                    param_names.clone(),
                    result_name.clone(),
                    Some((abi_params.clone(), *abi_result)),
                )
            } else {
                (
                    entry
                        .physical_parameters
                        .iter()
                        .map(|param| param.name.clone())
                        .collect(),
                    entry.physical_result.map(|result| result.name.clone()),
                    None,
                )
            }
        } else if is_linux_cli {
            (vec![cli_arg_type.clone().unwrap_or_default()], None, None)
        } else if entry.entry_schema == semantic_vocabulary::ProgramEntrySchema::HostedApplication {
            (Vec::new(), None, Some((Vec::new(), None)))
        } else if let Some((param_names, result_name, abi_params, abi_result)) =
            visible_entry_signature
                .as_ref()
                .filter(|(params, result, _, _)| params.len() == 2 && result.is_none())
        {
            (
                param_names.clone(),
                result_name.clone(),
                Some((abi_params.clone(), *abi_result)),
            )
        } else {
            (Vec::new(), None, None)
        };
        fn physical_type(param: &PhysicalEntryType) -> (&str, Option<PhysicalArrivalStorage>) {
            (param.name.as_str(), Some(param.storage))
        }
        let physical_params: Vec<_> = entry
            .physical_parameters
            .iter()
            .map(physical_type)
            .collect();
        let semantic_params: Vec<_> = semantic_param_names
            .iter()
            .map(|name| (name.as_str(), None))
            .collect();
        let arrivals = std::iter::once((
            entry.semantic_arrival_requirement,
            semantic_params.as_slice(),
            semantic_result_name.as_deref().map(|name| (name, None)),
        ))
        .chain(
            entry
                .physical_arrival_requirement
                .filter(|&name| name != entry.semantic_arrival_requirement)
                .map(|name| {
                    (
                        name,
                        physical_params.as_slice(),
                        entry.physical_result.map(physical_type),
                    )
                }),
        );
        let declaration_id = identities.intern(&entry.schema_identity());
        let application_id = identities.intern(entry.boundary_schema);
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == declaration_id && row.application == application_id)
        {
            let owner_package = entry.custody.package_identity();
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(entry.boundary_schema);
            surface.trait_name = trait_name;
            surface.trait_package_identity = owner_package;
            for (requirement, params, result) in arrivals.clone() {
                let semantic_vocabulary::RequirementName {
                    owner,
                    method: name,
                } = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?;
                let req_id = surface.identities.intern(requirement);
                if surface
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == req_id)
                {
                    continue;
                }
                let format_surface_type =
                    |(raw, storage): (&str, Option<PhysicalArrivalStorage>)| {
                        if !raw.is_empty()
                            && matches!(
                                storage,
                                Some(PhysicalArrivalStorage::Scalar(ty))
                                    if arrival_integer(ty, address_type).is_some()
                            )
                        {
                            format!("named(name({raw}))")
                        } else {
                            raw.to_owned()
                        }
                    };
                let formatted_params: Vec<String> =
                    params.iter().copied().map(format_surface_type).collect();
                let formatted_result = result.map(format_surface_type);
                let parameter_type_identities: Vec<_> = formatted_params
                    .iter()
                    .map(|param| surface.identities.intern(param))
                    .collect();
                let param_refs: Vec<&str> = formatted_params.iter().map(String::as_str).collect();
                let declared_type_signature =
                    declared_service_signature(&param_refs, formatted_result.as_deref())?;
                let result_type_identity = formatted_result
                    .as_deref()
                    .map(|name| surface.identities.intern(name))
                    .unwrap_or_default();
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.into(),
                    requirement_owner: owner.into(),
                    requirement_identity: req_id,
                    parameter_count: params.len(),
                    has_result: result.is_some(),
                    parameter_type_identities,
                    result_type_identity,
                    declared_type_signature,
                    entry_claims: Vec::new(),
                    ..Default::default()
                });
            }
            let surface = native_services::complete_receiver(surface)?;
            elaboration.module.interfaces.service_schemas.push(
                terminal_psi::TerminalServiceSchema {
                    declaration: declaration_id,
                    application: application_id,
                    surface: std::sync::Arc::new(surface),
                },
            );
        }

        if let Some(policy_machine) = entry.policy_machine
            && let Some(policy_decl_id) = elaboration
                .module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(policy_machine))
        {
            let mut signature_ids = Vec::new();
            for (requirement, names, result) in arrivals {
                let declaring_owner = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?
                    .owner;
                let id = semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: requirement.into(),
                    declaring_application: declaring_owner.into(),
                    operands: Vec::new(),
                }
                .id();
                signature_ids.push(id);
                if elaboration
                    .module
                    .interfaces
                    .calling_abi_signatures
                    .iter()
                    .any(|row| row.id == id)
                {
                    continue;
                }
                let declaring_application_id = identities.intern(declaring_owner);
                let req_id_for_abi = identities.intern(requirement);
                let matching_boundaries: Vec<_> = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter(|row| row.identity == req_id_for_abi)
                    .map(|row| row.id)
                    .collect();
                let physical_boundary_abi =
                    if Some(requirement) == entry.physical_arrival_requirement {
                        matching_boundaries
                            .first()
                            .and_then(|&bid| {
                                terminal_psi::find_boundary_machine(
                                    &elaboration.module.interfaces.boundary_machines,
                                    bid,
                                )
                            })
                            .cloned()
                    } else {
                        None
                    };
                let (parameters, result, formals) = if requirement
                    == entry.semantic_arrival_requirement
                    && let Some((ref abi_params, abi_result)) = semantic_abi_override
                {
                    let parameters = abi_params
                        .iter()
                        .map(
                            |&(structural_type, access)| terminal_psi::CallingAbiParameter {
                                structural_type,
                                callback_backing: Some(structural_type),
                                access,
                            },
                        )
                        .collect();
                    let formals = (0..abi_params.len())
                        .map(|ordinal| terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        })
                        .collect();
                    (parameters, abi_result, formals)
                } else if let Some(ref boundary_abi) = physical_boundary_abi {
                    let mut intern_scalar_type = |scalar: semantic_vocabulary::ScalarType| {
                        let name = contracts::format_scalar_carrier_name(scalar);
                        ensure_side_table_structural_scalar(
                            &mut elaboration.module.types.structural_types,
                            &mut identities,
                            scalar,
                            &name,
                        )
                    };
                    let mut scalar_idx = 0usize;
                    let mut struct_idx = 0usize;
                    let mut parameters = Vec::with_capacity(boundary_abi.parameter_order.len());
                    let mut formals = Vec::with_capacity(boundary_abi.parameter_order.len());
                    for (ordinal, kind) in boundary_abi.parameter_order.iter().enumerate() {
                        let (structural_type, access) = match kind {
                            terminal_psi::BoundaryParameterKind::Scalar => {
                                let scalar = boundary_abi.scalar_parameters[scalar_idx];
                                scalar_idx += 1;
                                (
                                    intern_scalar_type(scalar),
                                    terminal_psi::StructuralAccess::Owned,
                                )
                            }
                            terminal_psi::BoundaryParameterKind::Structural => {
                                let param = &boundary_abi.structural_parameters[struct_idx];
                                struct_idx += 1;
                                (param.structural_type, param.access)
                            }
                        };
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        });
                    }
                    let result = match &boundary_abi.result {
                        terminal_psi::BoundaryMachineResult::Unit => None,
                        terminal_psi::BoundaryMachineResult::Scalar(scalar_result) => {
                            Some(intern_scalar_type(scalar_result.scalar_type))
                        }
                        terminal_psi::BoundaryMachineResult::Structural(structural_result) => {
                            Some(structural_result.structural_type)
                        }
                    };
                    (parameters, result, formals)
                } else {
                    if is_direct_physical {
                        return Err("direct program arrival has no typed machine signature");
                    }
                    let mut storage_type_with_access =
                        |(name, storage): (&str, Option<PhysicalArrivalStorage>)|
                         -> Result<_, &'static str> {
                            if let Some(storage) = storage {
                                let (integer, access) = match storage {
                                    PhysicalArrivalStorage::Scalar(ty)
                                    | PhysicalArrivalStorage::TransparentScalar(ty) => (
                                        arrival_integer(ty, address_type).ok_or(
                                            "physical arrival has no supported scalar storage",
                                        )?,
                                        terminal_psi::StructuralAccess::Owned,
                                    ),
                                    PhysicalArrivalStorage::ThinReference(access) => {
                                        (address_type, access)
                                    }
                                    PhysicalArrivalStorage::Unsupported => {
                                        return Err(
                                            "physical arrival has no supported scalar storage",
                                        );
                                    }
                                };
                                let storage = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    semantic_vocabulary::ScalarType::Integer(integer),
                                    name,
                                );
                                return Ok((storage, access));
                            }
                            if !is_linux_cli {
                                return Err("semantic arrival has no typed storage");
                            }
                            use semantic_vocabulary::{IntegerSign, ScalarType};
                            let storage = if let Some((existing_id, _)) = existing_cli_type {
                                existing_id
                            } else {
                                let byte_ty = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    ScalarType::Integer(
                                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                                    ),
                                    "u8",
                                );
                                let inner_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: inner_id,
                                        identity: identities.intern("@[u8]"),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: byte_ty,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                let outer_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: outer_id,
                                        identity: identities.intern(name),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: inner_id,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                outer_id
                            };
                            Ok((storage, terminal_psi::StructuralAccess::SharedBorrow))
                        };
                    let result = result
                        .map(&mut storage_type_with_access)
                        .transpose()?
                        .map(|(storage, _)| storage);
                    let mut parameters = Vec::with_capacity(names.len());
                    let mut formals = Vec::with_capacity(names.len());
                    for (ordinal, &name) in names.iter().enumerate() {
                        let (structural_type, access) = storage_type_with_access(name)?;
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new(
                                (ordinal as u64) + 1,
                            )
                            .expect("nonzero param"),
                            native_ordinal: ordinal as u32,
                        });
                    }
                    (parameters, result, formals)
                };
                for matched_boundary in matching_boundaries {
                    if !elaboration
                        .module
                        .interfaces
                        .calling_signatures
                        .iter()
                        .any(|row| row.boundary == matched_boundary)
                    {
                        elaboration.module.interfaces.calling_signatures.push(
                            terminal_psi::CallingSignatureDeclaration {
                                boundary: matched_boundary,
                                application: Ok(id),
                            },
                        );
                    }
                }
                elaboration
                    .module
                    .interfaces
                    .calling_signatures
                    .sort_unstable_by_key(|row| row.boundary);
                elaboration.module.interfaces.calling_abi_signatures.push(
                    terminal_psi::CallingAbiDeclaration {
                        id,
                        requirement_identity: req_id_for_abi,
                        declaring_application: declaring_application_id,
                        operands: Vec::new(),
                        formals: Vec::new(),
                        default_eligible: true,
                        physical_owner: Ok(
                            semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                        ),
                        storage: Ok(terminal_psi::CallingAbiStorage {
                            parameters,
                            result,
                            telescope: terminal_psi::CallingSignatureTelescope {
                                parameters: formals,
                                binders: Vec::new(),
                                direct_callbacks: Vec::new(),
                            },
                        }),
                    },
                );
            }

            elaboration
                .module
                .interfaces
                .calling_abi_signatures
                .sort_unstable_by_key(|row| row.id);
            elaboration.calling_policy_requests.push(
                terminal_check_tables::program::LoweredCallingPolicyRequest {
                    origin: entry.calling_origin.clone(),
                    request: terminal_psi::CallingPolicyRequest {
                        declaration: Ok(declaration_id),
                        display_name: entry.boundary_schema.into(),
                        instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                            declaring_application: application_id,
                            policy_declaration: Ok(policy_decl_id),
                            policy: Ok(terminal_psi::TargetMachineCallable::Machine(
                                policy_machine,
                            )),
                            signatures: Ok(signature_ids),
                        }]),
                    },
                },
            );
        }

        elaboration.module.interfaces.program_entry_contracts.push(
            terminal_psi::TerminalProgramEntryContract {
                target: entry.target_name.into(),
                entry: entry.entry_machine.unwrap_or(entry_machine),
                schema_declaration: declaration_id,
                schema_application: application_id,
                physical_source_digest: entry.physical_source_digest,
            },
        );
        seen_targets.push(entry.target_name);
    }
    elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .sort_unstable_by_key(|row| row.id);
    elaboration.module.identities = identities.build();
    Ok(())
}

/// Builds Stage 06 [`terminal_check_tables::compilation::CallableArrivalWitness`]
/// checks for every bound program entry whose lowered machine carries entry
/// `requires` clauses. Each witness constructs a minimal arrival caller that
/// invokes the bound entry with no extra premises so Stage 06 discharges its
/// `CallRequirement` obligations through the ordinary kernel.
pub fn build_side_table_entry_arrival_witnesses(
    elaboration: &Elaboration,
    entries: &[(String, MachineId, source_admission::RetainedDeclaration)],
) -> Vec<Checked<terminal_check_tables::compilation::CallableArrivalWitness>> {
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId};
    use terminal_check_tables::compilation::CallableArrivalWitness;
    use terminal_check_tables::edges::{Actual, Callee, Destination, EdgeRow, InvocationRow};
    use terminal_check_tables::names::MachineNames;
    use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
    use terminal_check_tables::program::{MachineSources, SourceOrigin, Unpositioned};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};
    use terminal_check_tables::{MachineTables, ProgramPoint};

    let mut witnesses = Vec::new();
    let mut seen_callees: Vec<MachineId> = Vec::new();
    for (slot, callee_id, retained) in entries {
        if seen_callees.contains(callee_id) {
            continue;
        }
        let Some(callee_machine) = elaboration.module.machine(*callee_id) else {
            continue;
        };
        let clause_count = callee_machine.contract.requires.len();
        if clause_count == 0 {
            continue;
        }
        if !callee_machine.contract.structural_parameters.is_empty()
            || !callee_machine.contract.erased_scalar_formals.is_empty()
            || !callee_machine.contract.erased_proof_formals.is_empty()
            || matches!(
                callee_machine.contract.result,
                terminal_psi::TerminalMachineResult::Structural(_)
            )
        {
            continue;
        }
        seen_callees.push(*callee_id);

        let mut witness_elab = elaboration.clone();
        let old_count = witness_elab.module.machines.len();
        let Some(caller_id) = MachineId::new((old_count + 1) as u64) else {
            continue;
        };
        for machine_index in 1..=old_count {
            if let Some(id) = MachineId::new(machine_index as u64)
                && !witness_elab.requirements.contains(&id)
            {
                witness_elab.requirements.push(id);
            }
        }

        let block_id = BlockId::new(1).expect("nonzero block id");
        let op_id = OperationId::new(1).expect("nonzero operation id");
        let edge_id = EdgeId::new(1).expect("nonzero edge id");
        let mut caller_tables = MachineTables::default();
        let mut formal_decls = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut argument_values = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut actuals = Vec::with_capacity(callee_machine.contract.parameters.len());
        for (position, parameter_declaration) in
            callee_machine.contract.parameters.iter().enumerate()
        {
            let formal_value = caller_tables.values.push(ValueRow {
                scalar_type: parameter_declaration.scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: position as u32,
                },
                rigid: None,
            });
            formal_decls.push(terminal_psi::ValueDeclaration {
                id: formal_value,
                scalar_type: parameter_declaration.scalar_type,
                qualifications: parameter_declaration.qualifications,
                secrecy: semantic_vocabulary::ScalarSecrecy::Public,
            });
            argument_values.push(formal_value);
            actuals.push(Actual::Value(formal_value));
        }

        let invocation_id = caller_tables.invocations.push(InvocationRow {
            required_contract: None,
            site: InvocationSite::Operation(op_id),
            callee: Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                *callee_id,
            )),
            actuals: actuals.into(),
            requirements: Default::default(),
        });
        let mut req_obligations = Vec::with_capacity(clause_count);
        for clause in 0..clause_count {
            let ob = caller_tables.obligations.push(ObligationRow {
                kind: ObligationKind::CallRequirement {
                    invocation: invocation_id,
                    clause: clause as u32,
                },
                created_at: ProgramPoint::BlockEntry(block_id),
            });
            req_obligations.push(ob);
        }
        if let Some(row) = caller_tables.invocations.get_mut(invocation_id) {
            row.requirements = req_obligations.clone().into();
        }
        let _ = caller_tables.edges.push(EdgeRow {
            source: block_id,
            destination: Destination::Return,
            dispositions: Default::default(),
        });

        let (op_result, op_kind) = match callee_machine.contract.result {
            terminal_psi::TerminalMachineResult::Scalar(ret_decl) => {
                let ret_val = caller_tables.values.push(ValueRow {
                    scalar_type: ret_decl.scalar_type,
                    origin: ValueOrigin::Operation(op_id),
                    rigid: None,
                });
                (
                    terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
                        id: ret_val,
                        scalar_type: ret_decl.scalar_type,
                        qualifications: ret_decl.qualifications,
                        secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                    }),
                    terminal_psi::OperationKind::Call {
                        callee: *callee_id,
                        arguments: (argument_values).into(),
                        erased_arguments: terminal_psi::ThinList::new(),
                        erased_proof_arguments: terminal_psi::ThinList::new(),
                        requirement_obligations: (req_obligations).into(),
                        crash_continuations: terminal_psi::ThinList::new(),
                    },
                )
            }
            terminal_psi::TerminalMachineResult::Unit
            | terminal_psi::TerminalMachineResult::Structural(_) => (
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::CallUnit {
                    callee: *callee_id,
                    arguments: (argument_values).into(),
                    erased_arguments: terminal_psi::ThinList::new(),
                    erased_proof_arguments: terminal_psi::ThinList::new(),
                    structural_arguments: terminal_psi::ThinList::new(),
                    claim_transfers: terminal_psi::ThinList::new(),
                    requirement_obligations: (req_obligations).into(),
                    crash_continuations: terminal_psi::ThinList::new(),
                },
            ),
        };

        let mut block = terminal_psi::Block::plain(
            block_id,
            formal_decls,
            terminal_psi::Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: terminal_psi::ThinList::new(),
            },
        );
        block.operations.push(terminal_psi::Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: op_id,
            result: op_result,
            kind: op_kind,
        });

        let mut caller_contract = callee_machine.contract.clone();
        caller_contract.result = terminal_psi::TerminalMachineResult::Unit;
        caller_contract.requires.clear();
        caller_contract.ensures.clear();

        let caller_machine = terminal_psi::TerminalMachine {
            call_formations: vec![terminal_psi::CallFormation {
                site: terminal_psi::CallSite::Operation(op_id),
                acknowledgement: terminal_psi::CallAcknowledgement::default(),
                tail_callee: None,
            }]
            .into(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
            assembly_verbatim: false,
            id: caller_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![block].into(),
            contract: caller_contract,
        };

        let declared = elaboration
            .names
            .get(*callee_id)
            .and_then(|names| names.declared);
        let origin = declared
            .map(SourceOrigin::Authored)
            .unwrap_or(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent));
        let mut caller_sources = MachineSources::default();
        caller_sources.blocks.push(origin);
        caller_sources.operations.push(origin);
        caller_sources.edges.push(origin);
        for _ in 0..clause_count {
            caller_sources.obligations.push(origin);
        }
        let caller_names = MachineNames {
            machine: Box::from(slot.as_str()),
            declared,
            ..MachineNames::default()
        };

        witness_elab.module.machines.push(caller_machine);
        witness_elab.tables.machines.push(caller_tables);
        witness_elab.sources.push(caller_sources);
        witness_elab.names.push(caller_names);
        witness_elab.module.entry = Some(semantic_vocabulary::TargetMachineCallable::Machine(
            caller_id,
        ));

        witnesses.push(Ok(CallableArrivalWitness {
            slot: Box::from(slot.as_str()),
            semantic_schema: retained.clone(),
            requirement: retained.clone(),
            implementation: retained.clone(),
            callee_requirement: None,
            elaboration: witness_elab,
            required_inputs: Vec::new(),
            supplied_inputs: Vec::new(),
            nominal_premises: Vec::new(),
            members: arena::Arena::default(),
            address_model: None,
        }));
    }
    witnesses
}
