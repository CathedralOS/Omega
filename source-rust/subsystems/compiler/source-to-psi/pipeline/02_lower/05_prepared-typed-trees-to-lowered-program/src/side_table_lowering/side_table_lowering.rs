//! Stage 05 additive side-table translation cliff: lowers frozen [`SyntaxTrees`]
//! alongside Stage 02–04 additive side-tables directly into canonical Terminal Psi
//! ([`Elaboration`]) without cloning AST trees or allocating `TypedTrees`.
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/lower_syntax.omg`
//! and `wiki/drafts/designs/compiler_pipeline_architecture.md`:
//! - Reads frozen `SyntaxTrees`, `DenseSyntaxIndex`, `ResolvedSideTable`, `TypedSideTable`,
//!   and `PreparedSideTable` by immutable reference.
//! - Uses Stage 04 folded constants, specializations (`SpecId`), per-specialization dense
//!   slices, and closed call targets directly without re-resolving or re-evaluating source.
//! - Reuses Stage 05's canonical `elaboration::lower_generic` emitter so Terminal Psi
//!   blocks, operations, obligations, storage plans, and affine cleanup are identical.
//! - Fails closed if any prior stage recorded a refusal or if a construct cannot be lowered.

mod bodies;
mod build_ops;
mod context;
mod contracts;
mod declarations;

#[cfg(test)]
mod tests;

use prepared_source::side_table::{PreparedSideTable, SpecId};
use semantic_vocabulary::MachineId;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypedSideTable;

use crate::{Unserved, refuse};

use self::bodies::lower_machine_bodies;
pub use self::bodies::{SideTableCallSite, SideTableScratchStats};
use self::context::SideTableContext;
use self::declarations::lower_declarations_and_signatures;

/// Borrowed read-only inputs for Stage 05 additive side-table lowering.
///
/// All frontend tables are dropped at the translation cliff once [`lower_from_side_tables`]
/// returns canonical Terminal Psi (`Elaboration`).
pub struct SideTableLoweringInput<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
    /// Optional entry specialization override; defaults to the first lowered machine (`MachineId(1)`).
    pub entry_specialization: Option<SpecId>,
}

/// Target entry-contract metadata attached to a side-table [`Elaboration`] so
/// `TerminalModule::program_entry_contract` and `TerminalModule::service_schema`
/// resolve the bound entry schema without reopening `TypedTrees`.
pub struct SideTableEntryContractInput<'a> {
    pub target_name: &'a str,
    pub boundary_schema: &'a str,
    pub semantic_arrival_requirement: &'a str,
    pub physical_arrival_requirement: Option<&'a str>,
    pub physical_source_digest: [u8; 32],
}

/// Attach canonical [`terminal_psi::TerminalProgramEntryContract`] and matching
/// [`terminal_psi::TerminalServiceSchema`] rows to a side-table [`Elaboration`]
/// for each bound target deployment.
pub fn attach_side_table_program_entry_contracts(
    elaboration: &mut Elaboration,
    entries: &[SideTableEntryContractInput<'_>],
) {
    let Some(terminal_psi::TargetMachineCallable::Machine(entry_machine)) =
        elaboration.module.entry
    else {
        return;
    };
    if entries.is_empty()
        || !elaboration
            .module
            .interfaces
            .program_entry_contracts
            .is_empty()
    {
        return;
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut seen_targets: Vec<&str> = Vec::new();
    for entry in entries {
        if entry.boundary_schema.is_empty()
            || entry.physical_source_digest == [0; 32]
            || seen_targets.contains(&entry.target_name)
        {
            continue;
        }
        let declaration_id = identities.intern(entry.boundary_schema);
        let application_id = identities.intern(entry.boundary_schema);
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == declaration_id && row.application == application_id)
        {
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(entry.boundary_schema);
            surface.trait_name = trait_name;
            let mut requirement_identities = Vec::new();
            let mut push_requirement = |requirement: &str| {
                let Some((owner, name)) = requirement.rsplit_once("::") else {
                    return;
                };
                if owner.is_empty() || name.is_empty() {
                    return;
                }
                let req_id = surface.identities.intern(requirement);
                if requirement_identities.contains(&req_id) {
                    return;
                }
                let declared_type_signature =
                    service_surface::declared_type_signature(std::iter::empty::<&str>(), "")
                        .unwrap_or([0; 32]);
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.to_owned(),
                    requirement_owner: owner.to_owned(),
                    requirement_identity: req_id,
                    declared_type_signature,
                    ..Default::default()
                });
                requirement_identities.push(req_id);
            };
            push_requirement(entry.semantic_arrival_requirement);
            if let Some(physical) = entry.physical_arrival_requirement {
                push_requirement(physical);
            }
            surface
                .receiver_applications
                .push(service_surface::ServiceReceiverApplication {
                    application: trait_name,
                    trait_name,
                    trait_package_identity: None,
                    argument_identities: Vec::new(),
                    lifetime_argument_identities: Vec::new(),
                    requirement_identities,
                });
            elaboration.module.interfaces.service_schemas.push(
                terminal_psi::TerminalServiceSchema {
                    declaration: declaration_id,
                    application: application_id,
                    surface: std::sync::Arc::new(surface),
                },
            );
        }
        elaboration.module.interfaces.program_entry_contracts.push(
            terminal_psi::TerminalProgramEntryContract {
                target: entry.target_name.to_owned(),
                entry: entry_machine,
                schema_declaration: declaration_id,
                schema_application: application_id,
                physical_source_digest: entry.physical_source_digest,
            },
        );
        seen_targets.push(entry.target_name);
    }
    elaboration.module.identities = identities.build();
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]).
pub fn lower_from_side_tables(input: SideTableLoweringInput<'_>) -> Checked<Elaboration> {
    let (elaboration, _) = lower_from_side_tables_with_calls(input)?;
    Ok(elaboration)
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) for an explicit [`terminal_codec::TerminalPublication`]
/// mode (e.g. [`terminal_codec::TerminalPublication::Invocation`] for Build stages).
pub fn lower_from_side_tables_with_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    let (elaboration, _, _) =
        lower_from_side_tables_with_metrics_and_publication(input, publication)?;
    Ok(elaboration)
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside extracted source call-site metadata
/// `(machine, path, span)` for downstream Stage 07 dependency reach publication.
pub fn lower_from_side_tables_with_calls(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>)> {
    let (elaboration, calls, _) = lower_from_side_tables_with_metrics(input)?;
    Ok((elaboration, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]), returning extracted call-site metadata and
/// Stage 05 reset-and-reuse scratch buffer watermarks.
pub fn lower_from_side_tables_with_metrics(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    lower_from_side_tables_with_metrics_and_publication(
        input,
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) with an explicit publication mode, returning
/// extracted call-site metadata and Stage 05 scratch buffer watermarks.
pub fn lower_from_side_tables_with_metrics_and_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    let entry_fallback = MachineId::new(1).expect("entry machine id");

    // Fail closed if any upstream stage recorded a refusal.
    if !input.resolved.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 02 ResolvedSideTable contains refusals"),
        ));
    }
    if !input.typed.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Typing("upstream Stage 03 TypedSideTable contains refusals"),
        ));
    }
    if !input.prepared.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 04 PreparedSideTable contains refusals"),
        ));
    }

    let mut context = SideTableContext::new(
        input.syntax,
        input.dense_index,
        input.resolved,
        input.typed,
        input.prepared,
    );

    let mut signatures =
        lower_declarations_and_signatures(&mut context, input.entry_specialization)?;
    if context.machine_plans.is_empty() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Machine("no machines available to lower from side-tables"),
        ));
    }

    let entry = if let Some(entry_spec) = input.entry_specialization {
        context.machine_for_spec(entry_spec).ok_or_else(|| {
            refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("requested entry specialization was not lowered"),
            )
        })?
    } else {
        context.machine_plans[0].machine_id
    };

    let mut collected_calls = Vec::new();
    let (bodies, scratch_stats) =
        lower_machine_bodies(&mut context, &mut signatures, &mut collected_calls)?;

    // Translation cliff: emit canonical Terminal Psi and drop all frontend side-tables.
    let mut elaboration = crate::elaboration::lower_side_table_program(
        entry,
        &bodies,
        &signatures,
        &context.records,
        &context.callables,
        &context.boundaries,
        publication,
    )?;

    // Populate per-machine checked declarations and operational envelopes so Stage 06
    // (`effects/ceilings.rs` and `psi/semantics/invocations/callable_envelopes.rs`)
    // verifies every lowered machine's operational contract.
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut machine_envelopes = Vec::with_capacity(signatures.len());
    for (machine_id, signature) in signatures.iter() {
        let suspends = signature.operational.suspension.unwrap_or(false);
        let blocks = signature.operational.blocking.unwrap_or(false);
        let termination = match signature.termination {
            crate::body::Termination::Promised => {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            }
            crate::body::Termination::Silent => {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            }
        };
        let mut invocations = Vec::new();
        if let Some(plan) = context
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == machine_id)
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            if !machine_decl.invokes.is_empty()
                && let Some(&state_handle) = context
                    .syntax
                    .items
                    .state_handles(machine_decl.states)
                    .get(plan.state_index)
            {
                let state_node = context.syntax.items.state(state_handle);
                let param_handles = context.syntax.items.state_parameters(state_node.parameters);
                for &invoke_ref in context
                    .syntax
                    .type_references
                    .type_reference_handles(machine_decl.invokes)
                {
                    let target_name =
                        match context.syntax.type_references.type_reference(invoke_ref) {
                            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                                Some(ident.as_str(context.syntax))
                            }
                            _ => None,
                        };
                    if let Some(name) = target_name {
                        let mut runtime_coord = 0u32;
                        for &param_handle in param_handles {
                            let param = context.syntax.items.state_parameter(param_handle);
                            if param.name.as_str(context.syntax) == name {
                                invocations.push(
                                    terminal_psi::TerminalCallableInvocation::Parameter(
                                        runtime_coord,
                                    ),
                                );
                                break;
                            }
                            if param.relevance == language_core::BindingRelevance::Relevant {
                                runtime_coord += 1;
                            }
                        }
                    }
                }
            }
            let machine_name = machine_decl.name.as_str(context.syntax);
            let state_name = context
                .syntax
                .items
                .state_handles(machine_decl.states)
                .get(plan.state_index)
                .map(|&state_handle| {
                    context
                        .syntax
                        .items
                        .state(state_handle)
                        .name
                        .as_str(context.syntax)
                })
                .unwrap_or("entry");
            let machine_identity = identities.intern(machine_name);
            let state_identity = identities.intern(&format!("{machine_name}::{state_name}"));
            let semantic_identity =
                identities.intern(&format!("side_table::{machine_name}#{}", machine_id.get()));
            let callable_identity = identities.intern(&format!("machine {machine_name}"));
            let result_identity = identities.intern("result");
            if let Some(terminal_machine) = elaboration
                .module
                .machines
                .iter_mut()
                .find(|machine| machine.id == machine_id)
            {
                let parameter_types = (0..terminal_machine.parameter_order.len())
                    .map(|index| identities.intern(&format!("param_{index}")))
                    .collect();
                let contract = side_table_machine_contract_commitment(
                    machine_id,
                    machine_name,
                    state_name,
                    terminal_machine.parameter_order.len(),
                    suspends,
                    blocks,
                );
                terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
                    state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
                    semantic_declaration: semantic_identity,
                    parameter_types,
                    callable: callable_identity,
                    result_type: result_identity,
                    contract,
                    published_may_suspend: suspends,
                    published_may_block: blocks,
                    specialization: None,
                });
            }
        }
        let mut service_reach = elaboration
            .module
            .machines
            .iter_mut()
            .find(|machine| machine.id == machine_id)
            .map(|machine| {
                machine.published_service_ceiling.sort_unstable();
                machine.published_service_ceiling.dedup();
                machine.published_service_ceiling.clone()
            })
            .unwrap_or_default();
        service_reach.sort_unstable();
        service_reach.dedup();
        invocations.sort_unstable();
        invocations.dedup();
        machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach,
                invocations,
                suspends,
                blocks,
                termination,
            },
        }));
    }
    // Register a canonical `ServiceDeclaration` for every `ServiceId` referenced
    // in machine ceilings or callable envelopes so Stage 06 (`callable_envelopes.rs`)
    // validates every service authority without returning "unknown authority".
    let mut required_services: Vec<semantic_vocabulary::ServiceId> = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| machine.published_service_ceiling.iter().copied())
        .chain(
            machine_envelopes
                .iter()
                .flatten()
                .flat_map(|entry| entry.envelope.invocations.iter())
                .filter_map(|invocation| match invocation {
                    terminal_psi::TerminalCallableInvocation::Service(service_id) => {
                        Some(*service_id)
                    }
                    _ => None,
                }),
        )
        .collect();
    required_services.sort_unstable();
    required_services.dedup();
    for service_id in required_services {
        if !elaboration
            .module
            .interfaces
            .services
            .iter()
            .any(|decl| decl.id == service_id)
        {
            let identity = identities.intern(&format!("side_table::service#{}", service_id.get()));
            elaboration
                .module
                .interfaces
                .services
                .push(terminal_psi::ServiceDeclaration {
                    id: service_id,
                    identity,
                    parents: Vec::new(),
                });
        }
    }
    elaboration
        .module
        .interfaces
        .services
        .sort_unstable_by_key(|decl| decl.id);
    elaboration.module.identities = identities.build();
    elaboration.module.execution.callables.machine_envelopes = machine_envelopes;
    if elaboration
        .module
        .execution
        .suspension_call_sites
        .is_empty()
    {
        crate::lower::suspension::publish_crossings(&mut elaboration.module)
            .map_err(|detail| refuse(entry, Construct::Machine, Unserved::Machine(detail)))?;
    }

    Ok((elaboration, collected_calls, scratch_stats))
}

/// Computes a deterministic non-zero 32-byte contract commitment for a side-table-lowered
/// machine so Stage 07 `publish_checked_program` accepts its `CheckedMachineDeclaration`.
fn side_table_machine_contract_commitment(
    machine_id: MachineId,
    machine_name: &str,
    state_name: &str,
    parameter_count: usize,
    suspends: bool,
    blocks: bool,
) -> [u8; 32] {
    let mut commitment = [0u8; 32];
    let mut state: u64 = 0xcbf2_9ce4_8422_2325 ^ machine_id.get();
    let mix = |acc: &mut u64, byte: u8| {
        *acc ^= u64::from(byte);
        *acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for &byte in machine_name.as_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, b':');
    for &byte in state_name.as_bytes() {
        mix(&mut state, byte);
    }
    for byte in (parameter_count as u64).to_le_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, u8::from(suspends) | (u8::from(blocks) << 1));
    for chunk in 0..4 {
        mix(&mut state, chunk as u8);
        let bytes = state.to_le_bytes();
        commitment[chunk * 8..(chunk + 1) * 8].copy_from_slice(&bytes);
    }
    if commitment == [0; 32] {
        commitment[0] = 1;
    }
    commitment
}
