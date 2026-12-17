//! Closure completion from read typed bodies through declaration publication,
//! lowered Terminal Psi generation, and storage-plan finalization.

use super::forms::CalleeSummaries;
use super::program::{lower_program_with_parallel, publish_forwarded_callback_relations};
use super::storage::finish_storage;
use crate::body::{self, Body};
use crate::publication::PreparedProgram;
use crate::publication::identity as foreign;
use crate::source_state::TypedTrees;
use crate::{
    CallingPolicySelections, declare, lower, publication, qualifications, read, references,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

pub(crate) fn capture_source_questions(
    program: &mut read::Program<'_>,
    entry: MachineId,
) -> Checked<publication::selection_questions::RawSelectionQuestions> {
    program.completed_operators.finish();
    let shared_inputs = program.shared.selection_product_inputs(program.typed);
    let sidecars = program.shared.machine_sidecars();
    publication::selection_questions::capture_with_bodies_and_shared(
        program.typed,
        &program.admitted_declarations,
        &program.admitted_bodies,
        &program.completed_operators,
        &program.admitted_signature_views,
        &program.admitted_signature_view_owners,
        &program.generic_templates,
        shared_inputs,
        sidecars,
    )
    .map_err(|error| Refusal {
        source_span: error.source_span(),
        site: terminal_check_tables::RefusalSite::Machine(entry, Construct::Machine),
        reason: RefusalReason::ForeignIdentity,
        detail: error.to_string(),
        obligation: None,
    })
}

/// Reads every body not yet in `bodies`, callees as they are discovered,
/// and lowers the closure. `declared` is the typed trees when the closure is a
/// compilation's program, whose machines are then given their declaration
/// identities (`declare`). This owner publishes their proof scopes once after
/// the declarations are formed.
#[derive(Clone, Copy)]
pub(super) enum BodyScope<'a> {
    All,
    UpTo {
        last_body: MachineId,
        summaries: &'a CalleeSummaries,
    },
}

pub(crate) fn finish_reading<'source>(
    program: read::Program<'source>,
    entry: Option<MachineId>,
    bodies: IdTable<MachineId, Body>,
    declared: Option<&'source TypedTrees>,
    calling: Option<CallingPolicySelections<'_>>,
    providers: Option<declare::provider_selections::ProviderSelections<'_>>,
    parallel_machines: bool,
) -> Checked<PreparedProgram<'source>> {
    finish_reading_into(
        program,
        entry,
        bodies,
        declared,
        calling,
        providers,
        &mut Vec::new(),
        parallel_machines,
        BodyScope::All,
        None,
    )
}

/// `finish_reading`, putting each machine refused after the first one, where
/// each machine is refused on its own, into `further`.
#[allow(clippy::too_many_arguments)]
pub(super) fn finish_reading_into<'source>(
    mut program: read::Program<'source>,
    entry: Option<MachineId>,
    mut bodies: IdTable<MachineId, Body>,
    declared: Option<&'source TypedTrees>,
    calling: Option<CallingPolicySelections<'_>>,
    providers: Option<declare::provider_selections::ProviderSelections<'_>>,
    further: &mut Vec<Refusal>,
    parallel_machines: bool,
    body_scope: BodyScope<'_>,
    retry_without_stubs: Option<&mut bool>,
) -> Checked<PreparedProgram<'source>> {
    // Refusals need a coordinate even for an empty declaration module. This
    // diagnostic anchor is never installed as an entry or an input boundary.
    let diagnostic = entry.unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
    let selected_providers = providers
        .map(|selected| program.prepare_provider_selections(diagnostic, selected))
        .transpose()?;
    let mut policies = read::calling::SourceCallingPolicies::default();
    let mut binder_reach = IdTable::default();
    let mut components = loop {
        program.prepare_calling_policies(diagnostic, calling, &mut policies)?;
        let mut predicates_prepared = false;
        loop {
            program.resolve_scalar_applications(diagnostic)?;
            program.finish_cleanup_selections()?;
            if binder_reach.len() == program.symbols.len() {
                program.prepare_calling_policy_roots(diagnostic)?;
                if binder_reach.len() != program.symbols.len() {
                    continue;
                }
                if predicates_prepared {
                    break;
                }
                program.prepare_domain_predicates(diagnostic)?;
                predicates_prepared = true;
                continue;
            }
            let next = MachineId::new(binder_reach.len() as u64 + 1)
                .ok_or_else(|| foreign(diagnostic, "identity overflow"))?;
            let stubbed = if bodies.get(next).is_none() {
                let stubbed = match body_scope {
                    BodyScope::All => false,
                    BodyScope::UpTo {
                        last_body,
                        summaries,
                    } if next > last_body => program.stub_witness_callee(next, summaries)?,
                    BodyScope::UpTo { .. } => false,
                };
                if stubbed {
                    let slots = terminal_check_tables::row(
                        &program.signatures,
                        next,
                        next,
                        Construct::Machine,
                    )?
                    .parameters
                    .clone();
                    bodies.push(Body {
                        assembly_target_requirement: Default::default(),
                        slots,
                        statements: Vec::new(),
                    });
                    true
                } else {
                    let body = if program.prepared_activation_bodies.contains(next) {
                        program.reading_prepared_activation_body = true;
                        let result = program.body(next);
                        program.reading_prepared_activation_body = false;
                        result?
                    } else {
                        program.body(next)?
                    };
                    bodies.push(body);
                    false
                }
            } else {
                false
            };
            binder_reach.push(if stubbed {
                Vec::new()
            } else {
                program.application_binders(next)?
            });
        }
        if program.prepared_activation_stubbed_dependency
            && let Some(retry) = retry_without_stubs
        {
            *retry = true;
            return Err(foreign(
                diagnostic,
                "prepared activation callee was replaced by a summary",
            ));
        }
        let components = program.prepare_call_components(&bodies, entry)?;
        program.finish_operational_envelopes(&bodies, &components)?;
        program.prepare_service_bindings(diagnostic)?;
        let more = program.prepare_calling_policies(diagnostic, calling, &mut policies)?;
        if !more {
            break components;
        }
    };
    let (private_inputs, private_helpers) = program.private_input_contracts(entry, diagnostic)?;
    program.finish_operational_envelopes(&bodies, &components)?;
    program.finish_declarations(diagnostic)?;
    program.prepare_external_providers(diagnostic)?;
    if !program.requirements.is_empty() {
        if program.requirements.len() > 1
            && !program
                .requirements
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !program.requirements.is_sorted() {
                program.requirements.sort_unstable();
            }
            program.requirements.dedup();
        }
        for requirement in program.requirements.clone() {
            program.retain_requirement_schema(requirement)?;
        }
    }
    program.begin_declaration_storage(diagnostic, bodies.len())?;
    let declarations = program.declaration_metadata.clone();
    let calling_abis = program.prepare_calling_abis(diagnostic, &declarations)?;
    let descriptions = (!policies.requests.is_empty())
        .then(|| program.prepare_calling_storage(diagnostic, &policies))
        .transpose()?;
    let opaque_carriers = program.prepare_opaque_carriers(diagnostic)?;
    program.prepare_domain_predicates(diagnostic)?;
    program.finish_cleanup_selections()?;
    // Header types and clauses may name services and parent contracts.
    // Build the service list and check all parents after those reads finish.
    let services = program.service_map(diagnostic)?;
    program.require_complete_boundary_parent_contracts(diagnostic, &policies)?;
    let policies = (!policies.requests.is_empty()).then_some(policies);
    let source_selection_questions = capture_source_questions(&mut program, diagnostic)?;
    components.frame_types = program.prepare_folded_frame_types(&components)?;
    let PreparedProgram {
        program: mut elaboration,
        outcomes,
        mut source,
        forwarded_calls,
        installed_interrupt_sites,
        ..
    } = lower_program_with_parallel(
        entry,
        &bodies,
        &components,
        body::Signatures {
            theorems: &program.theorem_parameters,
            machines: &program.signatures,
            boundaries: &program.boundaries,
            declarations: &program.declarations,
            declaration_aliases: Some(&program.declaration_aliases),
            binder_crash_relaxations: Some(&program.binder_crash_relaxations),
        },
        &program.records,
        &program.requirements,
        &program.callables,
        &program.boundaries,
        &services,
        &program.external_providers,
        &program.static_contracts,
        program.publication,
        Some(program.typed),
        Some(&program),
        Some((&program.field_openings, &program.package_schemas)),
        &[],
        &[],
        &[],
        parallel_machines,
    )?;
    // The lowered program owns its operations. Release the input bodies before
    // reference and storage analysis allocate their per-machine tables.
    drop(bodies);
    elaboration.machines = program.symbols.clone();
    for schema in &elaboration.static_schemas {
        for declaration in &schema.requirements {
            let Some(instance) = &declaration.instance else {
                continue;
            };
            let requirement = instance.machine;
            let ceiling = elaboration
                .requirement_ceilings
                .get_mut(requirement)
                .ok_or_else(|| {
                    foreign(requirement, "abstract requirement has no exact ceiling row")
                })?;
            if ceiling
                .envelope
                .replace(declaration.envelope.clone())
                .is_some()
            {
                return Err(foreign(
                    requirement,
                    "abstract requirement envelope was already retained",
                ));
            }
        }
    }

    let mut checking_envelopes = IdTable::default();
    for (id, envelope) in program.checking_envelopes.iter() {
        checking_envelopes.push(
            envelope
                .as_ref()
                .map(|row| row.publish(id, &services))
                .transpose()?,
        );
    }

    elaboration.boundaries = program.boundaries.rows.map(|_, source| source.source);
    elaboration.boundary_owners = program.boundaries.rows.map(|_, source| source.owner);
    source.boundary_signatures = program
        .boundaries
        .rows
        .map(|_, row| row.signature.static_signature());
    source.selection_questions = Some(
        publication::selection_questions::bind_invocation_declarations(
            source_selection_questions,
            program.typed,
            &mut elaboration,
            &source.records,
        )
        .map_err(|reason| foreign(diagnostic, reason))?,
    );
    let install_work = static_interrupt_install_work(&program);
    publication::reach::publish(entry, &services, &install_work, &mut elaboration)?;
    calling_abis.publish(&mut elaboration.module)?;
    program.publish_record_layouts(diagnostic, &mut elaboration.module)?;
    program.publish_access_view_storage(diagnostic, &mut elaboration.module)?;
    program.publish_access_view_plans(&mut elaboration.module);
    let declaration_error = |reason| foreign(diagnostic, reason);
    elaboration.static_reach_parameters =
        program.static_reach_contexts(&mut elaboration.module, &source.calls)?;
    if elaboration.static_reach_applications.len() > 1
        && !elaboration
            .static_reach_applications
            .is_sorted_by_key(|row| (row.caller, row.site))
    {
        elaboration
            .static_reach_applications
            .sort_unstable_by_key(|row| (row.caller, row.site));
    }
    publish_forwarded_callback_relations(&program, &mut elaboration);
    // Real typed bodies retain their actual declarations in check forms too.
    // A synthetic frame has no such declaration and is recorded as undeclared.
    program.publish_theorem_parameters(&mut elaboration.module)?;
    let mut caller_entries = Vec::new();
    let prepared_applications = declare::declare(
        program.typed,
        &program,
        &binder_reach,
        &checking_envelopes,
        &forwarded_calls,
        &installed_interrupt_sites,
        &mut elaboration,
        parallel_machines,
        &mut caller_entries,
    )
    .map_err(|error| error.into_refusal(diagnostic, &program, &elaboration))?;
    if !elaboration.requirements.is_empty() {
        let requirements: std::borrow::Cow<'_, [MachineId]> =
            if elaboration.requirements.len() <= 1 || elaboration.requirements.is_sorted() {
                std::borrow::Cow::Borrowed(&elaboration.requirements)
            } else {
                let mut sorted = elaboration.requirements.clone();
                sorted.sort_unstable();
                std::borrow::Cow::Owned(sorted)
            };
        for slot in &mut elaboration.module.execution.callables.machine_envelopes {
            // An abstract header retains its static bounds, never an executable
            // declaration or a synthetic checked body.
            if slot
                .as_ref()
                .is_some_and(|row| requirements.binary_search(&row.machine).is_ok())
            {
                *slot = None;
            }
        }
    }
    if let Some(typed) = declared {
        elaboration.provider_candidate_intents = declare::provider_candidates(
            typed,
            &program.symbols,
            &elaboration.boundaries,
            &program.supplied,
            &elaboration.static_conformances,
            &mut elaboration.module,
        )
        .map_err(declaration_error)?;
    } else {
        publication::reach::retain_check_form_envelopes(&mut elaboration, &checking_envelopes)
            .map_err(declaration_error)?;
    }
    if let Some((machine_id, req_template)) = program.witness_boundary_requirement
        && let Some((owner, requirement_sig)) = program
            .typed
            .trait_machine_signature(req_template)
            .filter(|(owner, _)| owner.is_boundary)
    {
        let callable_text = program
            .typed
            .trait_requirement_callable_identity_text(owner, requirement_sig);
        if !callable_text.is_empty() {
            super::witnesses::record_witness_boundary_conformance(
                program.typed,
                &mut elaboration,
                machine_id,
                req_template,
                &callable_text,
            );
        }
    }
    qualifications::publish_access_plans(diagnostic, &program, &mut elaboration.module)?;
    program.publish_access_view_inputs(diagnostic, &mut elaboration.module)?;
    program.publish_access_lifecycles(diagnostic, &mut elaboration.module)?;
    elaboration.nominal_types = program.nominal_type_inputs();
    elaboration.nominal_calls = program.publish_nominal_calls(
        &source.calls,
        &source.folded_calls,
        &components.forwarded_consts,
        &components.frame_types,
        &mut elaboration.module,
    )?;
    source.readiness = program.publish_readiness(diagnostic, &mut elaboration.module)?;
    for selected in &mut program.selections {
        if let Some(required) = selected.required_contract {
            selected.required_contract =
                Some(*program.declaration_aliases.get(required).ok_or_else(|| {
                    foreign(
                        diagnostic,
                        "selected witness lost its public header coordinate",
                    )
                })?);
        }
    }
    references::results::publish_requirements(
        &mut elaboration.module,
        &program,
        &program.requirements,
    )?;
    with_provisional_provider_selections(
        diagnostic,
        selected_providers.as_ref(),
        &mut elaboration,
        |elaboration| {
            let carried =
                references::results::publish(elaboration, &program.selections, parallel_machines)
                    .map_err(|refusal| {
                    let span = refusal.source_span.or_else(|| {
                        program
                            .machine_context(refusal.site.in_machine()?.0)
                            .map(|row| &row.names)
                            .and_then(|names| names.declared)
                    });
                    refusal.with_source_span(span)
                })?;
            finish_storage(diagnostic, elaboration, further, carried, parallel_machines).map_err(
                |refusal| {
                    let refusal = references::results::moved_use_behind(elaboration, &refusal)
                        .unwrap_or(refusal);
                    let span = refusal.source_span.or_else(|| {
                        program
                            .machine_context(refusal.site.in_machine()?.0)
                            .map(|row| &row.names)
                            .and_then(|names| names.declared)
                    });
                    refusal.with_source_span(span)
                },
            )
        },
    )?;
    elaboration.generic_storage = program.generic_storage_bindings(diagnostic)?;
    program.publish_opaque_carriers(
        diagnostic,
        opaque_carriers,
        descriptions.iter().flat_map(|rows| {
            rows.signatures
                .iter()
                .map(|row| (row.parameters.as_slice(), row.result))
        }),
        &mut elaboration.module,
    )?;
    // A call can forward a loan. Its published result and storage contracts
    // must exist before a crossing can name the borrower's live backing.
    lower::suspension::publish_crossings(&mut elaboration.module).map_err(declaration_error)?;
    if !caller_entries.is_empty() {
        let needs_scalar_identities = elaboration
            .module
            .execution
            .suspension_call_plans
            .iter()
            .any(|plan| {
                plan.live_values.iter().any(|live| {
                    matches!(
                        live.value_type,
                        terminal_psi::TerminalSuspensionValueType::Scalar(scalar)
                            if terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                                .is_some()
                    )
                })
            });
        if needs_scalar_identities {
            let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
            for plan in &elaboration.module.execution.suspension_call_plans {
                for live in &plan.live_values {
                    if let terminal_psi::TerminalSuspensionValueType::Scalar(scalar) =
                        live.value_type
                        && let Some(key) =
                            terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                    {
                        let _ = identities.intern(&key);
                    }
                }
            }
            elaboration.module.identities = identities.build();
        }
        elaboration
            .module
            .execution
            .task_activation_demands
            .reserve(caller_entries.len());
    }
    for entry in caller_entries {
        let demand =
            terminal_semantics::calls::owned_activation::caller_demand(&elaboration.module, entry)
                .map_err(declaration_error)?;
        elaboration
            .module
            .execution
            .task_activation_demands
            .push(demand);
    }
    if elaboration.module.execution.task_activation_demands.len() > 1
        && !elaboration
            .module
            .execution
            .task_activation_demands
            .is_sorted_by_key(|demand| {
                (
                    demand.report_fingerprint,
                    demand.machine_callable_identity,
                    demand.entry,
                )
            })
    {
        elaboration
            .module
            .execution
            .task_activation_demands
            .sort_unstable_by_key(|demand| {
                (
                    demand.report_fingerprint,
                    demand.machine_callable_identity,
                    demand.entry,
                )
            });
    }
    source.review_requirements = program.review_requirements(diagnostic, &elaboration.module);
    program.publish_machine_rows(&mut elaboration);
    elaboration.machines = program.symbols;
    elaboration.private_inputs = private_inputs;
    elaboration.private_helpers = private_helpers;
    elaboration.selections = program.selections;
    elaboration.applications = program.applications;
    elaboration.generic_binders = program.generic_binders;
    elaboration.generic_templates = program.generic_templates;
    elaboration.conformance_witnesses = program.conformance_witnesses;
    let calling = match (policies, descriptions) {
        (Some(policies), Some(descriptions)) => Some((policies, descriptions)),
        (None, None) => None,
        _ => {
            return Err(foreign(
                diagnostic,
                "prepared calling policy lost its canonical storage descriptions",
            ));
        }
    };
    // A proof about target-dependent arithmetic belongs to its source machine,
    // including when a conformance witness needs no calling or provider rows.
    let pending_publication = Some(publication::PendingSourcePublication {
        source: program.typed,
        context: diagnostic,
        calling,
        providers: selected_providers,
    });
    elaboration.supplied = program.supplied;
    elaboration.compact_storage();
    Ok(PreparedProgram {
        program: elaboration,
        outcomes,
        source_envelopes: program.callables.envelopes,
        has_type_alternative: program.alternative.is_some(),
        source,
        selected_calls: Vec::new(),
        prepared_applications,
        forwarded_calls,
        callback_witnesses: program.callback_witnesses,
        selected_boundary_providers: program.selected_boundary_providers,
        installed_interrupt_sites,
        pending_publication,
    })
}

/// Maps each concrete `X86StaticInterruptScope::run` boundary to its selected
/// `StaticInterruptWork` machine (`static_machine_ordinal == 2`) before
/// `declare::declare` populates boundary declarations, so `publication::reach`
/// propagates `Work`'s checked reach (such as `InterruptControl`) onto the
/// installer boundary and its callers.
fn static_interrupt_install_work(
    program: &read::Program<'_>,
) -> Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use language_core::sealed_intrinsics::SealedIntrinsic;
    use language_core::static_interrupts::StaticInterruptOperation;

    if program.boundaries.rows.is_empty() {
        return Vec::new();
    }
    let typed = program.typed;
    let mut pairs = Vec::new();
    for (boundary_id, row) in program.boundaries.rows.iter() {
        if typed.sealed_callable(row.source)
            != Some(SealedIntrinsic::StaticInterrupt(
                StaticInterruptOperation::Install,
            ))
        {
            continue;
        }
        let Ok(Some(instantiation)) = typed.machine_instantiation(row.source) else {
            continue;
        };
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let mut ordinal = 0u32;
        for binding in bindings {
            let StaticMachineBindingValue::Machine(selected) = &binding.value else {
                continue;
            };
            if ordinal == 2 {
                if let Some(selected_machine) =
                    typed.machine_by_own_or_state_symbol(selected.symbol)
                    && let Some((work_id, _)) = program
                        .symbols
                        .iter()
                        .find(|(_, sym)| **sym == selected_machine.symbol)
                {
                    pairs.push((boundary_id, work_id));
                }
                break;
            }
            ordinal += 1;
        }
    }
    pairs
}

/// Temporarily exposes prepared provider selections and their service schemas
/// on `elaboration.module` while Stage 05 reference-result and storage lowering
/// run, then restores the pre-publication tables so `finalize_source` still
/// publishes calling and provider schemas in canonical source order.
///
/// Without these provisional selections, `DescriptorAnalysis` in Stage 05
/// classifies selected checked providers as opaque while Stage 06 (after
/// `finalize_source`) replays their checked bodies, which can expose dead
/// stored references in Stage 06 that Stage 05 never saw.
fn with_provisional_provider_selections<T>(
    context: MachineId,
    selected: Option<&declare::provider_selections::SourceProviderSelections<'_>>,
    elaboration: &mut crate::Elaboration,
    f: impl FnOnce(&mut crate::Elaboration) -> Checked<T>,
) -> Checked<T> {
    let Some(selected) = selected.filter(|selected| !selected.rows.is_empty()) else {
        return f(elaboration);
    };
    if !elaboration.module.interfaces.provider_selections.is_empty()
        || !elaboration.module.interfaces.provider_exports.is_empty()
    {
        return f(elaboration);
    }
    let saved_identities = elaboration.module.identities.clone();
    let saved_service_schemas = elaboration.module.interfaces.service_schemas.clone();
    let saved_provider_selections =
        std::mem::take(&mut elaboration.module.interfaces.provider_selections);
    let saved_provider_exports =
        std::mem::take(&mut elaboration.module.interfaces.provider_exports);
    let result = declare::provider_selections::publish(context, selected, elaboration)
        .and_then(|()| f(elaboration));
    elaboration.module.identities = saved_identities;
    elaboration.module.interfaces.service_schemas = saved_service_schemas;
    elaboration.module.interfaces.provider_selections = saved_provider_selections;
    elaboration.module.interfaces.provider_exports = saved_provider_exports;
    result
}
