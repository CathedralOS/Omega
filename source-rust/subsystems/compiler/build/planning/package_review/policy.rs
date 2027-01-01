// Assembles the canonical `PackagePolicyBaseline`, authority records, and Build identity for one checked Product and target deployment.
use super::{
    ReviewedNativeExecution, ReviewedUnsafeAuthority, callables,
    declarations::{self, unavailable},
    input::SourceFreePolicySource,
    preparations,
};
use diagnostics::Diagnostic;
use package_compilation::PackageCompilationInputs;
use review_evidence::record::*;
use source_compiler::compile_product::{PackageDeclarations, ReviewedProduct};
use source_provenance::DependencyScope;
use syntax_trees::item::Item;
use target::TargetProfile;
// A static selection and an export can name the same provider independently.
// Join by symbol and checked machine IDs before erasing module-local IDs.
fn provider_exports(
    module: &terminal_psi::TerminalModule,
    checked: &ReviewedProduct,
    declarations: &PackageDeclarations,
    services: &[super::services::ReviewedService],
    bodies: &[(semantic_vocabulary::MachineId, PackageReviewNominalIdentity)],
) -> Result<Vec<PackagePolicyProviderExport>, Vec<Diagnostic>> {
    let published = &module.interfaces.provider_exports;
    let requested = &checked.prepared.provider_exports;
    if published.len() != requested.len() {
        return Err(unavailable("complete provider export coverage"));
    }
    let mut projected = Vec::with_capacity(published.len());
    for export in published {
        export.check_members(module).map_err(unavailable)?;
        let first = export
            .members
            .first()
            .ok_or_else(|| unavailable("nonempty provider export"))?;
        let service_id = module
            .boundary_machine(first.boundary)
            .and_then(|header| header.owning_service)
            .ok_or_else(|| unavailable("the exported boundary service"))?;
        let service = services
            .iter()
            .find(|service| service.id == service_id)
            .ok_or_else(|| unavailable("the reviewed export service"))?;
        let owner = declarations
            .service_owners
            .get((service_id.get() - 1) as usize)
            .copied()
            .flatten()
            .ok_or_else(|| unavailable("the exported service owner"))?;
        let mut choices = requested.iter().filter(|choice| {
            choice.subject.symbol.raw() == owner
                && choice.subject.application.as_deref()
                    == service
                        .identity
                        .application
                        .as_ref()
                        .map(|ty| ty.canonical.as_str())
        });
        let (Some(choice), None) = (choices.next(), choices.next()) else {
            return Err(unavailable("one Build export per closed service"));
        };
        let helper = declarations
            .indexed_helpers
            .iter()
            .find(|helper| helper.symbol == choice.provider.symbol.raw())
            .ok_or_else(|| unavailable("the exported provider declaration"))?;
        let mut members = Vec::with_capacity(export.members.len());
        for member in &export.members {
            if !helper
                .member_instances
                .iter()
                .any(|&(_, id)| id == member.machine)
                || module
                    .boundary_machine(member.boundary)
                    .and_then(|header| header.owning_service)
                    != Some(service_id)
            {
                return Err(unavailable("the exact exported provider and service"));
            }
            let mut matches = bodies
                .iter()
                .filter(|(machine, _)| *machine == member.machine);
            let (Some((_, callable)), None) = (matches.next(), matches.next()) else {
                return Err(unavailable("one reviewed body for each exported member"));
            };
            let requirement = module
                .interfaces
                .provider_candidates
                .iter()
                .find(|row| {
                    row.boundary == member.boundary
                        && row.candidate == member.machine
                        && row.provider_identity == export.provider_identity
                        && row.provider_declaration.identity() == export.provider_declaration
                })
                .and_then(|row| module.identities.text(row.source_requirement_identity))
                .ok_or_else(|| unavailable("the exported member requirement"))?;
            members.push((requirement.to_owned(), callable.clone()));
        }
        members.sort_unstable();
        let mut provider = members[0].1.clone();
        let (path, _) = provider
            .path
            .rsplit_once("::")
            .ok_or_else(|| unavailable("the exported member owner"))?;
        provider.path.truncate(path.len());
        projected.push(PackagePolicyProviderExport {
            service: service.identity.clone(),
            provider,
            members,
        });
    }
    projected.sort_unstable_by(|left, right| left.service.cmp(&right.service));
    Ok(projected)
}

fn reachable_from_retained(
    module: &terminal_psi::TerminalModule,
    mut pending: Vec<semantic_vocabulary::MachineId>,
) -> Vec<semantic_vocabulary::MachineId> {
    let mut visited = Vec::with_capacity(pending.len());
    let provider_candidates = &module.interfaces.provider_candidates;
    while let Some(machine_id) = pending.pop() {
        if visited.contains(&machine_id) {
            continue;
        }
        visited.push(machine_id);
        let Some(body) = module.machine(machine_id) else {
            continue;
        };
        for call in body.module_invocations() {
            if !visited.contains(&call.inputs.callee) {
                pending.push(call.inputs.callee);
            }
        }
        for block in &body.blocks {
            if let Some((_, terminal_psi::ExternalReach::Machine(callee))) =
                block.terminator.external_reach()
                && !visited.contains(&callee)
            {
                pending.push(callee);
            }
        }
        for formation in &body.call_formations {
            if let Some(callee) = formation.tail_callee
                && !visited.contains(&callee)
            {
                pending.push(callee);
            }
        }
        if let Some(original) = module.unoptimized_machine_behavior(machine_id) {
            for operation in &original.operations {
                if let terminal_psi::UnoptimizedBehaviorOperation::Invocation { callee, .. }
                | terminal_psi::UnoptimizedBehaviorOperation::NominalCleanup { callee, .. } =
                    operation
                    && !visited.contains(callee)
                {
                    pending.push(*callee);
                }
            }
        }
        for operation in body.operations() {
            if let terminal_psi::OperationKind::SelectMachine { descriptor } = operation.kind
                && let Some(entry) = module.execution.callables.descriptor(descriptor)
                && !visited.contains(&entry.machine)
            {
                pending.push(entry.machine);
            }
        }
        for call in body.callable_invocations() {
            for descriptor in &module.execution.callables.descriptors {
                if descriptor.contract == call.inputs.contract
                    && !visited.contains(&descriptor.machine)
                {
                    pending.push(descriptor.machine);
                }
            }
        }
        if !provider_candidates.is_empty() {
            for call in body.boundary_invocations() {
                for candidate in provider_candidates {
                    if candidate.boundary == call.boundary
                        && !visited.contains(&candidate.candidate)
                    {
                        pending.push(candidate.candidate);
                    }
                }
            }
        }
    }
    visited
}

// Private indexed template specializations are not emitted as standalone callable rows.
// Pure specializations are always safe; effectful specializations must be reachable from
// at least one retained callable (whose checked contract carries all transitive effects)
// and every reached/invoked service must be reviewed. Instruction services remain gated
// by `validate_body_effect_inventory`.
fn check_internal_helper(
    module: &terminal_psi::TerminalModule,
    instance: semantic_vocabulary::MachineId,
    reviewed_services: &[super::services::ReviewedService],
    reachable_from_retained: &[semantic_vocabulary::MachineId],
) -> Result<(), Vec<Diagnostic>> {
    let missing = || unavailable("the complete effects of a private indexed helper");
    let body = module.machine(instance).ok_or_else(missing)?;
    let original = module
        .unoptimized_machine_behavior(instance)
        .ok_or_else(missing)?;
    let ([reach, entries], [suspends, blocks]) = callables::body_effects(module, body, original)?;
    let contract = &body.contract;
    let write_frame = terminal_semantics::borrowed_storage::portable_write_frame(module, contract)
        .map_err(unavailable)?;
    let is_calling_policy = module
        .interfaces
        .calling_policy_requests
        .iter()
        .filter_map(|request| request.instances.as_ref().ok())
        .flatten()
        .filter_map(|entry| entry.policy.as_ref().ok())
        .any(|callable| *callable == terminal_psi::TargetMachineCallable::Machine(instance));
    let has_writable_borrow_parameter =
        contract
            .structural_parameters
            .iter()
            .any(|parameter| match parameter.access {
                terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow => true,
                terminal_psi::StructuralAccess::Owned
                | terminal_psi::StructuralAccess::SharedBorrow => false,
            });
    let writes_nonempty = if is_calling_policy || !has_writable_borrow_parameter {
        write_frame.is_some_and(|writes| !writes.is_empty())
    } else {
        write_frame.is_none_or(|writes| !writes.is_empty())
    };
    let all_reviewed = |services: &[semantic_vocabulary::ServiceId]| {
        services.iter().all(|service_id| {
            reviewed_services
                .iter()
                .any(|reviewed| reviewed.id == *service_id)
        })
    };
    if !all_reviewed(&reach)
        || !all_reviewed(&entries)
        || !all_reviewed(&contract.published_service_ceiling)
        || !all_reviewed(&contract.published_synchronous_entries)
    {
        return Err(missing());
    }
    let has_ambient_effects = !reach.is_empty()
        || !entries.is_empty()
        || !contract.published_service_ceiling.is_empty()
        || !contract.published_synchronous_entries.is_empty()
        || suspends
        || blocks
        || contract.published_may_suspend
        || contract.published_may_block
        || !contract.crash_routes.is_empty()
        || contract.termination != semantic_vocabulary::Termination::Terminates
        || body.callable_invocations().next().is_some();
    let exposed_indirectly = module
        .execution
        .callables
        .descriptors
        .iter()
        .any(|descriptor| descriptor.machine == instance)
        || module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| candidate.candidate == instance);
    let has_effects = has_ambient_effects || (writes_nonempty && exposed_indirectly);
    if has_effects && !reachable_from_retained.contains(&instance) {
        let name = body
            .declaration
            .as_ref()
            .and_then(|declaration| module.identities.text(declaration.machine.identity()))
            .ok_or_else(missing)?;
        return Err(unavailable(format!(
            "a caller for effectful private indexed helper `{name}`"
        )));
    }
    Ok(())
}

type ConformanceMemberRequirement<'a> = (
    &'a [syntax_trees::item::TypeParameter],
    &'a syntax_trees::item::StateSignature,
    Option<String>,
    &'a [syntax_trees::types::TypeReferenceHandle],
);

type ConformanceCallableEntry<'a> = (
    &'a syntax_trees::item::Machine,
    PackageReviewNominalIdentity,
    semantic_vocabulary::MachineId,
    &'a [syntax_trees::identifier::Identifier],
    Option<ConformanceMemberRequirement<'a>>,
);

struct ConformanceRetentionTarget<'a, 'b> {
    witness: &'a syntax_trees::item::ConformanceItem,
    identity: &'b PackageReviewNominalIdentity,
    member_instances: &'b [(usize, semantic_vocabulary::MachineId)],
    defer_to_effect_roots: bool,
}

struct ConformanceRetentionState<'a, 'b> {
    effect_roots: &'b mut Vec<semantic_vocabulary::MachineId>,
    retained: &'b mut Vec<semantic_vocabulary::MachineId>,
    retained_members: &'b mut Vec<semantic_vocabulary::MachineId>,
    entries: &'b mut Vec<ConformanceCallableEntry<'a>>,
}

fn retain_conformance_member_entries<'a>(
    declarations: &'a PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    target: ConformanceRetentionTarget<'a, '_>,
    state: &mut ConformanceRetentionState<'a, '_>,
) {
    let ast = &declarations.syntax.ast;
    for (member_index, member) in ast
        .items
        .conformance_members(target.witness.members)
        .iter()
        .enumerate()
    {
        let syntax_trees::item::ConformanceMember::Machine(member) = member else {
            continue;
        };
        if member.bodyless || !member.type_parameters.is_empty() {
            continue;
        }
        let mut matches = target
            .member_instances
            .iter()
            .filter_map(|&(instance_index, id)| (instance_index == member_index).then_some(id));
        if let (Some(instance), None) = (matches.next(), matches.next()) {
            // An admitted provider on another target is a root
            // for checking helper effects. Its methods remain
            // deferred and never enter this target's callable list.
            if target.defer_to_effect_roots {
                state.effect_roots.push(instance);
                continue;
            }
            let mut member_identity = target.identity.clone();
            member_identity.path.push_str("::");
            member_identity.path.push_str(member.name.as_str(ast));
            let inherited = conformance_member_requirement(
                declarations,
                files,
                target.witness,
                member.name.as_str(ast),
            );
            state.retained.push(instance);
            state.retained_members.push(instance);
            state.entries.push((
                member,
                member_identity,
                instance,
                &target.witness.lifetime_parameters,
                inherited,
            ));
        }
    }
}

pub(super) fn project(
    input: &SourceFreePolicySource<'_>,
    checked: &ReviewedProduct,
    declarations: &PackageDeclarations,
    inputs: &PackageCompilationInputs,
    target: TargetProfile,
    providers: &compiler::ReviewedPackageProviders,
) -> Result<
    (
        PackagePolicyBaseline,
        ReviewedUnsafeAuthority,
        ReviewedNativeExecution,
        std::sync::Arc<str>,
        Vec<SemanticBindingReviewCandidate>,
    ),
    Vec<Diagnostic>,
> {
    let package = inputs.root();
    let module = input.module();
    let files = input
        .source_map()
        .ok_or_else(|| unavailable("the selected source map"))?;
    let build = input.build();
    let selected = build
        .executed_entry
        .as_ref()
        .ok_or_else(|| unavailable("the executed Build entry"))?;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let mut candidates = Vec::new();
    let mut callables = Vec::new();
    let mut retained = Vec::new();
    let mut entries: Vec<ConformanceCallableEntry<'_>> = Vec::new();
    let mut generic_public_entries = Vec::new();
    let mut public_operator_entries = Vec::new();
    let mut deferred_helpers = Vec::new();
    let mut effect_roots = Vec::new();
    let target_product = semantic_vocabulary::source_selections::ProductTarget::from_canonical_name(
        target.target_name(),
    );
    let mut public_data = Vec::new();
    let mut public_domains = Vec::new();
    let mut public_traits = Vec::new();
    let mut public_conformances = Vec::new();
    let mut public_mathematical_definitions = Vec::new();
    let mut cleanups = Vec::new();
    let mut opaque = Vec::new();
    let mut candidates_by_conformance = Vec::new();
    let mut type_aliases = Vec::new();
    let mut consts = Vec::new();
    if input.sources().package_identity() != Some(package) {
        return Err(unavailable("the checked package owner"));
    }
    let reviewed_services = super::providers::reviewed_services(
        declarations,
        files,
        module,
        input.sources().exact_toolchain_sources(),
    )?;
    for &handle in ast.root_mathematical_definition_handles() {
        let definition = ast.root_mathematical_definition(handle);
        let file = files
            .file_at(definition.name.source_span())
            .ok_or_else(|| unavailable("the mathematical definition source"))?;
        if definition.is_public
            && declarations::owns_in_scope_from_file(
                file,
                files.source_is_selected(file.source_id),
                package,
                DependencyScope::Product,
            )
        {
            public_mathematical_definitions.push(public_mathematical_definition_shape(
                declarations,
                files,
                file,
                definition,
                input.sources().exact_toolchain_sources(),
            )?);
        }
    }
    for &handle in ast.root_item_handles() {
        let item = ast.root_item(handle);
        let name = match item {
            Item::Machine(machine) => &machine.name,
            Item::Trait(definition) => &definition.name,
            Item::Data(definition) => &definition.name,
            Item::Domain(definition) => &definition.name,
            Item::Const(definition) => &definition.declaration.name,
            Item::Conformance(definition) => {
                definition.alias.as_ref().unwrap_or(&definition.trait_name)
            }
            Item::TypeAlias(definition) => &definition.name,
            Item::Measure(definition) => ast
                .items
                .identifier_path_members(definition.name)
                .first()
                .ok_or_else(|| unavailable("a measure identity"))?,
            Item::Package(_) | Item::Use(_) => continue,
        };
        let span = name.source_span();
        let file = files
            .file_at(span)
            .ok_or_else(|| unavailable("a declaration source"))?;
        let is_selected = files.source_is_selected(file.source_id);
        if matches!(item, Item::Machine(_))
            && span.span == selected.declaration.span()
            && file.continues_capture_of(selected.declaration.source())
        {
            candidates.push((file.clone(), span.span, handle));
        }
        if !declarations::owns_in_scope_from_file(
            file,
            is_selected,
            package,
            DependencyScope::Product,
        ) {
            continue;
        }
        let path = match item {
            Item::Domain(domain) => declarations::domain_path(declarations, files, file, domain)?,
            Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                name.as_str(ast)
            ),
        };
        let identity = declarations::nominal_identity_from_parts(
            file,
            &path,
            input.sources().exact_toolchain_sources(),
        )?;
        match item {
            Item::Machine(machine) if !machine.bodyless && !machine.boundary => {
                let symbol = syntax
                    .resolved
                    .item_symbol(&syntax.dense_index, handle)
                    .ok_or_else(|| unavailable("a resolved machine symbol"))?;
                if let Some(helper) = declarations
                    .indexed_helpers
                    .iter()
                    .find(|helper| helper.symbol == symbol.raw())
                {
                    // A private indexed template has no single executable signature.
                    // Defer specialization checks until all retained callables are known.
                    // The module-wide instruction authority check still covers these bodies.
                    deferred_helpers.extend_from_slice(&helper.instances);
                    continue;
                }
                if declarations.erased_private_machines.contains(&symbol.raw()) {
                    // Stage 05 classified this machine as non-executable
                    // (erased content projection, view plan, proved structural law, or
                    // mathematical proof-only machine), so it has no runtime body.
                    continue;
                }
                if let Some(body) = declarations
                    .bodies
                    .iter()
                    .find(|(candidate, _)| *candidate == symbol.raw())
                    .map(|(_, body)| *body)
                {
                    retained.push(body);
                    entries.push((machine, identity, body, &[], None));
                } else if machine.is_public && !machine.type_parameters.is_empty() {
                    generic_public_entries.push((machine, identity));
                } else {
                    return Err(unavailable(format!("a checked body for {path}")));
                }
            }
            Item::Conformance(witness) if !witness.is_public => {
                let symbol = syntax
                    .resolved
                    .item_symbol(&syntax.dense_index, handle)
                    .ok_or_else(|| unavailable("a resolved conformance symbol"))?;
                let helper = declarations
                    .indexed_helpers
                    .iter()
                    .find(|helper| helper.symbol == symbol.raw())
                    .ok_or_else(|| unavailable(format!("the complete conformance of {path}")))?;
                let implements_boundary_trait = syntax
                    .resolved
                    .conformance_trait(symbol)
                    .and_then(|trait_sym| declarations.unique_item_for_symbol(trait_sym))
                    .is_some_and(|item_handle| {
                        matches!(ast.root_item(item_handle), Item::Trait(def) if def.is_boundary)
                    });
                let mut selected_for_review = false;
                let mut selected_for_target = false;
                for selection in checked
                    .prepared
                    .providers
                    .iter()
                    .chain(checked.prepared.default_providers.iter())
                    .chain(checked.prepared.provider_exports.iter())
                    .filter(|selection| selection.provider.symbol == symbol)
                {
                    selected_for_review = true;
                    selected_for_target |=
                        selection.target.is_none() || selection.target == target_product;
                }
                let mut retained_members = Vec::new();
                if witness.type_parameters.is_empty()
                    && (!implements_boundary_trait || selected_for_review)
                {
                    retain_conformance_member_entries(
                        declarations,
                        files,
                        ConformanceRetentionTarget {
                            witness,
                            identity: &identity,
                            member_instances: &helper.member_instances,
                            defer_to_effect_roots: implements_boundary_trait
                                && !selected_for_target,
                        },
                        &mut ConformanceRetentionState {
                            effect_roots: &mut effect_roots,
                            retained: &mut retained,
                            retained_members: &mut retained_members,
                            entries: &mut entries,
                        },
                    );
                }
                for &instance in &helper.instances {
                    if !retained_members.contains(&instance) {
                        deferred_helpers.push(instance);
                    }
                }
            }
            Item::Conformance(witness) => {
                if super::opaque::is_representation_conformance(declarations, files, witness) {
                    candidates_by_conformance.push(super::opaque::candidate(
                        declarations,
                        files,
                        identity,
                        witness,
                    )?);
                } else {
                    let symbol = syntax
                        .resolved
                        .item_symbol(&syntax.dense_index, handle)
                        .ok_or_else(|| unavailable("a resolved conformance symbol"))?;
                    let mut retained_members = Vec::new();
                    if witness.type_parameters.is_empty()
                        && let Some(helper) = declarations
                            .indexed_helpers
                            .iter()
                            .find(|helper| helper.symbol == symbol.raw())
                    {
                        retain_conformance_member_entries(
                            declarations,
                            files,
                            ConformanceRetentionTarget {
                                witness,
                                identity: &identity,
                                member_instances: &helper.member_instances,
                                defer_to_effect_roots: false,
                            },
                            &mut ConformanceRetentionState {
                                effect_roots: &mut effect_roots,
                                retained: &mut retained,
                                retained_members: &mut retained_members,
                                entries: &mut entries,
                            },
                        );
                    }
                    public_conformances.push(super::traits::public_conformance_shape(
                        declarations,
                        files,
                        module,
                        handle,
                        identity,
                        witness,
                        |_module, instance| {
                            if !retained_members.contains(&instance) {
                                deferred_helpers.push(instance);
                            }
                            Ok(())
                        },
                    )?);
                }
            }
            Item::Domain(domain) => {
                if domain.is_public {
                    public_domains.push(domain_shape(declarations, files, identity, domain)?);
                }
            }
            Item::Trait(definition) if !definition.is_public => {}
            Item::Trait(definition) if definition.is_public => {
                public_traits.push(super::traits::trait_shape(
                    declarations,
                    files,
                    identity,
                    definition,
                )?);
            }
            Item::Data(data) => {
                if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
                    opaque.push(identity.clone());
                }
                if let Some(policy) = data.access_policy.as_deref()
                    && let Some(symbol) =
                        super::domains::data_auto_cleanup_symbol(declarations, files, policy)?
                {
                    let owner = syntax
                        .resolved
                        .item_symbol(&syntax.dense_index, handle)
                        .ok_or_else(|| unavailable("the cleanup owner"))?;
                    cleanups.push((owner, symbol, data.is_public.then_some(public_data.len())));
                }
                if data.is_public {
                    public_data.push(data_shape(declarations, files, identity, handle, data)?);
                }
            }
            Item::Const(value) if !value.declaration.is_public => {}
            Item::Const(value) => consts.push(super::extent::constant(
                declarations,
                files,
                identity,
                value,
            )?),
            Item::TypeAlias(alias) if !alias.is_public => {}
            Item::TypeAlias(alias) => {
                type_aliases.push(super::extent::alias(declarations, files, identity, alias)?)
            }
            Item::Measure(_) => {}
            Item::Machine(machine)
                if !machine.is_public && machine.boundary && machine.bodyless => {}
            Item::Machine(machine) if machine.is_public && machine.boundary && machine.bodyless => {
                public_operator_entries.push((machine, identity));
            }
            Item::Package(_) | Item::Use(_) | Item::Machine(_) | Item::Trait(_) => {
                return Err(unavailable(format!("the complete declaration of {path}")));
            }
        }
    }
    // Private hooks contribute their checked body and effects just like other
    // private machines. Public data also exposes the selected hook by name.
    for (owner, symbol, public_index) in cleanups {
        let incomplete = || unavailable("the selected cleanup on its checked owner");
        let mut bodies = declarations
            .bodies
            .iter()
            .filter(|(candidate, _)| *candidate == symbol);
        let (Some((_, body)), None) = (bodies.next(), bodies.next()) else {
            return Err(incomplete());
        };
        let mut hooks = entries
            .iter()
            .filter(|(_, _, candidate, _, _)| candidate == body);
        let (Some((hook, identity, _, _, _)), None) = (hooks.next(), hooks.next()) else {
            return Err(incomplete());
        };
        let state = ast.items.state(
            *ast.items
                .state_handles(hook.states)
                .first()
                .ok_or_else(incomplete)?,
        );
        let [parameter] = ast.items.state_parameters(state.parameters) else {
            return Err(incomplete());
        };
        let reference = ast.items.state_parameter(*parameter).type_reference;
        let mut selections = module.types.structural_types.iter().filter_map(|record| {
            record.nominal_cleanup.as_ref().filter(|cleanup| {
                cleanup.cleanup_machine == Some(*body)
                    && cleanup.declaration.identity() == record.identity
            })
        });
        if syntax.resolved.type_symbol(&syntax.dense_index, reference) != Some(owner)
            || !matches!((selections.next(), selections.next()), (Some(_), None))
        {
            return Err(incomplete());
        }
        if let Some(index) = public_index {
            public_data[index].cleanup = Some(identity.clone());
        }
    }
    let build_handle =
        selected.rejoin_from_entries(candidates, |source| files.source_is_selected(source))?;
    let Item::Machine(machine) = ast.root_item(build_handle) else {
        return Err(unavailable("the executed Build machine"));
    };
    let (build_module, entry) = preparations::checked_program(build, selected)?;
    let build_file = files
        .file_at(machine.name.source_span())
        .ok_or_else(|| unavailable("the executed Build file"))?;
    let build_path = format!(
        "{}::{}",
        build_file.logical_filename().map_err(unavailable)?,
        machine.name.as_str(ast)
    );
    let build_identity = declarations::nominal_identity_from_parts(
        build_file,
        &build_path,
        input.sources().exact_toolchain_sources(),
    )?;
    if build_identity.owner != PackageReviewNominalOwner::Package(package) {
        return Err(unavailable("the reviewed package's own Build"));
    }
    callables::validate_body_effect_inventory(build_module, |_| false)?;
    let build_services = super::providers::reviewed_build_services(
        declarations,
        files,
        build_module,
        input.sources().exact_toolchain_sources(),
    )?;
    let build_inventory = callables::Inventory {
        module: build_module,
        services: &build_services,
        declarations,
        files,
    };
    callables.push(build_inventory.callable(
        machine,
        build_identity.clone(),
        PackagePolicyCallableRole::Build,
        entry,
        &[],
        None,
    )?);
    effect_roots.extend_from_slice(&retained);
    let mut reachable = reachable_from_retained(module, effect_roots);
    let mut checked_helpers = Vec::with_capacity(deferred_helpers.len());
    for instance in deferred_helpers {
        check_internal_helper(module, instance, &reviewed_services, &reachable)?;
        checked_helpers.push(instance);
    }
    // Arm 16: retain local private callback bodies referenced by admitted
    // callback applications so checked-provider callbacks are inventoried.
    let extra_callback_bodies =
        super::provider_review::boundary_applications::unretained_callback_body_machines(
            module,
            &retained,
            &checked_helpers,
        );
    for body_id in extra_callback_bodies {
        if !reachable.contains(&body_id) {
            reachable.push(body_id);
        }
        check_internal_helper(module, body_id, &reviewed_services, &reachable)?;
        checked_helpers.push(body_id);
    }
    callables::validate_body_effect_inventory(module, |id| retained.contains(&id))?;
    let inventory = callables::Inventory {
        module,
        services: &reviewed_services,
        declarations,
        files,
    };
    let mut public_retained_ids: Vec<semantic_vocabulary::MachineId> = Vec::new();
    let mut exported_bodies = Vec::new();
    for (machine, identity, body, owner_lifetimes, inherited) in entries {
        if module
            .interfaces
            .provider_exports
            .iter()
            .any(|export| export.members.iter().any(|member| member.machine == body))
        {
            exported_bodies.push((body, identity.clone()));
        }
        let role = if machine.is_public {
            public_retained_ids.push(body);
            PackagePolicyCallableRole::Public
        } else {
            PackagePolicyCallableRole::PrivateChecked
        };
        let inherited_ref = inherited
            .as_ref()
            .map(|(params, sig, owner, args)| (*params, *sig, owner.as_deref(), *args));
        callables.push(inventory.callable(
            machine,
            identity,
            role,
            body,
            owner_lifetimes,
            inherited_ref,
        )?);
    }
    for (machine, identity) in generic_public_entries {
        callables.push(inventory.public_generic_callable(machine, identity)?);
    }
    let mut public_operators = Vec::with_capacity(public_operator_entries.len());
    for (machine, identity) in public_operator_entries {
        public_operators.push(inventory.public_operator_shape(machine, identity)?);
    }
    public_operators.sort_by(|left, right| left.coordinate.cmp(&right.coordinate));
    let mut duplicate_paths: Vec<String> = Vec::new();
    for (index, callable) in callables.iter().enumerate() {
        if callables[index + 1..]
            .iter()
            .any(|other| other.identity == callable.identity)
            && !duplicate_paths.contains(&callable.identity.path)
        {
            duplicate_paths.push(callable.identity.path.clone());
        }
    }
    if !duplicate_paths.is_empty() {
        for callable in &mut callables {
            if duplicate_paths.contains(&callable.identity.path) {
                let params: Vec<&str> = callable
                    .parameters
                    .iter()
                    .map(|param| param.type_identity.canonical.as_str())
                    .collect();
                let result = callable
                    .return_type
                    .as_ref()
                    .map(|ty| ty.canonical.as_str())
                    .unwrap_or("unit");
                callable.identity.path = format!(
                    "{}#({})->({})",
                    callable.identity.path,
                    params.join(","),
                    result
                );
            }
        }
    }
    callables.sort_by(|left, right| left.identity.cmp(&right.identity));
    let policy = &checked.prepared.policy;
    // Native admission records errors on individual review inventories, even
    // when the executable provider plan itself was successfully selected.
    let review = providers
        .providers
        .package_review()
        .ok_or_else(|| unavailable("the checked target review inventories"))?;
    let bindings = review.bindings.as_ref().map_err(Clone::clone)?;
    let _calling = bindings.calling.as_ref().map_err(Clone::clone)?;
    let numeric = review.numeric.as_ref().map_err(Clone::clone)?;
    let candidates = review.provider_candidates.as_ref().map_err(Clone::clone)?;
    let selected_representations = super::opaque::selected_representations(
        declarations,
        files,
        package,
        &policy.representations,
        &candidates_by_conformance,
    )?;
    let review_ctx = super::providers::ProviderReviewContext {
        declarations,
        files,
        module,
        reviewed_services: &reviewed_services,
        build_identity: &build_identity,
        exact_toolchain_sources: input.sources().exact_toolchain_sources(),
        package,
        target,
    };
    let projected_native = super::provider_review::native_bindings::project(
        review_ctx,
        &selected_representations,
        providers,
    )?;
    let (mut selected_plans, _provided_services, extra_provider_boundaries) =
        super::providers::selected_provider_plans(
            review_ctx,
            checked,
            providers,
            &projected_native,
            &selected.callable_identity,
        )?;
    let (numeric_plans, numeric_boundaries) =
        super::providers::project_numeric_bindings(review_ctx, providers)?;
    merge_canonical_provider_plans(&mut selected_plans, numeric_plans)?;
    let projected_external = super::provider_review::external_supplies::project(
        review_ctx,
        providers,
        &projected_native,
        &selected_plans,
        &selected.callable_identity,
    )?;
    merge_canonical_provider_plans(&mut selected_plans, projected_external.extra_plans)?;
    if !projected_external.callables.is_empty() {
        callables.extend(projected_external.callables);
        callables.sort_by(|left, right| left.identity.cmp(&right.identity));
        if callables
            .windows(2)
            .any(|pair| pair[0].identity == pair[1].identity)
        {
            return Err(unavailable(
                "unique callable identities across external supplies",
            ));
        }
    }
    let exports = provider_exports(
        module,
        checked,
        declarations,
        &reviewed_services,
        &exported_bodies,
    )?;
    let mut provided_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = candidates
        .iter()
        .filter(|row| {
            selected_plans
                .iter()
                .any(|plan| plan.plan_name.as_str() == row.plan.as_ref())
        })
        .flat_map(|row| row.candidates.iter().map(|&(boundary, _)| boundary))
        .chain(projected_native.covered_boundaries.iter().copied())
        .chain(extra_provider_boundaries.iter().copied())
        .chain(numeric_boundaries.iter().copied())
        .chain(projected_external.covered_boundaries.iter().copied())
        .collect();
    provided_boundaries.sort_unstable();
    provided_boundaries.dedup();
    let all_candidates_covered = candidates.iter().all(|row| {
        selected_plans
            .iter()
            .any(|plan| plan.plan_name.as_str() == row.plan.as_ref())
    });
    let all_selections_covered = module
        .interfaces
        .provider_selections
        .iter()
        .all(|selection| {
            selection.target.as_ref() != target.target_name()
                || selection
                    .provider_package
                    .is_some_and(|owner| owner != package)
                || selected_plans.iter().any(|plan| {
                    plan.target.as_str() == selection.target.as_ref()
                        && module
                            .identities
                            .text(selection.provider_identity)
                            .is_some_and(|name| {
                                let schema_matches = module
                                    .identities
                                    .text(selection.schema_application)
                                    .is_some_and(|schema_text| {
                                        plan.schema_application
                                            .as_ref()
                                            .is_some_and(|app| app.canonical == schema_text)
                                            || plan.schema_declaration.path == schema_text
                                            || plan
                                                .schema_declaration
                                                .path
                                                .rsplit("::")
                                                .next()
                                                .is_some_and(|short| {
                                                    short
                                                        == schema_text
                                                            .split('<')
                                                            .next()
                                                            .unwrap_or(schema_text)
                                                            .rsplit("::")
                                                            .next()
                                                            .unwrap_or(schema_text)
                                                })
                                    });
                                name == plan.provider_type
                                    || plan
                                        .provider_type_declaration
                                        .as_ref()
                                        .is_some_and(|decl| decl.path == name)
                                    || (schema_matches
                                        && !plan.provider_type.is_empty()
                                        && name
                                            .split('<')
                                            .next()
                                            .unwrap_or(name)
                                            .rsplit("::")
                                            .next()
                                            == plan
                                                .provider_type
                                                .split('<')
                                                .next()
                                                .unwrap_or(&plan.provider_type)
                                                .rsplit("::")
                                                .next())
                            })
                })
                || (!module.interfaces.calling_policy_requests.is_empty()
                    && module
                        .identities
                        .text(selection.provider_identity)
                        .is_some_and(|provider_name| {
                            let short = provider_name.rsplit("::").next().unwrap_or(provider_name);
                            callables.iter().any(|callable| {
                                callable
                                    .identity
                                    .path
                                    .rsplit("::")
                                    .nth(1)
                                    .is_some_and(|owner| owner == short)
                            })
                        }))
        });
    let target_policy_native_count = policy
        .native_bindings
        .iter()
        .filter(|row| target_product.is_some_and(|selected| row.target == selected))
        .count();
    let target_native_supply_count = checked
        .prepared
        .native_supplies
        .iter()
        .filter(|row| {
            target_product.is_some_and(|selected| row.selection.target == selected)
                && row
                    .selection
                    .supplier_package
                    .is_none_or(|supplier| supplier == package)
        })
        .count();
    let covered_native_count =
        projected_native.covered_boundaries.len() + projected_native.covered_unused_generic_count;
    let all_native_bindings_covered = covered_native_count >= target_policy_native_count
        && covered_native_count >= target_native_supply_count;
    let mut reached_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = Vec::new();
    for body in &module.execution.unoptimized_behavior {
        for operation in &body.operations {
            if let terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation {
                boundary, ..
            } = operation
            {
                reached_boundaries.push(*boundary);
            }
        }
    }
    for body in &module.machines {
        for block in &body.blocks {
            for operation in &block.operations {
                if let Some(terminal_psi::ExternalReach::Boundary(boundary)) =
                    operation.kind.external_reach()
                {
                    reached_boundaries.push(boundary);
                }
            }
            if let Some((_, terminal_psi::ExternalReach::Boundary(boundary))) =
                block.terminator.external_reach()
            {
                reached_boundaries.push(boundary);
            }
        }
    }
    reached_boundaries.sort_unstable();
    reached_boundaries.dedup();
    let private_service_ids: Vec<semantic_vocabulary::ServiceId> = module
        .interfaces
        .services
        .iter()
        .filter_map(|service| {
            let owner_raw = declarations
                .service_owners
                .get((service.id.get() - 1) as usize)
                .copied()
                .flatten()?;
            let handle = declarations::unique_root_item_for_symbol(declarations, owner_raw)?;
            let Item::Trait(definition) = ast.root_item(handle) else {
                return None;
            };
            let file = files.file_at(definition.name.source_span())?;
            (!definition.is_public && !file.origin.is_toolchain()).then_some(service.id)
        })
        .collect();
    let has_unprojected_provider_candidates =
        module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| {
                let owned_locally = candidate
                    .source_candidate_package_identity
                    .is_none_or(|owner| owner == package);
                let private_boundary = module
                    .boundary_machine(candidate.boundary)
                    .and_then(|header| header.owning_service)
                    .is_some_and(|service_id| private_service_ids.contains(&service_id));
                owned_locally
                    && private_boundary
                    && reached_boundaries
                        .binary_search(&candidate.boundary)
                        .is_ok()
                    && !provided_boundaries.contains(&candidate.boundary)
                    && !retained.contains(&candidate.candidate)
            });
    let has_unprojected_active_providers = checked
        .prepared
        .providers
        .iter()
        .chain(checked.prepared.default_providers.iter())
        .any(|selection| {
            let active_for_target = selection.target.is_none()
                || target_product.is_some_and(|selected| selection.target == Some(selected));
            if !active_for_target {
                return false;
            }
            let is_local_selection = declarations
                .unique_item_for_symbol(selection.provider.symbol)
                .is_some_and(|handle| {
                    matches!(ast.root_item(handle), Item::Conformance(item)
                        if item.alias.as_ref().and_then(|alias| files.file_at(alias.source_span()))
                            .is_some_and(|file| file.package_identity == Some(package)))
                });
            if !is_local_selection {
                return false;
            }
            let boundary_reached = module
                .interfaces
                .services
                .iter()
                .zip(declarations.service_owners.iter())
                .any(|(service, owner)| {
                    *owner == Some(selection.subject.symbol.raw())
                        && reached_boundaries.iter().any(|&boundary| {
                            module.boundary_machine(boundary).is_some_and(|decl| {
                                decl.published_service_ceiling.contains(&service.id)
                            })
                        })
                });
            if !boundary_reached {
                return false;
            }
            // A generic boundary trait with no local invocations produces no target
            // provider plans in this package's own TerminalModule; monomorphic
            // selections must still produce a reviewed plan.
            let is_generic_boundary_trait = declarations
                .unique_item_for_symbol(selection.subject.symbol)
                .is_some_and(|handle| {
                    matches!(
                        ast.root_item(handle),
                        Item::Trait(definition)
                            if definition.is_boundary
                                && !definition.type_parameters.is_empty()
                    )
                });
            if is_generic_boundary_trait {
                return false;
            }
            let selection_short_subject = selection
                .subject
                .path
                .split('<')
                .next()
                .unwrap_or(&selection.subject.path)
                .rsplit("::")
                .next()
                .unwrap_or(&selection.subject.path);
            let selection_short_provider = selection
                .provider
                .path
                .split('<')
                .next()
                .unwrap_or(&selection.provider.path)
                .rsplit("::")
                .next()
                .unwrap_or(&selection.provider.path);
            !selected_plans.iter().any(|plan| {
                let schema_matches = plan.schema_declaration.path.as_str()
                    == selection.subject.path.as_ref()
                    || plan
                        .schema_declaration
                        .path
                        .rsplit("::")
                        .next()
                        .is_some_and(|short| short == selection_short_subject)
                    || (selection.subject.application.is_some()
                        && plan
                            .schema_application
                            .as_ref()
                            .map(|app| app.canonical.as_str())
                            == selection.subject.application.as_deref());
                let provider_matches = plan.provider_type.as_str()
                    == selection.provider.path.as_ref()
                    || plan
                        .provider_type
                        .split('<')
                        .next()
                        .unwrap_or(&plan.provider_type)
                        .rsplit("::")
                        .next()
                        .is_some_and(|short| short == selection_short_provider)
                    || plan.provider_type_declaration.as_ref().is_some_and(|decl| {
                        decl.path.as_str() == selection.provider.path.as_ref()
                            || decl
                                .path
                                .rsplit("::")
                                .next()
                                .is_some_and(|short| short == selection_short_provider)
                    });
                schema_matches && provider_matches
            })
        });
    let boundary_implementations: Vec<
        terminal_semantics::callable_values::CallableBoundaryImplementation,
    > = candidates
        .iter()
        .filter(|row| {
            selected_plans
                .iter()
                .any(|plan| plan.plan_name.as_str() == row.plan.as_ref())
        })
        .flat_map(|row| {
            row.candidates.iter().map(|&(boundary, machine)| {
                terminal_semantics::callable_values::CallableBoundaryImplementation {
                    boundary,
                    machine,
                }
            })
        })
        .collect();
    let is_reviewed_machine = |id: semantic_vocabulary::MachineId| -> bool {
        retained.contains(&id) || checked_helpers.contains(&id)
    };

    let origins = std::cell::LazyCell::new(|| {
        let program = terminal_semantics::callable_values::terminal_callable_values(module)?
            .with_boundary_implementations(&boundary_implementations)?;
        let mut called_internally: Vec<semantic_vocabulary::MachineId> = Vec::new();
        for body in &module.machines {
            for block in &body.blocks {
                for operation in &block.operations {
                    match operation.kind.external_reach() {
                        Some(terminal_psi::ExternalReach::Machine(callee)) => {
                            called_internally.push(callee);
                        }
                        Some(terminal_psi::ExternalReach::Boundary(boundary)) => {
                            for binding in &boundary_implementations {
                                if binding.boundary == boundary {
                                    called_internally.push(binding.machine);
                                }
                            }
                        }
                        Some(
                            terminal_psi::ExternalReach::InstructionService(_)
                            | terminal_psi::ExternalReach::ComputedCall,
                        )
                        | None => {}
                    }
                }
                if let Some((_, terminal_psi::ExternalReach::Machine(callee))) =
                    block.terminator.external_reach()
                {
                    called_internally.push(callee);
                }
            }
        }
        called_internally.sort_unstable();
        called_internally.dedup();
        let roots: Vec<semantic_vocabulary::MachineId> = retained
            .iter()
            .copied()
            .filter(|id| {
                public_retained_ids.contains(id) || called_internally.binary_search(id).is_err()
            })
            .collect();
        let reachable = terminal_semantics::callable_values::reachable_callable_invocations(
            &program,
            roots.iter().copied(),
        )?;
        Ok::<_, String>((program, reachable, called_internally))
    });
    // Non-deployed declarations remain in the package inventory. They may
    // account for a source call only when Build checked that exact boundary
    // exclusively for other targets and its entire service reach is reviewed.
    // Never add them to the selected plans or executable supply counts.
    let mut inventoried_boundaries = provided_boundaries.clone();
    for &boundary in &reached_boundaries {
        if provided_boundaries.binary_search(&boundary).is_ok() {
            continue;
        }
        let inactive_native =
            checked.declared_only_for_other_targets(target.target_name(), boundary);
        if !inactive_native
            && !has_reviewed_other_target_provider(
                module,
                boundary,
                target.target_name(),
                &is_reviewed_machine,
            )
        {
            continue;
        }
        let header = module
            .boundary_machine(boundary)
            .ok_or_else(|| unavailable("the retained native boundary"))?;
        let owner = header
            .owning_service
            .ok_or_else(|| unavailable("the retained native service"))?;
        if header.declaration.is_none()
            || (inactive_native && module.boundary_calling_abi(boundary).is_err())
            || !header.published_synchronous_entries.is_empty()
            || !std::iter::once(owner)
                .chain(header.fixed_service_reach.iter().copied())
                .chain(header.published_service_ceiling.iter().copied())
                .all(|id| reviewed_services.iter().any(|service| service.id == id))
        {
            return Err(unavailable(
                "the retained native declaration and service reach",
            ));
        }
        inventoried_boundaries.push(boundary);
    }
    inventoried_boundaries.sort_unstable();
    inventoried_boundaries.dedup();
    // Psi inventory admission has matched each registration to a unique
    // binder and proved body. Require both ends in this policy, and the
    // exact target binder for every deployed registrar.
    let callbacks_covered = module
        .interfaces
        .callback_applications
        .iter()
        .all(|application| {
            let Some(registrar) = module.machine(application.registrar_machine) else {
                return false;
            };
            let Some(operation) = registrar
                .operations()
                .find(|operation| operation.id == application.registrar)
            else {
                return false;
            };
            let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                return false;
            };
            if !is_reviewed_machine(registrar.id) {
                return false;
            }
            let body_is_dependency_owned = module
                .identities
                .text(application.body.machine.identity())
                .is_some_and(|raw| {
                    super::authority_review::unsafe_authority::parse_nominal_identity_or_package(
                        package, raw,
                    )
                    .owner
                        != PackageReviewNominalOwner::Package(package)
                });
            let body_covered = body_is_dependency_owned
                || module.machines.iter().any(|body| {
                    body.declaration.as_ref() == Some(&application.body)
                        && is_reviewed_machine(body.id)
                });
            if !body_covered {
                return false;
            }
            if inventoried_boundaries.binary_search(&boundary).is_err() {
                let dependency_owned_boundary = module
                    .boundary_machine(boundary)
                    .and_then(|header| header.owning_service)
                    .and_then(|service_id| {
                        reviewed_services
                            .iter()
                            .find(|service| service.id == service_id)
                    })
                    .is_some_and(|service| {
                        service.identity.owner() != PackageReviewNominalOwner::Package(package)
                    });
                return dependency_owned_boundary
                    && reviewed_boundary(
                        module,
                        boundary,
                        &inventoried_boundaries,
                        &reviewed_services,
                        &private_service_ids,
                    );
            }
            if checked.declared_only_for_other_targets(target.target_name(), boundary) {
                return true;
            }
            projected_native
                .callback_slots
                .iter()
                .any(|(registrar, ordinal, requirement)| {
                    *registrar == boundary
                        && *ordinal == application.static_machine_ordinal
                        && **requirement == *application.requirement
                })
                || super::provider_review::boundary_applications::checked_provider_callback_slot_covered(
                    module,
                    &selected_plans,
                    &provided_boundaries,
                    application,
                    boundary,
                )
        });
    // Exclusions constrain executable admission without narrowing the package's
    // callable ceilings. Account for the published choices and join each service
    // to its exact checked owner (including applied generic boundary services and
    // unreached boundary traits), never to a matching display name.
    let excluded_service_covered = |owner: u32| -> bool {
        let mut reviewed_matches = reviewed_services.iter().filter(|service| {
            let index = (service.id.get() - 1) as usize;
            declarations.service_owners.get(index) == Some(&Some(owner))
        });
        if let Some(first) = reviewed_matches.next() {
            let all_same_declaration = reviewed_matches.all(|other| {
                other.identity.declaration == first.identity.declaration
                    && (first.identity.application.is_some()
                        || other.identity.application.is_some())
            });
            return all_same_declaration
                && declarations
                    .unique_item_for_raw_symbol(owner)
                    .is_some_and(|handle| {
                        matches!(
                            syntax.ast.root_item(handle),
                            Item::Trait(definition) if definition.is_boundary
                        )
                    });
        }
        declarations
            .unique_item_for_raw_symbol(owner)
            .is_some_and(|handle| {
                matches!(
                    syntax.ast.root_item(handle),
                    Item::Trait(definition)
                        if definition.is_boundary
                            && declarations::selected_file_at(files, definition.name.source_span())
                                .is_some()
                )
            })
    };
    let exclusions_covered = checked.retains_behavior_exclusions(target.target_name())
        && policy.exclusions.iter().all(|exclusion| {
            use source_compiler::compile_product::SideTableBehaviorExclusionKind;
            match &exclusion.kind {
                SideTableBehaviorExclusionKind::Service { symbol, .. } => {
                    excluded_service_covered(symbol.raw())
                }
                SideTableBehaviorExclusionKind::CrashCause(_)
                | SideTableBehaviorExclusionKind::PhysicalAuthorityClass(_) => true,
            }
        });
    let native_export_machines_covered = policy.native_export_machines.iter().all(|exported| {
        let declared_machine =
            if let Some(handle) = declarations.unique_item_for_symbol(exported.symbol) {
                matches!(
                    syntax.ast.root_item(handle),
                    Item::Machine(machine) if !machine.bodyless && !machine.boundary
                )
            } else if let Some((owner_handle, ordinal)) =
                declarations.conformance_member_location_for_raw_symbol(exported.symbol.raw())
            {
                matches!(
                    syntax.ast.root_item(owner_handle),
                    Item::Conformance(conformance)
                        if matches!(
                            syntax
                                .ast
                                .items
                                .conformance_members(conformance.members)
                                .get(ordinal),
                            Some(syntax_trees::item::ConformanceMember::Machine(machine))
                                if !machine.bodyless && !machine.boundary
                        )
                )
            } else {
                false
            };
        if !declared_machine {
            return false;
        }
        let mut matched_bodies = declarations
            .bodies
            .iter()
            .filter(|(candidate, _)| *candidate == exported.symbol.raw());
        let Some((_, first_body)) = matched_bodies.next() else {
            return false;
        };
        is_reviewed_machine(*first_body)
            && matched_bodies.all(|(_, body)| is_reviewed_machine(*body))
    });
    let native_export_constants_covered = policy.native_export_constants.iter().all(|exported| {
        declarations
            .unique_item_for_symbol(exported.symbol)
            .is_some_and(|handle| {
                matches!(
                    syntax.ast.root_item(handle),
                    Item::Const(constant)
                        if declarations::selected_file_at(
                            files,
                            constant.declaration.name.source_span(),
                        )
                        .is_some()
                )
            })
    });
    let installed_interrupts_covered =
        installed_interrupt_registrations_covered(module, &reviewed_services, &is_reviewed_machine);
    // Fail closed on any inventory category that this side-table policy projection
    // does not yet emit into `PackagePolicyBaseline`, so nothing silently drops out.
    let target_external_provider_count = module
        .interfaces
        .external_providers
        .iter()
        .filter(|row| external_provider_applies_to_target(row, target.target_name()))
        .count();
    let provider_instance_requirements_ok =
        super::provider_review::boundary_applications::verify_provider_instance_requirements(
            module,
            &selected_plans,
        )
        .is_ok();
    let default_provider_paths: Vec<&str> = checked
        .prepared
        .default_providers
        .iter()
        .map(|selection| selection.provider.path.as_ref())
        .collect();
    let projected_boundary_apps =
        super::provider_review::boundary_applications::project_boundary_applications(
            module,
            package,
            target,
            &selected_plans,
            &callables,
            &public_operators,
            &default_provider_paths,
        );
    let boundary_applications_ok = projected_boundary_apps.is_ok();
    let unsupported = [
        (
            numeric_boundaries.len() != numeric.len(),
            "target numeric bindings",
        ),
        (!all_candidates_covered, "checked provider candidates"),
        (!all_selections_covered, "published provider selections"),
        (
            has_unprojected_provider_candidates,
            "published provider candidates",
        ),
        (!exclusions_covered, "exclusions"),

        (!all_native_bindings_covered, "native bindings"),
        (!native_export_machines_covered, "native export machines"),
        (!native_export_constants_covered, "native export constants"),
        (has_unprojected_active_providers, "providers"),
        (
            projected_external.accounted_count != target_external_provider_count,
            "external providers",
        ),
        (
            !provider_instance_requirements_ok,
            "provider instance requirements",
        ),
        (
            !boundary_applications_ok && !module.interfaces.boundary_application_candidates.is_empty(),
            "boundary application candidates",
        ),
        (
            !boundary_applications_ok && !module.interfaces.boundary_application_demands.is_empty(),
            "boundary application demands",
        ),
        (
            !installed_interrupts_covered,
            "installed interrupt registrations",
        ),
        (
            !callbacks_covered,
            "callback applications",
        ),
        (
            // The prelude installs unused Build boundary declarations into every
            // program. An invocation, including one removed by optimization,
            // requires its own checked policy evidence.
            // Effect-free numeric intrinsics, checked boundaries owned by a
            // reviewed selected provider plan, resolved indirect calls, and
            // contractual static-callback-parameter deferred reach are admitted;
            // all other boundary and genuinely unresolved computed calls remain
            // fail-closed.
            module.execution.unoptimized_behavior.iter().any(|body| {
                body.operations.iter().any(|operation| {
                    matches!(
                        operation,
                        terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation { boundary, .. }
                            if !reviewed_boundary(module, *boundary, &inventoried_boundaries, &reviewed_services, &private_service_ids)
                    )
                })
            }) || module.machines.iter().any(|body| {
                body.blocks.iter().any(|block| {
                    block.operations.iter().any(|operation| {
                        if let Some(call) = operation.kind.callable_invocation() {
                            // Both ends need complete policy rows (or checked private helper
                            // coverage). Unknown selections and unbound runtime callable inputs
                            // remain fail-closed; declared static callback parameters with
                            // contractual deferred reach are admitted.
                            if !is_reviewed_machine(body.id) {
                                return true;
                            }
                            let Ok((program, reachable, called_internally)) = origins.as_ref() else {
                                return true;
                            };
                            let is_dead_private = !public_retained_ids.contains(&body.id)
                                && called_internally.binary_search(&body.id).is_err()
                                && !module
                                    .execution
                                    .callables
                                    .descriptors
                                    .iter()
                                    .any(|desc| desc.machine == body.id)
                                && !boundary_implementations
                                    .iter()
                                    .any(|binding| binding.machine == body.id);
                            match reachable.operation(body.id, operation.id) {
                                Ok(Some(reached)) => {
                                    if is_dead_private && reached.selected_machines.is_empty() {
                                        return false;
                                    }
                                    if reached.targets_are_resolved() {
                                        return reached
                                            .selected_machines
                                            .iter()
                                            .any(|&target| !is_reviewed_machine(target));
                                    }
                                    return !super::provider_review::boundary_applications::is_contractual_deferred_callback_call(
                                        module,
                                        package,
                                        body,
                                        operation.static_reach_binding,
                                        &reached.selected_machines,
                                        &callables,
                                        &is_reviewed_machine,
                                    );
                                }
                                Err(_) => return true,
                                Ok(None) => {}
                            }
                            return program
                                .closed_descriptors(body.id, call.callee, call.contract)
                                .is_none_or(|targets| {
                                    targets.iter().any(|id| {
                                        module
                                            .execution
                                            .callables
                                            .descriptor(*id)
                                            .is_none_or(|target| !is_reviewed_machine(target.machine))
                                    })
                                });
                        }
                        unreviewed_reach(module, operation.kind.external_reach(), &inventoried_boundaries, &reviewed_services, &private_service_ids)
                    }) || unreviewed_reach(
                        module,
                        block.terminator.external_reach().map(|(_, reach)| reach),
                        &inventoried_boundaries,
                        &reviewed_services,
                        &private_service_ids,
                    )
                })
            }),
            "boundary and indirect calls",
        ),

    ]
    .into_iter()
    .filter_map(|(present, name)| present.then_some(name))
    .collect::<Vec<_>>();
    if !unsupported.is_empty() {
        return Err(unavailable(format!(
            "the complete inventory of {}",
            unsupported.join(", ")
        )));
    }
    let projected_boundary_apps = projected_boundary_apps?;
    public_data.sort_by(|left, right| left.identity.cmp(&right.identity));
    public_domains.sort_by(|left, right| left.identity.cmp(&right.identity));
    super::domains::populate_domain_uses(
        declarations,
        files,
        input.sources().exact_toolchain_sources(),
        package,
        &mut public_domains,
        &callables,
    )?;
    public_traits.sort_by(|left, right| left.identity.cmp(&right.identity));
    opaque.sort();
    consts.sort_by(|left, right| left.identity.cmp(&right.identity));
    candidates_by_conformance
        .sort_by(|left, right| left.conformance.identity.cmp(&right.conformance.identity));
    public_conformances.extend(
        candidates_by_conformance
            .iter()
            .map(|candidate| candidate.conformance.clone()),
    );
    public_conformances.sort_by(|left, right| left.identity.cmp(&right.identity));
    public_mathematical_definitions.sort_by(|left, right| left.identity.cmp(&right.identity));
    type_aliases.sort_by(|left, right| left.identity.cmp(&right.identity));
    let public_api = PackagePolicyPublicApi {
        traits: public_traits,
        conformances: public_conformances,
        domains: public_domains,
        propositions: Vec::new(),
        mathematical_definitions: public_mathematical_definitions,
        consts,
        operators: public_operators,
        data: public_data,
        type_aliases,
    };
    let terminal_permission_services =
        super::authority_review::terminal_permissions::project_terminal_permissions(
            module,
            providers.providers.plans().plans(),
            &reviewed_services,
            inputs.accepted_semantic_bindings(),
            target,
        )?;
    let semantic_binding_candidates =
        super::authority_review::terminal_permissions::discover_semantic_binding_candidates(
            module,
            providers.providers.plans().plans(),
            &reviewed_services,
            package,
        );
    let mut policy = PackagePolicyBaseline {
        schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
        package,
        target,
        public_api,
        callables: PackagePolicyCallables {
            package,
            target,
            callables,
        },
        selected_providers: PackagePolicySelectedProviders {
            package,
            target,
            plans: selected_plans,
            boundary_grants: super::providers::boundary_grants(
                declarations,
                files,
                &policy.grants,
                input.sources().exact_toolchain_sources(),
                package,
            )?,
            exports,
            families: projected_boundary_apps.families,
        },
        terminal_permissions: PackagePolicyTerminalPermissions {
            package,
            target,
            services: terminal_permission_services,
        },
        representation: PackagePolicyRepresentation {
            package,
            target: representation_target(target)?,
            declarations: opaque,
            producer_availability: candidates_by_conformance,
            selected_availability: selected_representations,
            demands: projected_native.representation_demands,
        },
        native_bindings: projected_native.bindings,
        external_supplies: projected_external.supplies,
        dangerous_capabilities: Vec::new(),
        slack_uses: Vec::new(),
        semantic_dependencies: Vec::new(),
        boundary_applications: PackagePolicyBoundaryApplications {
            demands: projected_boundary_apps.demands,
            realizations: projected_boundary_apps.realizations,
        },
        service_audits: Vec::new(),
        restricted_build_requests: input
            .restricted_build_requests
            .iter()
            .map(PackagePolicyRestrictedBuildRequest::from)
            .collect(),
        component_assumptions: providers.component_assumptions.clone(),
    };

    let unsafe_service_atoms: Vec<_> = checked
        .unsafe_services()
        .iter()
        .filter_map(|(service_id, atom)| atom.map(|atom| (service_id, atom)))
        .collect();
    let service_classes =
        classify_reviewed_service_authorities(&reviewed_services, &unsafe_service_atoms);
    policy.apply_service_classes(&service_classes);
    let audited_services = reviewed_service_audits(
        checked,
        declarations,
        files,
        input.sources().exact_toolchain_sources(),
    )?;
    if !audited_services.is_empty() {
        policy.apply_service_audit_policy(&audited_services);
    }
    policy.validate_canonical_structure().map_err(unavailable)?;
    let mut enabled_atoms: Vec<_> = build.enabled_unsafe_atoms.iter().copied().collect();
    enabled_atoms.sort_unstable();
    enabled_atoms.dedup();
    let mut unsafe_uses = Vec::new();
    for body in &module.machines {
        let mut origins = Vec::new();
        for operation in body.operations() {
            match terminal_semantics::storage::native_borrows::required_authority(module, operation)
            {
                Ok(Some((name, atoms))) => {
                    origins.push(super::ReviewedUnsafeOrigin::NativeOperation {
                        id: operation.id,
                        name,
                        atoms,
                    });
                }
                Ok(None) => {}
                Err(message) => return Err(unavailable(message)),
            }
        }
        if !origins.is_empty() {
            let name = body
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                .ok_or_else(|| unavailable("the callable identity of a native borrow use"))?;
            unsafe_uses.push(super::ReviewedUnsafeUse {
                callable:
                    super::authority_review::unsafe_authority::parse_nominal_identity_or_package(
                        package, name,
                    ),
                origins,
                paths: Vec::new(),
            });
        }
    }

    if !unsafe_service_atoms.is_empty() {
        for boundary in &module.interfaces.boundary_machines {
            let mut atoms: Vec<_> = boundary
                .published_service_ceiling
                .iter()
                .filter_map(|&service_id| {
                    unsafe_service_atoms
                        .iter()
                        .find_map(|&(id, atom)| (id == service_id).then_some(atom))
                })
                .collect();
            if !atoms.is_empty() {
                atoms.sort_unstable();
                atoms.dedup();
                let callable = reviewed_boundary_nominal_identity(
                    module,
                    package,
                    boundary.id,
                    &reviewed_services,
                )?;
                unsafe_uses.push(super::ReviewedUnsafeUse {
                    callable,
                    origins: vec![super::ReviewedUnsafeOrigin::BoundaryContract { atoms }],
                    paths: Vec::new(),
                });
            }
        }
    }
    super::authority_review::unsafe_authority::attach_admitted_paths_resolved(
        &review.admitted_paths,
        &mut unsafe_uses,
        |callable| match callable {
            semantic_vocabulary::TargetMachineCallable::Machine(id) => module
                .machine(id)
                .and_then(|body| body.declaration.as_ref())
                .and_then(|decl| module.identities.text(decl.machine.identity()))
                .map(|raw| {
                    super::authority_review::unsafe_authority::parse_nominal_identity_or_package(
                        package, raw,
                    )
                }),
            semantic_vocabulary::TargetMachineCallable::Boundary(id) => {
                reviewed_boundary_nominal_identity(module, package, id, &reviewed_services).ok()
            }
        },
    )?;
    unsafe_uses.sort_by(|left, right| left.callable.cmp(&right.callable));
    let unsafe_dependencies = reviewed_unsafe_dependencies(inputs, module, &unsafe_service_atoms);
    let native_execution = reviewed_native_execution(
        module,
        package,
        &reviewed_services,
        &unsafe_service_atoms,
        &public_retained_ids,
    )?;
    Ok((
        policy,
        ReviewedUnsafeAuthority {
            enabled: enabled_atoms,
            uses: unsafe_uses,
            dependencies: unsafe_dependencies,
        },
        native_execution,
        selected.callable_identity.clone(),
        semantic_binding_candidates,
    ))
}

fn core_dangerous_authority_class(
    identity: &PackageReviewServiceIdentity,
) -> Option<PackageReviewDangerousAuthorityClass> {
    if !matches!(
        identity.declaration.owner,
        PackageReviewNominalOwner::ToolchainSource(_)
    ) || identity.application.is_some()
    {
        return None;
    }
    let leaf = identity
        .declaration
        .path
        .rsplit("::")
        .next()
        .unwrap_or(identity.declaration.path.as_str());
    match leaf {
        "FilesystemContentRead"
        | "FilesystemContentWrite"
        | "FilesystemMetadataQuery"
        | "FilesystemMetadataMutation"
        | "DirectoryEnumeration"
        | "FilesystemNamespaceMutation" => Some(PackageReviewDangerousAuthorityClass::Filesystem),
        "MachineControl" => Some(PackageReviewDangerousAuthorityClass::MachineControl),
        "PortIo" => Some(PackageReviewDangerousAuthorityClass::PortIo),
        "InterruptControl" => Some(PackageReviewDangerousAuthorityClass::InterruptControl),
        "InterruptEntry" => Some(PackageReviewDangerousAuthorityClass::InterruptEntry),
        "RootMemoryAccess" => Some(PackageReviewDangerousAuthorityClass::RootMemory),
        "StandardInput" | "StandardOutput" | "StandardError" | "ProcessArguments" => {
            Some(PackageReviewDangerousAuthorityClass::Process)
        }
        "Network" => Some(PackageReviewDangerousAuthorityClass::Network),
        "NativeImageLoad" => Some(PackageReviewDangerousAuthorityClass::NativeImageLoad),
        _ => None,
    }
}

fn classify_reviewed_service_authorities(
    reviewed_services: &[super::services::ReviewedService],
    unsafe_service_atoms: &[(
        semantic_vocabulary::ServiceId,
        language_core::core_vocabulary::UnsafeAtom,
    )],
) -> Vec<(
    PackageReviewServiceIdentity,
    PackageReviewDangerousAuthorityClass,
)> {
    let mut classes = Vec::new();
    for service in reviewed_services {
        if let Some(class) = core_dangerous_authority_class(&service.identity) {
            classes.push((service.identity.clone(), class));
        }
        if unsafe_service_atoms.iter().any(|&(id, atom)| {
            id == service.id
                && atom == language_core::core_vocabulary::UnsafeAtom::ForeignCodeExecution
        }) {
            classes.push((
                service.identity.clone(),
                PackageReviewDangerousAuthorityClass::ForeignCodeExecution,
            ));
        }
    }
    classes
}

fn reviewed_service_audits(
    checked: &ReviewedProduct,
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<Vec<PackageReviewServiceIdentity>, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let admitted_symbols = &checked.prepared.policy.declarations.service_audits;
    let mut audited = Vec::with_capacity(admitted_symbols.len());
    for &symbol in admitted_symbols {
        let handle = declarations::unique_root_item_for_symbol(declarations, symbol.raw())
            .ok_or_else(|| unavailable("a registered service audit declaration"))?;
        let Item::Trait(definition) = ast.root_item(handle) else {
            return Err(unavailable("a registered service audit declaration"));
        };
        let file = declarations::selected_file_at(files, definition.name.source_span())
            .ok_or_else(|| unavailable("a registered service audit declaration"))?;
        let declaration = declarations::service_trait_nominal_identity(
            file,
            definition.name.as_str(ast),
            exact_toolchain_sources,
        )?;
        audited.push(PackageReviewServiceIdentity {
            declaration,
            application: None,
        });
    }
    audited.sort();
    audited.dedup();
    Ok(audited)
}

fn reviewed_unsafe_dependencies(
    inputs: &PackageCompilationInputs,
    module: &terminal_psi::TerminalModule,
    unsafe_service_atoms: &[(
        semantic_vocabulary::ServiceId,
        language_core::core_vocabulary::UnsafeAtom,
    )],
) -> Vec<super::ReviewedUnsafeDependency> {
    let mut dependencies = Vec::new();
    for acquisition in inputs.dependency_acquisitions() {
        let package_compilation::build_declarations::BuildRequest::Dependency {
            purpose,
            alias,
            max_reach,
            ..
        } = &acquisition.request
        else {
            continue;
        };
        if !purpose.is_product() {
            continue;
        }
        let alias = alias.as_ref().map_or_else(
            || {
                inputs
                    .package_name(acquisition.package)
                    .unwrap_or("")
                    .to_owned()
            },
            |name| name.as_str().to_owned(),
        );
        let mut admits = Vec::new();
        for &(service_id, atom) in unsafe_service_atoms {
            if let Some(service_text) = module
                .service(service_id)
                .and_then(|decl| module.identities.text(decl.identity))
                && max_reach.admits(service_text)
            {
                admits.push(atom);
            }
        }
        for service in max_reach
            .services()
            .chain(max_reach.deferred_service_paths())
        {
            for atom in language_core::core_vocabulary::UnsafeAtom::ALL {
                if service == atom.name()
                    || service.ends_with(&format!("::{}", atom.name()))
                    || service.contains(&format!("path\\({}\\)", atom.name()))
                    || service.contains(&format!("path({})", atom.name()))
                {
                    admits.push(atom);
                }
            }
        }
        admits.sort_unstable();
        admits.dedup();
        dependencies.push(super::ReviewedUnsafeDependency {
            alias: alias.into(),
            target: acquisition.package,
            admits,
        });
    }
    dependencies.sort_by(|left, right| {
        left.alias
            .cmp(&right.alias)
            .then_with(|| left.target.cmp(&right.target))
    });
    dependencies
}

fn reviewed_native_execution(
    module: &terminal_psi::TerminalModule,
    package: semantic_vocabulary::PackageKeyIdentity,
    reviewed_services: &[super::services::ReviewedService],
    unsafe_service_atoms: &[(
        semantic_vocabulary::ServiceId,
        language_core::core_vocabulary::UnsafeAtom,
    )],
    public_roots: &[semantic_vocabulary::MachineId],
) -> Result<ReviewedNativeExecution, Vec<Diagnostic>> {
    use semantic_vocabulary::ServiceId;
    let load_roots: Vec<ServiceId> = reviewed_services
        .iter()
        .filter(|service| {
            core_dangerous_authority_class(&service.identity)
                == Some(PackageReviewDangerousAuthorityClass::NativeImageLoad)
        })
        .map(|service| service.id)
        .collect();
    let (load_services, foreign_services) =
        super::authority_review::native_execution::classify_native_execution_services(
            module,
            load_roots,
            unsafe_service_atoms,
        )?;
    if load_services.is_empty() && foreign_services.is_empty() {
        return Ok(ReviewedNativeExecution::default());
    }
    let mut operations = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        let loads_native_image = boundary
            .published_service_ceiling
            .iter()
            .any(|id| load_services.contains(id));
        let executes_foreign_code = boundary
            .published_service_ceiling
            .iter()
            .any(|id| foreign_services.contains(id));
        if !loads_native_image && !executes_foreign_code {
            continue;
        }
        let callable =
            reviewed_boundary_nominal_identity(module, package, boundary.id, reviewed_services)?;
        let mut call_paths = Vec::new();
        for &root in public_roots {
            if let Some(path) =
                shortest_callable_path(module, package, reviewed_services, root, boundary.id)?
            {
                call_paths.push(path);
            }
        }
        call_paths.sort();
        call_paths.dedup();
        operations.push(super::ReviewedNativeExecutionOperation {
            callable,
            loads_native_image,
            executes_foreign_code,
            call_paths,
        });
    }
    operations.sort_by(|left, right| left.callable.cmp(&right.callable));
    Ok(ReviewedNativeExecution { operations })
}

fn unwrap_nominal_path(identity: &str) -> &str {
    let identity = if let Some(rest) = identity.strip_prefix("package:")
        && let Some((digest, tail)) = rest.split_once("::")
        && digest.len() == 64
        && digest.bytes().all(|byte| byte.is_ascii_hexdigit())
    {
        tail
    } else {
        identity
    };
    if let Some((_, tail)) = identity.split_once(",path(")
        && let Some(inner) = tail.strip_suffix("))")
    {
        return inner;
    }
    identity
}

fn reviewed_boundary_nominal_identity(
    module: &terminal_psi::TerminalModule,
    package: semantic_vocabulary::PackageKeyIdentity,
    boundary_id: semantic_vocabulary::BoundaryMachineId,
    reviewed_services: &[super::services::ReviewedService],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let boundary = module
        .boundary_machine(boundary_id)
        .ok_or_else(|| unavailable("the boundary identity of a native execution operation"))?;
    let raw_name = module
        .identities
        .text(boundary.identity)
        .ok_or_else(|| unavailable("the boundary identity of a native execution operation"))?;
    let unwrapped = unwrap_nominal_path(raw_name);
    if let Some(owning_service) = boundary.owning_service
        && let Some(service) = reviewed_services
            .iter()
            .find(|service| service.id == owning_service)
        && let Some((file_prefix, _)) = service.identity.declaration.path.rsplit_once("::")
        && !unwrapped.starts_with(file_prefix)
    {
        return Ok(PackageReviewNominalIdentity {
            owner: service.identity.declaration.owner,
            path: format!("{file_prefix}::{unwrapped}"),
        });
    }
    Ok(PackageReviewNominalIdentity {
        owner: PackageReviewNominalOwner::Package(package),
        path: unwrapped.to_owned(),
    })
}

fn shortest_callable_path(
    module: &terminal_psi::TerminalModule,
    package: semantic_vocabulary::PackageKeyIdentity,
    reviewed_services: &[super::services::ReviewedService],
    root: semantic_vocabulary::MachineId,
    target: semantic_vocabulary::BoundaryMachineId,
) -> Result<Option<Vec<PackageReviewNominalIdentity>>, Vec<Diagnostic>> {
    use semantic_vocabulary::TargetMachineCallable;
    use std::collections::VecDeque;
    let mut visited = vec![TargetMachineCallable::Machine(root)];
    let mut parents: Vec<Option<usize>> = vec![None];
    let mut queue = VecDeque::new();
    queue.push_back(0usize);
    let mut found = None;
    while let Some(index) = queue.pop_front() {
        let TargetMachineCallable::Machine(machine_id) = visited[index] else {
            continue;
        };
        let Some(body) = module.machine(machine_id) else {
            continue;
        };
        let mut next_nodes = Vec::new();
        for call in body.module_invocations() {
            next_nodes.push(TargetMachineCallable::Machine(call.inputs.callee));
        }
        for call in body.boundary_invocations() {
            next_nodes.push(TargetMachineCallable::Boundary(call.boundary));
        }
        for block in &body.blocks {
            match block.terminator.external_reach() {
                Some((_, terminal_psi::ExternalReach::Machine(callee))) => {
                    next_nodes.push(TargetMachineCallable::Machine(callee));
                }
                Some((_, terminal_psi::ExternalReach::Boundary(callee))) => {
                    next_nodes.push(TargetMachineCallable::Boundary(callee));
                }
                Some((
                    _,
                    terminal_psi::ExternalReach::InstructionService(_)
                    | terminal_psi::ExternalReach::ComputedCall,
                ))
                | None => {}
            }
        }
        for node in next_nodes {
            if node == TargetMachineCallable::Boundary(target) {
                visited.push(node);
                parents.push(Some(index));
                found = Some(visited.len() - 1);
                break;
            }
            if !visited.contains(&node) {
                visited.push(node);
                parents.push(Some(index));
                queue.push_back(visited.len() - 1);
            }
        }
        if found.is_some() {
            break;
        }
    }
    let Some(mut cursor) = found else {
        return Ok(None);
    };
    let mut chain = Vec::new();
    loop {
        let identity = match visited[cursor] {
            TargetMachineCallable::Machine(id) => {
                let name = module
                    .machine(id)
                    .and_then(|body| body.declaration.as_ref())
                    .and_then(|decl| module.identities.text(decl.machine.identity()))
                    .ok_or_else(|| {
                        unavailable("a callable identity in a native execution call path")
                    })?;
                PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(package),
                    path: unwrap_nominal_path(name).to_owned(),
                }
            }
            TargetMachineCallable::Boundary(id) => {
                reviewed_boundary_nominal_identity(module, package, id, reviewed_services)?
            }
        };
        chain.push(identity);
        let Some(parent) = parents[cursor] else {
            break;
        };
        cursor = parent;
    }
    chain.reverse();
    Ok(Some(chain))
}
/// A boundary or computed call needs policy evidence this review does not
/// produce, unless it is an effect-free numeric intrinsic or belongs to a
/// reviewed selected provider plan.
fn unreviewed_reach(
    module: &terminal_psi::TerminalModule,
    reach: Option<terminal_psi::ExternalReach>,
    provided_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    reviewed_services: &[super::services::ReviewedService],
    private_service_ids: &[semantic_vocabulary::ServiceId],
) -> bool {
    match reach {
        Some(terminal_psi::ExternalReach::Boundary(boundary)) => !reviewed_boundary(
            module,
            boundary,
            provided_boundaries,
            reviewed_services,
            private_service_ids,
        ),
        Some(terminal_psi::ExternalReach::ComputedCall) => true,
        _ => false,
    }
}

fn has_reviewed_other_target_provider(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    target: &str,
    reviewed: &impl Fn(semantic_vocabulary::MachineId) -> bool,
) -> bool {
    let Some(service) = module
        .boundary_machine(boundary)
        .and_then(|header| header.owning_service)
        .and_then(|owner| module.service(owner))
    else {
        return false;
    };
    let mut found = false;
    for selection in &module.interfaces.provider_selections {
        if selection.schema_application != service.identity {
            continue;
        }
        if selection.target.as_ref() == target || selection.target.is_empty() {
            return false;
        }
        let mut proofs = module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| {
                candidate.boundary == boundary
                    && candidate.provider_identity == selection.provider_identity
                    && candidate.provider_declaration.identity() == selection.provider_declaration
                    && candidate.receiving_application == selection.schema_application
                    && candidate.source_candidate_package_identity == selection.provider_package
            });
        let (Some(proof), None) = (proofs.next(), proofs.next()) else {
            return false;
        };
        if !reviewed(proof.candidate) {
            return false;
        }
        found = true;
    }
    found
}

fn reviewed_boundary(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    provided_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    reviewed_services: &[super::services::ReviewedService],
    private_service_ids: &[semantic_vocabulary::ServiceId],
) -> bool {
    if effect_free_numeric_intrinsic(module, boundary)
        || terminal_semantics::static_reach::is_generated_accessor_boundary(module, boundary)
        || provided_boundaries.binary_search(&boundary).is_ok()
    {
        return true;
    }
    let Some(header) = module.boundary_machine(boundary) else {
        return false;
    };
    if header.declaration.is_none() {
        return false;
    }
    let service_is_reviewed = |service_id: semantic_vocabulary::ServiceId| {
        reviewed_services
            .iter()
            .any(|service| service.id == service_id)
    };
    let all_services_reviewed = header
        .owning_service
        .into_iter()
        .chain(header.fixed_service_reach.iter().copied())
        .chain(header.published_service_ceiling.iter().copied())
        .all(service_is_reviewed);
    if !all_services_reviewed {
        return false;
    }
    let _ = private_service_ids;
    if header.owning_service.is_some() {
        return true;
    }
    // Effect-free compiler/sealed intrinsics, toolchain-owned primitives
    // (such as `ProcessExitPrimitive`), and checked boundary declarations
    // (such as non-active-target generic native bindings) whose service reach
    // is completely covered by `reviewed_services` and caller body reach.
    !header.service_reach_is_installation_bound && header.published_synchronous_entries.is_empty()
}

/// A toolchain numeric intrinsic (IEEE arithmetic, comparison) carries no
/// provider, service, suspension, blocking or crash route. Anything else
/// on the declaration, including a trapping intrinsic, stays fail-closed.
fn effect_free_numeric_intrinsic(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let Some(header) = module.boundary_machine(boundary) else {
        return false;
    };
    let Some(declaration) = &header.declaration else {
        return false;
    };
    header.numeric_intrinsic.is_some()
        && header.crash_routes.is_empty()
        && header.fixed_service_reach.is_empty()
        && !header.service_reach_is_installation_bound
        && header.owning_service.is_none()
        && header.published_service_ceiling.is_empty()
        && header.published_synchronous_entries.is_empty()
        && header.reference_outputs.is_empty()
        && !declaration.source.published_may_suspend
        && !declaration.source.published_may_block
}

pub(super) fn representation_target(
    target: TargetProfile,
) -> Result<PackageReviewRepresentationTarget, Vec<Diagnostic>> {
    use PackageReviewRepresentationTargetProfile as Profile;
    let profile = match target {
        TargetProfile::LinuxArm64 => Profile::LinuxArm64,
        TargetProfile::LinuxX64 => Profile::LinuxX64,
        TargetProfile::MacosArm64 => Profile::MacosArm64,
        TargetProfile::MacosX64 => Profile::MacosX64,
        TargetProfile::WindowsX64 => Profile::WindowsX64,
        TargetProfile::WindowsArm64 => Profile::WindowsArm64,
        TargetProfile::UefiX64 => Profile::UefiX64,
        TargetProfile::CrossPlatformCli => Profile::CrossPlatformCli,
        TargetProfile::LocalUnchecked => Profile::LocalUnchecked,
        TargetProfile::Wasm32Wasi => Profile::Wasm32Wasi,
        TargetProfile::Wasm32Freestanding => Profile::Wasm32Freestanding,
        TargetProfile::Wasm32WasiP2 => Profile::Wasm32WasiP2,
        TargetProfile::Wasm64Wasi => Profile::Wasm64Wasi,
        TargetProfile::Wasm64Freestanding => Profile::Wasm64Freestanding,
        TargetProfile::AlphaBootstrap => Profile::AlphaBootstrap,
        TargetProfile::LinuxRiscv64 => Profile::LinuxRiscv64,
        TargetProfile::IosArm64 => Profile::IosArm64,
        TargetProfile::IosArm64Simulator => Profile::IosArm64Simulator,
    };
    let native = target.native_target();
    Ok(PackageReviewRepresentationTarget {
        profile,
        architecture: match native.architecture {
            target::Architecture::Aarch64 => PackageReviewRepresentationArchitecture::Aarch64,
            target::Architecture::X86_64 => PackageReviewRepresentationArchitecture::X86_64,
            target::Architecture::Wasm32 => PackageReviewRepresentationArchitecture::Wasm32,
            target::Architecture::Wasm64 => PackageReviewRepresentationArchitecture::Wasm64,
            target::Architecture::Alpha => PackageReviewRepresentationArchitecture::Alpha,
            target::Architecture::Riscv64 => PackageReviewRepresentationArchitecture::Riscv64,
        },
        object_format: match native.object_format {
            target::ObjectFormat::Elf => PackageReviewRepresentationObjectFormat::Elf,
            target::ObjectFormat::MachO => PackageReviewRepresentationObjectFormat::MachO,
            target::ObjectFormat::Coff => PackageReviewRepresentationObjectFormat::Coff,
            target::ObjectFormat::WasmModule => PackageReviewRepresentationObjectFormat::WasmModule,
            target::ObjectFormat::WasmComponent => {
                PackageReviewRepresentationObjectFormat::WasmComponent
            }
            target::ObjectFormat::AlphaTape => PackageReviewRepresentationObjectFormat::AlphaTape,
        },
        pointer_size: u16::try_from(native.pointer_size)
            .map_err(|_| unavailable("target pointer size"))?,
        pointer_alignment: u16::try_from(native.pointer_alignment)
            .map_err(|_| unavailable("target pointer alignment"))?,
    })
}

fn domain_shape(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    identity: PackageReviewNominalIdentity,
    definition: &syntax_trees::item::DomainDefinition,
) -> Result<PackagePolicyDomainShape, Vec<Diagnostic>> {
    use syntax_trees::types::TypeReferenceNode;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let domain_err = || unavailable(format!("the public domain contract of {}", identity.path));
    if !definition.is_public
        || !definition.type_parameters.is_empty()
        || !definition.index_arguments.is_empty()
        || (definition.alias.is_none() && !definition.target_type.is_valid())
    {
        return Err(domain_err());
    }
    let (canonical, requirements) = if let Some(alias_def) = definition.alias.as_deref() {
        let mut atoms = Vec::new();
        let mut visited = Vec::new();
        let owner_file = files
            .file_at(definition.name.source_span())
            .ok_or_else(domain_err)?;
        let mut canonical = if definition.target_type.is_valid() {
            let base_target_type = unwrap_single_constrained_type(ast, definition.target_type);
            Some(callables::declared_type(
                declarations,
                files,
                base_target_type,
                Some(&identity.path),
            )?)
        } else {
            None
        };
        for constituent in &alias_def.constituents {
            let target_handle = find_unique_domain_alias_constituent(
                declarations,
                files,
                owner_file.source_id,
                *constituent,
            )
            .ok_or_else(domain_err)?;
            if canonical.is_none()
                && let Item::Domain(other) = ast.root_item(target_handle)
                && other.target_type.is_valid()
            {
                let base_target_type = unwrap_single_constrained_type(ast, other.target_type);
                canonical = Some(callables::declared_type(
                    declarations,
                    files,
                    base_target_type,
                    Some(&identity.path),
                )?);
            }
            let base_canonical = canonical.as_deref().ok_or_else(domain_err)?;
            collect_domain_requirement_atoms(
                declarations,
                files,
                target_handle,
                base_canonical,
                &mut visited,
                &mut atoms,
            )?;
        }
        atoms.sort();
        atoms.dedup();
        (
            canonical.ok_or_else(domain_err)?,
            PackageReviewDomainRequirements::Alias(atoms),
        )
    } else {
        let base_target_type = unwrap_single_constrained_type(ast, definition.target_type);
        let canonical =
            callables::declared_type(declarations, files, base_target_type, Some(&identity.path))?;
        let req = if let TypeReferenceNode::Constrained { constraints, .. } =
            ast.type_references.type_reference(definition.target_type)
        {
            let mut atoms = Vec::new();
            let mut visited = Vec::new();
            let constraint_count = ast.type_references.constraints(*constraints).len();
            for index in 0..constraint_count {
                let Some(symbol) = syntax.resolved.constraint_domain(
                    &syntax.dense_index,
                    definition.target_type,
                    index,
                ) else {
                    return Err(domain_err());
                };
                let target_handle =
                    declarations::unique_root_item_for_symbol(declarations, symbol.raw())
                        .ok_or_else(domain_err)?;
                collect_domain_requirement_atoms(
                    declarations,
                    files,
                    target_handle,
                    &canonical,
                    &mut visited,
                    &mut atoms,
                )?;
            }
            atoms.sort();
            atoms.dedup();
            PackageReviewDomainRequirements::Inherited(atoms)
        } else if let Some(owner_file) = files.file_at(definition.name.source_span())
            && let Some(parent_handle) = find_parent_domain_in_source(
                declarations,
                files,
                owner_file.source_id,
                definition.name.as_str(ast),
            )
        {
            let mut atoms = Vec::new();
            let mut visited = Vec::new();
            collect_domain_requirement_atoms(
                declarations,
                files,
                parent_handle,
                &canonical,
                &mut visited,
                &mut atoms,
            )?;
            atoms.sort();
            atoms.dedup();
            PackageReviewDomainRequirements::Inherited(atoms)
        } else {
            PackageReviewDomainRequirements::Inherited(Vec::new())
        };
        (canonical, req)
    };
    let predicate_facts = super::contracts::domain_facts(declarations, files, definition)?;
    if definition.predicate_presence == language_core::DomainPredicatePresence::Absent
        && !predicate_facts.is_empty()
    {
        return Err(domain_err());
    }
    let (issuance, access_plan) =
        super::domains::issuance_and_access(declarations, files, &identity.path, definition)?;
    Ok(PackagePolicyDomainShape {
        identity,
        type_parameters: Vec::new(),
        target_type: PackageReviewTypeIdentity { canonical },
        index_arguments: Vec::new(),
        predicate_presence: definition.predicate_presence,
        predicate_facts,
        requirements,
        classification: definition.classification,
        semantic_roles: Vec::new(),
        issuance,
        access_plan,
        uses: Vec::new(),
    })
}

fn unwrap_single_constrained_type(
    ast: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> syntax_trees::types::TypeReferenceHandle {
    if let syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } =
        ast.type_references.type_reference(reference)
    {
        *base_type
    } else {
        reference
    }
}

fn find_unique_domain_alias_constituent(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    owner_source_id: source_text::SourceId,
    constituent: arena::HandleSpan<syntax_trees::identifier::Identifier>,
) -> Option<syntax_trees::item::ItemHandle> {
    let ast = &declarations.syntax.ast;
    let parts = ast.items.identifier_path_members(constituent);
    let leaf_name = parts.last()?.as_str(ast);
    let full_path = parts
        .iter()
        .map(|part| part.as_str(ast))
        .collect::<Vec<_>>()
        .join("::");
    let mut matched = declarations
        .domain_items()
        .iter()
        .copied()
        .filter(|&handle| {
            let Item::Domain(other) = ast.root_item(handle) else {
                return false;
            };
            let other_name = other.name.as_str(ast);
            (other_name == full_path || other_name == leaf_name)
                && files
                    .file_at(other.name.source_span())
                    .is_some_and(|candidate_file| candidate_file.source_id == owner_source_id)
        });
    let first_match = matched.next()?;
    if matched.next().is_some() {
        return None;
    }
    Some(first_match)
}

fn find_parent_domain_in_source(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    owner_source_id: source_text::SourceId,
    domain_name: &str,
) -> Option<syntax_trees::item::ItemHandle> {
    let ast = &declarations.syntax.ast;
    let (parent_name, _) = domain_name.rsplit_once("::")?;
    declarations.domain_items().iter().copied().find(|&handle| {
        let Item::Domain(other) = ast.root_item(handle) else {
            return false;
        };
        other.name.as_str(ast) == parent_name
            && files
                .file_at(other.name.source_span())
                .is_some_and(|candidate_file| candidate_file.source_id == owner_source_id)
    })
}

fn collect_domain_requirement_atoms(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    handle: syntax_trees::item::ItemHandle,
    base_canonical: &str,
    visited: &mut Vec<syntax_trees::item::ItemHandle>,
    atoms: &mut Vec<PackageReviewDomainAtom>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::types::TypeReferenceNode;
    if visited.contains(&handle) {
        return Ok(());
    }
    visited.push(handle);
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Item::Domain(definition) = ast.root_item(handle) else {
        return Err(unavailable("a domain requirement constituent"));
    };
    let file = declarations::selected_file_at(files, definition.name.source_span())
        .ok_or_else(|| unavailable("a domain requirement constituent"))?;
    let path = declarations::domain_path(declarations, files, file, definition)?;
    let declaration = declarations::nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    if let Some(alias_def) = definition.alias.as_deref() {
        for constituent in &alias_def.constituents {
            let target_handle = find_unique_domain_alias_constituent(
                declarations,
                files,
                file.source_id,
                *constituent,
            )
            .ok_or_else(|| unavailable("a domain alias constituent"))?;
            collect_domain_requirement_atoms(
                declarations,
                files,
                target_handle,
                base_canonical,
                visited,
                atoms,
            )?;
        }
        return Ok(());
    }
    if let TypeReferenceNode::Constrained { constraints, .. } =
        ast.type_references.type_reference(definition.target_type)
    {
        let constraint_count = ast.type_references.constraints(*constraints).len();
        for index in 0..constraint_count {
            let Some(symbol) = syntax.resolved.constraint_domain(
                &syntax.dense_index,
                definition.target_type,
                index,
            ) else {
                return Err(unavailable("an inherited domain requirement"));
            };
            let target_handle =
                declarations::unique_root_item_for_symbol(declarations, symbol.raw())
                    .ok_or_else(|| unavailable("an inherited domain requirement"))?;
            collect_domain_requirement_atoms(
                declarations,
                files,
                target_handle,
                base_canonical,
                visited,
                atoms,
            )?;
        }
    } else if let Some(parent_handle) = find_parent_domain_in_source(
        declarations,
        files,
        file.source_id,
        definition.name.as_str(ast),
    ) {
        collect_domain_requirement_atoms(
            declarations,
            files,
            parent_handle,
            base_canonical,
            visited,
            atoms,
        )?;
    }
    let (issuance, access_plan) =
        super::domains::issuance_and_access(declarations, files, &path, definition)?;
    atoms.push(PackageReviewDomainAtom {
        declaration,
        arguments: vec![PackageReviewTypeIdentity {
            canonical: base_canonical.to_owned(),
        }],
        issuance,
        access_plan,
    });
    Ok(())
}

fn data_shape(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    identity: PackageReviewNominalIdentity,
    owner: syntax_trees::item::ItemHandle,
    definition: &syntax_trees::item::DataDefinition,
) -> Result<PackagePolicyDataShape, Vec<Diagnostic>> {
    use syntax_trees::item::{DataField, DataMember};
    let incomplete = || unavailable(format!("the public data contract of {}", identity.path));
    if definition.generic_instance.is_some() || definition.quotient.is_some() {
        return Err(incomplete());
    }
    let syntax = &declarations.syntax.ast;
    let raw_parameters = syntax.items.type_parameters(definition.type_parameters);
    let type_parameters = declarations::collect_type_and_const_parameters(
        declarations,
        files,
        raw_parameters,
        &identity.path,
        &incomplete,
    )?;
    let invariants =
        super::contracts::invariants(declarations, files, &identity, owner, definition)?;
    let mut lifetimes = super::traits::TraitRegions {
        names: &definition.lifetime_parameters,
        count: definition.lifetime_parameters.len(),
    };
    let mut field = |field: &DataField| {
        if field.mathematical_type.is_some() {
            return Err(unavailable("a mathematical field"));
        }
        let canonical = super::traits::trait_member_type(
            super::traits::TraitMemberTypeContext {
                declarations,
                files,
                owner_parameters: &[],
                signature_parameters: raw_parameters,
                owner_path: &identity.path,
            },
            field.type_reference,
            &mut lifetimes,
            false,
            0,
        )?;
        Ok(PackageReviewDataField {
            identity: field.identity,
            name: field.name.as_str(syntax).to_owned(),
            relevance: field.relevance,
            type_identity: PackageReviewTypeIdentity { canonical },
        })
    };
    let mut members = Vec::new();
    let mut retired_identities = Vec::new();
    for member in syntax.items.data_members(definition.members) {
        match member {
            DataMember::Field(value) => members.push(PackageReviewDataMember::Field(field(value)?)),
            DataMember::Variant(variant) => {
                if !variant.requires_facts.is_empty() {
                    return Err(unavailable("a variant invariant"));
                }
                members.push(PackageReviewDataMember::Variant {
                    identity: variant.identity,
                    name: variant.name.as_str(syntax).to_owned(),
                    payload: syntax
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .map(&mut field)
                        .collect::<Result<_, _>>()?,
                    retired_payload_identities: variant.retired_payload_identities.clone(),
                });
            }
            DataMember::Retired(identity) => retired_identities.push(*identity),
        }
    }
    retired_identities.sort_unstable();
    Ok(PackagePolicyDataShape {
        identity,
        kind: PackageReviewDataKind::Ordinary,
        cleanup: None,
        supply: definition.supply_mode,
        lifetime_parameter_count: lifetimes.count,
        type_parameters,
        properties: PackageReviewDataProperties {
            multiplicity: definition.properties.multiplicity,
        },
        zero_gated: false,
        invariants,
        retired_identities,
        members,
    })
}

fn public_mathematical_definition_shape(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    file: &source_admission::SourceFile,
    definition: &syntax_trees::item::MathematicalDefinition,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<review_evidence::record::PackagePolicyMathematicalDefinition, Vec<Diagnostic>> {
    use syntax_trees::item::{MathematicalDefinitionBody, MathematicalTypeNode};
    let incomplete = || unavailable("a complete public mathematical definition");
    let ast = &declarations.syntax.ast;
    if !definition.type_parameters.is_empty() {
        return Err(incomplete());
    }
    let MathematicalDefinitionBody::Definition(body_handle) = definition.body else {
        return Err(incomplete());
    };
    if !body_handle.is_valid() {
        return Err(incomplete());
    }
    let identity = declarations::declaration_nominal_identity_with_sources(
        file,
        definition.name.as_str(ast),
        toolchain_sources,
    )?;
    let mut parameter_types = Vec::new();
    for &param_handle in ast.items.mathematical_parameters(definition.parameters) {
        let parameter = ast.items.mathematical_parameter(param_handle);
        let MathematicalTypeNode::Ordinary(type_ref) = ast.items.mathematical_type(parameter.ty)
        else {
            return Err(incomplete());
        };
        let canonical = mathematical_type_canonical(
            declarations,
            files,
            *type_ref,
            &identity.path,
            toolchain_sources,
        )?;
        parameter_types.push(PackageReviewTypeIdentity { canonical });
    }
    let MathematicalTypeNode::Ordinary(result_ref) = ast.items.mathematical_type(definition.result)
    else {
        return Err(incomplete());
    };
    let result_canonical = mathematical_type_canonical(
        declarations,
        files,
        *result_ref,
        &identity.path,
        toolchain_sources,
    )?;
    let body = super::contracts::mathematical_definition_body(
        declarations,
        files,
        &identity.path,
        definition,
        body_handle,
    )?;
    Ok(
        review_evidence::record::PackagePolicyMathematicalDefinition {
            identity,
            parameter_types,
            result_type: PackageReviewTypeIdentity {
                canonical: result_canonical,
            },
            body,
        },
    )
}

fn conformance_member_requirement<'a>(
    declarations: &'a PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    witness: &syntax_trees::item::ConformanceItem,
    member_name: &str,
) -> Option<ConformanceMemberRequirement<'a>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let (_, trait_symbol) = syntax
        .resolved
        .static_conformance_argument(witness.trait_name.source_span())?;
    let trait_handle = declarations::unique_root_item_for_symbol(declarations, trait_symbol.raw())?;
    let Item::Trait(schema) = ast.root_item(trait_handle) else {
        return None;
    };
    let trait_file = declarations::selected_file_at(files, schema.name.source_span())?;
    let public_owner = schema
        .is_public
        .then(|| {
            trait_file
                .logical_filename()
                .ok()
                .map(|logical| format!("{logical}::{}", schema.name.as_str(ast)))
        })
        .flatten();
    let owner_parameters = ast.items.type_parameters(schema.type_parameters);
    for &sig_handle in ast.items.state_signatures(schema.machines) {
        let signature = ast.items.state_signature(sig_handle);
        if signature.name.as_str(ast) == member_name {
            let trait_arguments = ast
                .type_references
                .type_reference_handles(witness.trait_arguments);
            return Some((owner_parameters, signature, public_owner, trait_arguments));
        }
    }
    None
}

fn mathematical_type_canonical(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
    public_owner: &str,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<String, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{atom, compound},
        vocabulary::{IndexForm, Label, NameForm, TypeForm},
    };
    use syntax_trees::types::TypeReferenceNode;

    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    if syntax.type_reference_type(reference).is_some() {
        return callables::declared_type(declarations, files, reference, Some(public_owner));
    }
    let incomplete = || unavailable("a complete public mathematical definition");
    match ast.type_references.type_reference(reference) {
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } if super::domains::library_member(
            declarations,
            files,
            std::slice::from_ref(base_name),
            &["language", "core", "proof", "foundation"],
            "Type",
        ) =>
        {
            let [arg] = ast.type_references.type_reference_handles(*arguments) else {
                return Err(incomplete());
            };
            let TypeReferenceNode::ConstExpression(expr) = ast.type_references.type_reference(*arg)
            else {
                return Err(incomplete());
            };
            let syntax_trees::expression::ExpressionNode::Integer(level) =
                ast.expressions.expression(*expr)
            else {
                return Err(incomplete());
            };
            let decimal = level.value_bignum().ok_or_else(incomplete)?.to_string();
            let nominal = compound(NameForm::CompilerType, [atom(Label::Atom, "Type")]);
            Ok(compound(
                TypeForm::Generic,
                [
                    atom(Label::Name, &nominal),
                    atom(IndexForm::Integer, &decimal),
                ],
            ))
        }
        TypeReferenceNode::Named(_) => {
            let symbol = syntax
                .resolved
                .type_symbol(&syntax.dense_index, reference)
                .ok_or_else(incomplete)?;
            let handle = declarations::unique_root_item_for_symbol(declarations, symbol.raw())
                .ok_or_else(incomplete)?;
            let (name, is_public) = match ast.root_item(handle) {
                Item::Data(data) => (&data.name, data.is_public),
                Item::TypeAlias(alias) => (&alias.name, alias.is_public),
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_) => return Err(incomplete()),
            };
            let file =
                declarations::selected_file_at(files, name.source_span()).ok_or_else(incomplete)?;
            if !is_public && !file.origin.is_toolchain() {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public type of `{public_owner}`",
                    name.as_str(ast)
                )));
            }
            let identity = declarations::declaration_nominal_identity_with_sources(
                file,
                name.as_str(ast),
                toolchain_sources,
            )?;
            let nominal =
                declarations::nominal_type_name_from_identity(&identity).ok_or_else(incomplete)?;
            Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]))
        }
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => Err(incomplete()),
    }
}

fn merge_canonical_provider_plans(
    selected_plans: &mut Vec<PackagePolicyProviderPlan>,
    additional_plans: Vec<PackagePolicyProviderPlan>,
) -> Result<(), Vec<Diagnostic>> {
    if additional_plans.is_empty() {
        return Ok(());
    }
    selected_plans.extend(additional_plans);
    selected_plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
    let mut deduplicated: Vec<PackagePolicyProviderPlan> = Vec::with_capacity(selected_plans.len());
    for plan in selected_plans.drain(..) {
        if let Some(previous) = deduplicated.last()
            && previous.compare_canonical(&plan) == std::cmp::Ordering::Equal
        {
            if previous == &plan {
                continue;
            }
            return Err(unavailable(
                "unique canonical provider plans for each target schema",
            ));
        }
        deduplicated.push(plan);
    }
    *selected_plans = deduplicated;
    Ok(())
}

// Target-family sealed intrinsics (Wasm and FixedImage) are published for
// targets outside the reviewed target; skip them here just like native
// admission (`plan_realization.rs`), while staying fail-closed on their own
// target families and on every Hosted or unsealed external provider row.
/// Validates every `TerminalInstalledInterruptRegistration` in `module` against
/// reviewed installer/callback bodies, slot commitment/encoding, registrar boundary
/// ownership, and core `InterruptEntry`/`InterruptControl` reach.
fn installed_interrupt_registrations_covered(
    module: &terminal_psi::TerminalModule,
    reviewed_services: &[super::services::ReviewedService],
    is_reviewed_machine: &impl Fn(semantic_vocabulary::MachineId) -> bool,
) -> bool {
    let find_reviewed_service = |service_id: semantic_vocabulary::ServiceId| {
        reviewed_services
            .iter()
            .find(|service| service.id == service_id)
    };
    let is_interrupt_authority_service = |service_id: semantic_vocabulary::ServiceId| {
        find_reviewed_service(service_id).is_some_and(|service| {
            matches!(
                core_dangerous_authority_class(&service.identity),
                Some(
                    PackageReviewDangerousAuthorityClass::InterruptEntry
                        | PackageReviewDangerousAuthorityClass::InterruptControl
                )
            )
        })
    };

    module
        .interfaces
        .installed_interrupt_registrations
        .iter()
        .all(|registration| {
            let Some(installer_machine) = module.machine(registration.machine) else {
                return false;
            };
            if !is_reviewed_machine(installer_machine.id) {
                return false;
            }
            let Some(operation) = installer_machine
                .operations()
                .find(|operation| operation.id == registration.operation)
            else {
                return false;
            };
            let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                return false;
            };
            if boundary != registration.installer {
                return false;
            }
            let Some(installer_header) = module.boundary_machine(registration.installer) else {
                return false;
            };
            if !installer_header.declaration.as_ref().is_some_and(|decl| {
                decl.execution == terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
            }) {
                return false;
            }
            let Some(registrar_header) = module.boundary_machine(registration.registrar_boundary)
            else {
                return false;
            };
            if registrar_header.declaration.is_none()
                || registrar_header.owning_service != Some(registration.service)
            {
                return false;
            }
            let all_services_reviewed = std::iter::once(registration.service)
                .chain(installer_header.owning_service)
                .chain(installer_header.fixed_service_reach.iter().copied())
                .chain(installer_header.published_service_ceiling.iter().copied())
                .chain(registrar_header.owning_service)
                .chain(registrar_header.fixed_service_reach.iter().copied())
                .chain(registrar_header.published_service_ceiling.iter().copied())
                .all(|service_id| find_reviewed_service(service_id).is_some());
            if !all_services_reviewed {
                return false;
            }
            let identities_present = module
                .identities
                .text(registration.registrar.identity())
                .is_some_and(|text| !text.is_empty())
                && module
                    .identities
                    .text(registration.registrar_owner.identity())
                    .is_some_and(|text| !text.is_empty())
                && !registration.registrar_application.is_empty()
                && !registration.registrar_declaring_application.is_empty()
                && !registration.registrar_requirement.is_empty()
                && module
                    .identities
                    .text(registration.slot_declaration.identity())
                    .is_some_and(|text| !text.is_empty());
            if !identities_present
                || registration.slot_commitment == [0; 32]
                || registration.slot_encoding.is_empty()
                || registration.callbacks.is_empty()
            {
                return false;
            }
            let callbacks_ok =
                registration
                    .callbacks
                    .iter()
                    .enumerate()
                    .all(|(ordinal, callback)| {
                        if callback.static_machine_ordinal as usize != ordinal {
                            return false;
                        }
                        let Some(inbound_id) = callback.boundary else {
                            return false;
                        };
                        let Some(inbound_header) = module.boundary_machine(inbound_id) else {
                            return false;
                        };
                        if module.identities.text(inbound_header.identity)
                            != Some(callback.requirement.as_ref())
                            || !inbound_header.declaration.as_ref().is_some_and(|decl| {
                                decl.source.contract == callback.published_contract
                            })
                        {
                            return false;
                        }
                        let mut matching_bodies = module
                            .machines
                            .iter()
                            .filter(|body| body.declaration.as_ref() == Some(&callback.body));
                        matches!(
                            (matching_bodies.next(), matching_bodies.next()),
                            (Some(body), None) if is_reviewed_machine(body.id)
                        )
                    });
            if !callbacks_ok {
                return false;
            }
            std::iter::once(registration.service)
                .chain(installer_header.owning_service)
                .chain(installer_header.fixed_service_reach.iter().copied())
                .chain(installer_header.published_service_ceiling.iter().copied())
                .chain(registrar_header.owning_service)
                .chain(registrar_header.fixed_service_reach.iter().copied())
                .chain(registrar_header.published_service_ceiling.iter().copied())
                .chain(
                    installer_machine
                        .contract
                        .published_service_ceiling
                        .iter()
                        .copied(),
                )
                .chain(
                    installer_machine
                        .contract
                        .declared_service_reach
                        .iter()
                        .flatten()
                        .copied(),
                )
                .any(is_interrupt_authority_service)
        })
}

fn external_provider_applies_to_target(
    row: &terminal_psi::ExternalProviderConformance,
    target: &str,
) -> bool {
    super::provider_review::external_supplies::external_provider_applies_to_target(row, target)
}

#[cfg(test)]
mod external_provider_target_tests {
    use super::external_provider_applies_to_target;

    #[test]
    fn external_provider_inventory_filters_target_family_sealed_intrinsics() {
        let placeholder = terminal_psi::TerminalIdentityIndex(0);
        let row =
            |target: Option<&str>, sealed_intrinsic| terminal_psi::ExternalProviderConformance {
                requirement: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                requirement_identity: placeholder,
                requirement_package: None,
                numeric_intrinsic: None,
                sealed_intrinsic,
                requirement_schema: None,
                target: target.map(Into::into),
                realization: terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                    state: terminal_psi::NominalDeclarationIdentity::new(placeholder),
                    semantic_declaration: placeholder,
                    parameter_types: Vec::new(),
                    callable: placeholder,
                    result_type: placeholder,
                    contract: [1; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                realization_package: None,
                provider: None,
                binding: semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic,
            };

        let wasm_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::Wasm(
                language_core::sealed_intrinsics::WasmOperation::MemoryGrow,
            )),
        );
        assert!(external_provider_applies_to_target(
            &wasm_row,
            "wasm32_wasi"
        ));
        assert!(external_provider_applies_to_target(
            &wasm_row,
            "wasm64_freestanding"
        ));
        assert!(!external_provider_applies_to_target(
            &wasm_row,
            "windows_x86_64"
        ));

        let fixed_image_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::FixedImage(
                language_core::sealed_intrinsics::FixedImageOperation::ProgramImageRetainedSuffixStart,
            )),
        );
        assert!(external_provider_applies_to_target(
            &fixed_image_row,
            language_core::sealed_intrinsics::FixedImageOperation::TARGET
        ));
        assert!(!external_provider_applies_to_target(
            &fixed_image_row,
            "windows_x86_64"
        ));

        let hosted_row = row(
            None,
            Some(terminal_psi::TerminalSealedNativeIntrinsic::Hosted(
                language_core::sealed_intrinsics::HostedOperation::ProcessExit,
            )),
        );
        assert!(external_provider_applies_to_target(
            &hosted_row,
            "windows_x86_64"
        ));

        let pinned_row = row(Some("linux_x86_64"), None);
        assert!(external_provider_applies_to_target(
            &pinned_row,
            "linux_x86_64"
        ));
        assert!(!external_provider_applies_to_target(
            &pinned_row,
            "windows_x86_64"
        ));
    }

    #[test]
    fn arm15_installed_interrupt_registrations_positive_and_negative_twins() {
        use super::installed_interrupt_registrations_covered;
        use review_evidence::record::{
            PackageReviewNominalIdentity, PackageReviewNominalOwner, PackageReviewServiceIdentity,
            PackageReviewToolchainSourceIdentity,
        };
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue,
            MachineId, OperationId, ScalarType, ServiceId, ValueId,
        };
        use terminal_psi::{
            Block, BoundaryMachineDeclaration, CheckedBoundaryCallable, CheckedBoundaryExecution,
            CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity, Operation,
            OperationKind, OperationResult, TerminalCallbackApplication,
            TerminalIdentityTableBuilder, TerminalInstalledInterruptRegistration, TerminalMachine,
            TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
        };

        let installer_machine_id = MachineId::new(1).unwrap();
        let handler_machine_id = MachineId::new(2).unwrap();
        let install_op_id = OperationId::new(1).unwrap();
        let installer_boundary_id = BoundaryMachineId::new(1).unwrap();
        let registrar_boundary_id = BoundaryMachineId::new(2).unwrap();
        let inbound_boundary_id = BoundaryMachineId::new(3).unwrap();
        let interrupt_service_id = ServiceId::new(1).unwrap();

        let mut ids = TerminalIdentityTableBuilder::default();
        let installer_id = ids.intern("Interrupt::install");
        let registrar_id = ids.intern("IrqTable::register");
        let registrar_owner_id = ids.intern("IrqTable");
        let slot_id = ids.intern("IrqSlot");
        let inbound_id = ids.intern("IrqHandler::on_irq");
        let handler_id = ids.intern("main.omg::on_timer_irq");
        let unit_type_id = ids.intern("unit");

        let checked_decl = |name| CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(name),
            state: NominalDeclarationIdentity::new(name),
            semantic_declaration: name,
            parameter_types: Vec::new(),
            callable: name,
            result_type: unit_type_id,
            contract: [7; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let handler_decl = checked_decl(handler_id);
        let inbound_decl = checked_decl(inbound_id);

        let result_val = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            qualifications: Default::default(),
            secrecy: Default::default(),
        };
        let make_machine =
            |id: MachineId, kind: OperationKind, decl: Option<CheckedMachineDeclaration>| {
                let mut m = TerminalMachine {
                    id,
                    attachment: None,
                    structural_places: Default::default(),
                    call_formations: Default::default(),
                    block_entry_claims: Default::default(),
                    loan_completions: Default::default(),
                    entry: BlockId::new(1).unwrap(),
                    blocks: vec![Block {
                        assembly_exit: None,
                        id: BlockId::new(1).unwrap(),
                        parameters: Default::default(),
                        erased_scalar_formals: Vec::new().into(),
                        erased_proof_formals: Vec::new().into(),
                        structural_parameters: Default::default(),
                        operations: vec![Operation::unsuspended(
                            install_op_id,
                            OperationResult::Scalar(result_val),
                            kind,
                        )]
                        .into(),
                        terminator: Terminator::Return {
                            edge: EdgeId::new(1).unwrap(),
                            value: result_val.id,
                            cleanup_actions: Vec::new().into(),
                        },
                    }]
                    .into(),
                    ranked_scc: None,
                    content_identity_reshuffles: Default::default(),
                    content_partition_compositions: Default::default(),
                    contract: MachineContract {
                        selected_application: Default::default(),
                        declaration: decl,
                        parameters: Vec::new(),
                        parameter_order: Vec::new(),
                        structural_parameters: Vec::new(),
                        entry_claims: Vec::new(),
                        content_entry_claims: Vec::new(),
                        result: TerminalMachineResult::Scalar(result_val),
                        declared_service_reach: None,
                        closed_reach_application: Default::default(),
                        published_synchronous_entries: Vec::new(),
                        published_service_ceiling: vec![interrupt_service_id],
                        ..MachineContract::empty(ContractId::new(id.get()).unwrap())
                    },
                    assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
                    assembly_verbatim: false,
                };
                m.declaration = m.contract.declaration.clone();
                m
            };

        let make_boundary = |id: BoundaryMachineId,
                             identity,
                             owning_service: Option<ServiceId>,
                             execution: CheckedBoundaryExecution,
                             source: CheckedMachineDeclaration| {
            BoundaryMachineDeclaration {
                id,
                declaration: Some(CheckedBoundaryCallable {
                    source,
                    service_declaration: [3; 32],
                    execution,
                    method_arguments: Vec::new(),
                    operational_dependencies: Default::default(),
                }),
                numeric_intrinsic: None,
                role: terminal_psi::BoundaryDeclarationRole::Callable,
                kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                identity,
                owner: NominalDeclarationIdentity::new(identity),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service,
                published_service_ceiling: owning_service.into_iter().collect(),
                published_synchronous_entries: Vec::new(),
            }
        };

        let mut module = TerminalModule::for_entry(installer_machine_id);
        module.identities = ids.build();
        module.machines.push(make_machine(
            installer_machine_id,
            OperationKind::BoundaryCall {
                boundary: installer_boundary_id,
                arguments: Vec::new().into(),
                structural_arguments: Default::default(),
                completion_receipts: Default::default(),
                requirement_obligations: Default::default(),
            },
            None,
        ));
        module.machines.push(make_machine(
            handler_machine_id,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(0),
            },
            Some(handler_decl.clone()),
        ));
        module.interfaces.boundary_machines.push(make_boundary(
            installer_boundary_id,
            installer_id,
            Some(interrupt_service_id),
            CheckedBoundaryExecution::StaticInterruptInstall,
            checked_decl(installer_id),
        ));
        module.interfaces.boundary_machines.push(make_boundary(
            registrar_boundary_id,
            registrar_id,
            Some(interrupt_service_id),
            CheckedBoundaryExecution::Provider,
            checked_decl(registrar_id),
        ));
        module.interfaces.boundary_machines.push(make_boundary(
            inbound_boundary_id,
            inbound_id,
            Some(interrupt_service_id),
            CheckedBoundaryExecution::Provider,
            inbound_decl,
        ));
        module.interfaces.installed_interrupt_registrations.push(
            TerminalInstalledInterruptRegistration {
                machine: installer_machine_id,
                operation: install_op_id,
                installer: installer_boundary_id,
                service: interrupt_service_id,
                registrar_boundary: registrar_boundary_id,
                registrar: NominalDeclarationIdentity::new(registrar_id),
                registrar_owner: NominalDeclarationIdentity::new(registrar_owner_id),
                registrar_application: "IrqTable::register".into(),
                registrar_declaring_application: "IrqTable".into(),
                registrar_arguments: Vec::new(),
                registrar_lifetimes: Vec::new(),
                registrar_requirement: "IrqTable::register".into(),
                slot_declaration: NominalDeclarationIdentity::new(slot_id),
                slot_commitment: [9; 32],
                slot_encoding: vec![1, 2, 3],
                callbacks: vec![TerminalCallbackApplication {
                    application_index: 0,
                    registrar_machine: installer_machine_id,
                    registrar: install_op_id,
                    static_machine_ordinal: 0,
                    requirement: "IrqHandler::on_irq".into(),
                    calling_owner_application: "IrqTable".into(),
                    boundary: Some(inbound_boundary_id),
                    published_contract: [7; 32],
                    entry_admitted: true,
                    body: handler_decl,
                }],
            },
        );

        let interrupt_entry_service = super::super::services::ReviewedService {
            id: interrupt_service_id,
            identity: PackageReviewServiceIdentity {
                declaration: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::ToolchainSource(
                        PackageReviewToolchainSourceIdentity { digest: [5; 32] },
                    ),
                    path: "omega::hardware::InterruptEntry".into(),
                },
                application: None,
            },
        };
        let reviewed_all = |id: MachineId| id == installer_machine_id || id == handler_machine_id;

        // Positive twin: valid static interrupt registration with reviewed installer,
        // reviewed callback body, non-zero commitment/encoding, and InterruptEntry reach.
        assert!(installed_interrupt_registrations_covered(
            &module,
            std::slice::from_ref(&interrupt_entry_service),
            &reviewed_all,
        ));

        // Negative twin 1: unreviewed callback body -> refused fail-closed.
        let missing_callback_review = |id: MachineId| id == installer_machine_id;
        assert!(!installed_interrupt_registrations_covered(
            &module,
            std::slice::from_ref(&interrupt_entry_service),
            &missing_callback_review,
        ));

        // Negative twin 2: missing InterruptEntry / InterruptControl reach -> refused fail-closed.
        let non_interrupt_service = super::super::services::ReviewedService {
            id: interrupt_service_id,
            identity: PackageReviewServiceIdentity {
                declaration: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::ToolchainSource(
                        PackageReviewToolchainSourceIdentity { digest: [5; 32] },
                    ),
                    path: "omega::custom::BenignService".into(),
                },
                application: None,
            },
        };
        assert!(!installed_interrupt_registrations_covered(
            &module,
            std::slice::from_ref(&non_interrupt_service),
            &reviewed_all,
        ));

        // Negative twin 3: empty slot_encoding or zero slot_commitment -> refused fail-closed.
        let mut zero_commitment = module.clone();
        zero_commitment.interfaces.installed_interrupt_registrations[0].slot_commitment = [0; 32];
        assert!(!installed_interrupt_registrations_covered(
            &zero_commitment,
            std::slice::from_ref(&interrupt_entry_service),
            &reviewed_all,
        ));
        let mut empty_encoding = module;
        empty_encoding.interfaces.installed_interrupt_registrations[0]
            .slot_encoding
            .clear();
        assert!(!installed_interrupt_registrations_covered(
            &empty_encoding,
            std::slice::from_ref(&interrupt_entry_service),
            &reviewed_all,
        ));
    }
}
