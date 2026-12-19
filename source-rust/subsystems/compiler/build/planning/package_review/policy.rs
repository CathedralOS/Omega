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

fn reachable_from_retained(
    module: &terminal_psi::TerminalModule,
    retained: &[semantic_vocabulary::MachineId],
) -> Vec<semantic_vocabulary::MachineId> {
    let mut visited = Vec::with_capacity(retained.len());
    let mut pending: Vec<semantic_vocabulary::MachineId> = retained.to_vec();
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
    let writes_nonempty = if is_calling_policy {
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
        return Err(missing());
    }
    Ok(())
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
        String,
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
    let mut entries: Vec<(
        &syntax_trees::item::Machine,
        PackageReviewNominalIdentity,
        semantic_vocabulary::MachineId,
        &[syntax_trees::identifier::Identifier],
        Option<(
            &[syntax_trees::item::TypeParameter],
            &syntax_trees::item::StateSignature,
            Option<String>,
        )>,
    )> = Vec::new();
    let mut generic_public_entries = Vec::new();
    let mut deferred_helpers = Vec::new();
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
            Item::Proposition(definition) => &definition.name,
            Item::Capability(definition) => &definition.name,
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
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Proposition(_)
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
                let mut retained_members = Vec::new();
                if witness.type_parameters.is_empty() {
                    for (member_index, member) in ast
                        .items
                        .conformance_members(witness.members)
                        .iter()
                        .enumerate()
                    {
                        let syntax_trees::item::ConformanceMember::Machine(member) = member else {
                            continue;
                        };
                        if member.bodyless || !member.type_parameters.is_empty() {
                            continue;
                        }
                        let mut matches = helper
                            .member_instances
                            .iter()
                            .filter_map(|&(idx, id)| (idx == member_index).then_some(id));
                        if let (Some(instance), None) = (matches.next(), matches.next()) {
                            let mut member_identity = identity.clone();
                            member_identity.path.push_str("::");
                            member_identity.path.push_str(member.name.as_str(ast));
                            let inherited = conformance_member_requirement(
                                declarations,
                                files,
                                witness,
                                member.name.as_str(ast),
                            );
                            retained.push(instance);
                            retained_members.push(instance);
                            entries.push((
                                member,
                                member_identity,
                                instance,
                                &witness.lifetime_parameters,
                                inherited,
                            ));
                        }
                    }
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
                    let conformance_identity = identity.clone();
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
                        for (member_index, member) in ast
                            .items
                            .conformance_members(witness.members)
                            .iter()
                            .enumerate()
                        {
                            let syntax_trees::item::ConformanceMember::Machine(member) = member
                            else {
                                continue;
                            };
                            if member.bodyless || !member.type_parameters.is_empty() {
                                continue;
                            }
                            let mut matches = helper
                                .member_instances
                                .iter()
                                .filter_map(|&(idx, id)| (idx == member_index).then_some(id));
                            if let (Some(instance), None) = (matches.next(), matches.next()) {
                                let mut member_identity = conformance_identity.clone();
                                member_identity.path.push_str("::");
                                member_identity.path.push_str(member.name.as_str(ast));
                                let inherited = conformance_member_requirement(
                                    declarations,
                                    files,
                                    witness,
                                    member.name.as_str(ast),
                                );
                                retained.push(instance);
                                retained_members.push(instance);
                                entries.push((
                                    member,
                                    member_identity,
                                    instance,
                                    &witness.lifetime_parameters,
                                    inherited,
                                ));
                            }
                        }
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
                if let Some(selection) = &data.cleanup_selection {
                    let symbol = selection
                        .path
                        .last()
                        .and_then(|member| {
                            syntax
                                .resolved
                                .static_machine_argument(member.source_span())
                        })
                        .ok_or_else(|| unavailable("the resolved cleanup machine"))?;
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
            Item::Capability(_)
            | Item::Package(_)
            | Item::Proposition(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_) => {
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
            .filter(|(candidate, _)| *candidate == symbol.raw());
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
                cleanup.cleanup_machine == *body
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
    let reachable = reachable_from_retained(module, &retained);
    let mut checked_helpers = Vec::with_capacity(deferred_helpers.len());
    for instance in deferred_helpers {
        check_internal_helper(module, instance, &reviewed_services, &reachable)?;
        checked_helpers.push(instance);
    }
    callables::validate_body_effect_inventory(module, |id| retained.contains(&id))?;
    let inventory = callables::Inventory {
        module,
        services: &reviewed_services,
        declarations,
        files,
    };
    let mut public_retained_ids: Vec<semantic_vocabulary::MachineId> = Vec::new();
    for (machine, identity, body, owner_lifetimes, inherited) in entries {
        let role = if machine.is_public {
            public_retained_ids.push(body);
            PackagePolicyCallableRole::Public
        } else {
            PackagePolicyCallableRole::PrivateChecked
        };
        let inherited_ref = inherited
            .as_ref()
            .map(|(params, sig, owner)| (*params, *sig, owner.as_deref()));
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
    let projected_native = super::provider_review::native_bindings::project(
        declarations,
        files,
        module,
        &reviewed_services,
        &selected_representations,
        providers,
        &build_identity,
        input.sources().exact_toolchain_sources(),
        package,
        target,
    )?;
    let (selected_plans, _provided_services) = super::providers::selected_provider_plans(
        declarations,
        files,
        module,
        checked,
        providers,
        &reviewed_services,
        &projected_native,
        &build_identity,
        &selected.callable_identity,
        input.sources().exact_toolchain_sources(),
        package,
        target,
    )?;
    let mut provided_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = candidates
        .iter()
        .filter(|row| selected_plans.iter().any(|plan| plan.plan_name == row.plan))
        .flat_map(|row| row.candidates.iter().map(|&(boundary, _)| boundary))
        .chain(projected_native.covered_boundaries.iter().copied())
        .collect();
    provided_boundaries.sort_unstable();
    provided_boundaries.dedup();
    let all_candidates_covered = candidates
        .iter()
        .all(|row| selected_plans.iter().any(|plan| plan.plan_name == row.plan));
    let all_selections_covered = module
        .interfaces
        .provider_selections
        .iter()
        .all(|selection| {
            selection.target != target.target_name()
                || selection
                    .provider_package
                    .is_some_and(|owner| owner != package)
                || selected_plans.iter().any(|plan| {
                    plan.target == selection.target
                        && module
                            .identities
                            .text(selection.provider_identity)
                            .is_some_and(|name| name == plan.provider_type)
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
    let target_product = semantic_vocabulary::source_selections::ProductTarget::from_canonical_name(
        target.target_name(),
    );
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
    let has_unprojected_provider_candidates = selected_plans.is_empty()
        && module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| {
                let owned_locally = candidate
                    .source_candidate_package_identity
                    .is_none_or(|owner| owner == package);
                owned_locally
                    && reached_boundaries
                        .binary_search(&candidate.boundary)
                        .is_ok()
                    && !provided_boundaries.contains(&candidate.boundary)
                    && !retained.contains(&candidate.candidate)
            });
    let has_unprojected_active_providers = selected_plans.is_empty()
        && checked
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
                let is_local_selection = ast.root_item_handles().iter().copied().any(|handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle)
                        == Some(selection.provider.symbol)
                        && matches!(ast.root_item(handle), Item::Conformance(item)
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
                let is_generic_boundary_trait =
                    ast.root_item_handles().iter().copied().any(|handle| {
                        syntax.resolved.item_symbol(&syntax.dense_index, handle)
                            == Some(selection.subject.symbol)
                            && matches!(
                                ast.root_item(handle),
                                Item::Trait(definition)
                                    if definition.is_boundary
                                        && !definition.type_parameters.is_empty()
                            )
                    });
                !is_generic_boundary_trait
            });
    let boundary_implementations: Vec<
        terminal_semantics::callable_values::CallableBoundaryImplementation,
    > = candidates
        .iter()
        .filter(|row| selected_plans.iter().any(|plan| plan.plan_name == row.plan))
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
                        _ => {}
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
    // Fail closed on any inventory category that this side-table policy projection
    // does not yet emit into `PackagePolicyBaseline`, so nothing silently drops out.
    let unsupported = [
        (!numeric.is_empty(), "target numeric bindings"),
        (!all_candidates_covered, "checked provider candidates"),
        (!all_selections_covered, "published provider selections"),
        (
            !module.interfaces.provider_exports.is_empty(),
            "published provider exports",
        ),
        (
            has_unprojected_provider_candidates,
            "published provider candidates",
        ),
        (!policy.grants.is_empty(), "grants"),
        (!policy.exclusions.is_empty(), "exclusions"),
        (
            !policy.declarations.service_audits.is_empty(),
            "service audits",
        ),
        (!all_native_bindings_covered, "native bindings"),
        (
            !policy.native_export_machines.is_empty(),
            "native export machines",
        ),
        (
            !policy.native_export_constants.iter().all(|exported| {
                syntax.ast.root_item_handles().iter().copied().any(|handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle)
                        == Some(exported.symbol)
                        && matches!(
                            syntax.ast.root_item(handle),
                            Item::Const(constant) if constant.declaration.is_public
                        )
                })
            }),
            "native export constants",
        ),
        (has_unprojected_active_providers, "providers"),
        (
            !build.config.wire_compatibility_demands.is_empty(),
            "wire compatibility demands",
        ),
        (
            inputs.accepted_semantic_bindings().next().is_some(),
            "semantic bindings",
        ),

        (
            !module.interfaces.external_providers.is_empty(),
            "external providers",
        ),
        (
            !module.interfaces.provider_instance_requirements.is_empty(),
            "provider instance requirements",
        ),
        (
            !module.interfaces.boundary_application_candidates.is_empty(),
            "boundary application candidates",
        ),
        (
            !module.interfaces.boundary_application_demands.is_empty(),
            "boundary application demands",
        ),
        (
            !module
                .interfaces
                .installed_interrupt_registrations
                .is_empty(),
            "installed interrupt registrations",
        ),
        (
            !module.interfaces.callback_applications.is_empty(),
            "callback applications",
        ),
        (
            // The prelude installs unused Build boundary declarations into every
            // program. An invocation, including one removed by optimization,
            // requires its own checked policy evidence.
            // Effect-free numeric intrinsics and checked boundaries owned by a
            // reviewed selected provider plan are admitted; all other boundary
            // and computed calls remain fail-closed.
            module.execution.unoptimized_behavior.iter().any(|body| {
                body.operations.iter().any(|operation| {
                    matches!(
                        operation,
                        terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation { boundary, .. }
                            if !reviewed_boundary(module, *boundary, &provided_boundaries, &reviewed_services)
                    )
                })
            }) || module.machines.iter().any(|body| {
                body.blocks.iter().any(|block| {
                    block.operations.iter().any(|operation| {
                        if let Some(call) = operation.kind.callable_invocation() {
                            // Both ends need complete policy rows (or checked private helper
                            // coverage). Unknown selections and unbound public callable inputs
                            // remain fail-closed.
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
                                    return !reached.targets_are_resolved()
                                        || reached
                                            .selected_machines
                                            .iter()
                                            .any(|&target| !is_reviewed_machine(target));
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
                        unreviewed_reach(module, operation.kind.external_reach(), &provided_boundaries, &reviewed_services)
                    }) || unreviewed_reach(
                        module,
                        block.terminator.external_reach().map(|(_, reach)| reach),
                        &provided_boundaries,
                        &reviewed_services,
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
    public_data.sort_by(|left, right| left.identity.cmp(&right.identity));
    public_domains.sort_by(|left, right| left.identity.cmp(&right.identity));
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
        operators: Vec::new(),
        data: public_data,
        type_aliases,
    };
    let policy = PackagePolicyBaseline {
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
            families: Vec::new(),
        },
        terminal_permissions: PackagePolicyTerminalPermissions {
            package,
            target,
            services: Vec::new(),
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
        external_supplies: Vec::new(),
        dangerous_capabilities: Vec::new(),
        slack_uses: Vec::new(),
        semantic_dependencies: Vec::new(),
        boundary_applications: PackagePolicyBoundaryApplications {
            demands: Vec::new(),
            realizations: Vec::new(),
        },
        service_audits: Vec::new(),
        restricted_build_requests: input
            .restricted_build_requests
            .iter()
            .map(PackagePolicyRestrictedBuildRequest::from)
            .collect(),
        component_assumptions: providers.component_assumptions.clone(),
    };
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
                .and_then(|d| module.identities.text(d.machine.identity()))
                .ok_or_else(|| unavailable("the callable identity of a native borrow use"))?;
            unsafe_uses.push(super::ReviewedUnsafeUse {
                callable: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(package),
                    path: name.to_owned(),
                },
                origins,
                paths: Vec::new(),
            });
        }
    }
    let unsafe_service_atoms: Vec<_> = checked
        .unsafe_services()
        .iter()
        .filter_map(|(service_id, atom)| atom.map(|atom| (service_id, atom)))
        .collect();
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
                let name = module
                    .identities
                    .text(boundary.identity)
                    .ok_or_else(|| unavailable("the boundary identity of an unsafe service use"))?;
                unsafe_uses.push(super::ReviewedUnsafeUse {
                    callable: PackageReviewNominalIdentity {
                        owner: PackageReviewNominalOwner::Package(package),
                        path: name.to_owned(),
                    },
                    origins: vec![super::ReviewedUnsafeOrigin::BoundaryContract { atoms }],
                    paths: Vec::new(),
                });
            }
        }
    }
    super::authority_review::unsafe_authority::attach_admitted_paths(
        module,
        package,
        &review.admitted_paths,
        &mut unsafe_uses,
    )?;
    unsafe_uses.sort_by(|left, right| left.callable.cmp(&right.callable));
    Ok((
        policy,
        ReviewedUnsafeAuthority {
            enabled: enabled_atoms,
            uses: unsafe_uses,
            dependencies: Vec::new(),
        },
        ReviewedNativeExecution::default(),
        selected.callable_identity.clone(),
    ))
}
/// A boundary or computed call needs policy evidence this review does not
/// produce, unless it is an effect-free numeric intrinsic or belongs to a
/// reviewed selected provider plan.
fn unreviewed_reach(
    module: &terminal_psi::TerminalModule,
    reach: Option<terminal_psi::ExternalReach>,
    provided_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    reviewed_services: &[super::services::ReviewedService],
) -> bool {
    match reach {
        Some(terminal_psi::ExternalReach::Boundary(boundary)) => {
            !reviewed_boundary(module, boundary, provided_boundaries, reviewed_services)
        }
        Some(terminal_psi::ExternalReach::ComputedCall) => true,
        _ => false,
    }
}

fn reviewed_boundary(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    provided_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    reviewed_services: &[super::services::ReviewedService],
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
    let ast = &declarations.syntax.ast;
    if !definition.is_public
        || !definition.type_parameters.is_empty()
        || !definition.index_arguments.is_empty()
        || definition.alias.is_some()
        || definition.cleanup_selection.is_some()
        || !definition.target_type.is_valid()
        || matches!(
            ast.type_references.type_reference(definition.target_type),
            TypeReferenceNode::Constrained { .. }
        )
    {
        return Err(unavailable(format!(
            "the public domain contract of {}",
            identity.path
        )));
    }
    let canonical = callables::declared_type(
        declarations,
        files,
        definition.target_type,
        Some(&identity.path),
    )?;
    let predicate_facts = super::contracts::domain_facts(declarations, files, definition)?;
    if definition.predicate_presence == language_core::DomainPredicatePresence::Absent
        && !predicate_facts.is_empty()
    {
        return Err(unavailable(format!(
            "the public domain contract of {}",
            identity.path
        )));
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
        requirements: PackageReviewDomainRequirements::Inherited(Vec::new()),
        classification: definition.classification,
        semantic_roles: Vec::new(),
        issuance,
        access_plan,
        uses: Vec::new(),
    })
}

fn data_shape(
    declarations: &PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    identity: PackageReviewNominalIdentity,
    owner: syntax_trees::item::ItemHandle,
    definition: &syntax_trees::item::DataDefinition,
) -> Result<PackagePolicyDataShape, Vec<Diagnostic>> {
    use syntax_trees::item::{DataField, DataMember, TypeParameterKind};
    if definition.generic_instance.is_some()
        || !definition.conformance_bounds.is_empty()
        || definition.quotient.is_some()
    {
        return Err(unavailable(format!(
            "the public data contract of {}",
            identity.path
        )));
    }
    let syntax = &declarations.syntax.ast;
    let raw_parameters = syntax.items.type_parameters(definition.type_parameters);
    let mut type_parameters = Vec::with_capacity(raw_parameters.len());
    for parameter in raw_parameters {
        let kind = match parameter.kind {
            TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
            TypeParameterKind::Const { type_reference } => {
                let canonical = callables::declared_type(
                    declarations,
                    files,
                    type_reference,
                    Some(&identity.path),
                )?;
                PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical })
            }
            TypeParameterKind::Implementation
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => {
                return Err(unavailable(format!(
                    "the public data contract of {}",
                    identity.path
                )));
            }
        };
        type_parameters.push(PackagePolicyTypeParameter {
            kind,
            bounds: PackageReviewDataProperties {
                multiplicity: parameter.bounds.multiplicity,
            },
        });
    }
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
            declarations,
            files,
            &[],
            raw_parameters,
            field.type_reference,
            &identity.path,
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
    let path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        definition.name.as_str(ast)
    );
    let identity = declarations::nominal_identity_from_parts(file, &path, toolchain_sources)?;
    let mut parameter_types = Vec::new();
    for &param_handle in ast.items.mathematical_parameters(definition.parameters) {
        let param = ast.items.mathematical_parameter(param_handle);
        let MathematicalTypeNode::Ordinary(type_ref) = ast.items.mathematical_type(param.ty) else {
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
) -> Option<(
    &'a [syntax_trees::item::TypeParameter],
    &'a syntax_trees::item::StateSignature,
    Option<String>,
)> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let (_, trait_symbol) = syntax
        .resolved
        .static_conformance_argument(witness.trait_name.source_span())?;
    let mut matches = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&candidate| {
            syntax.resolved.item_symbol(&syntax.dense_index, candidate) == Some(trait_symbol)
        });
    let (Some(trait_handle), None) = (matches.next(), matches.next()) else {
        return None;
    };
    let Item::Trait(schema) = ast.root_item(trait_handle) else {
        return None;
    };
    let trait_file = files
        .file_at(schema.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))?;
    let public_owner = schema
        .is_public
        .then(|| {
            trait_file
                .logical_filename()
                .ok()
                .map(|logical| format!("{logical}::{}", schema.name.as_str(ast)))
        })
        .flatten();
    let owner_params = ast.items.type_parameters(schema.type_parameters);
    for &sig_handle in ast.items.state_signatures(schema.machines) {
        let sig = ast.items.state_signature(sig_handle);
        if sig.name.as_str(ast) == member_name {
            return Some((owner_params, sig, public_owner));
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
        encoding::{atom, byte_atom, compound},
        vocabulary::{IndexForm, Label, NameForm, OwnerForm, TypeForm},
    };
    use review_evidence::record::PackageReviewNominalOwner;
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
            let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
                syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
            });
            let (Some(handle), None) = (matches.next(), matches.next()) else {
                return Err(incomplete());
            };
            let (name, is_public) = match ast.root_item(handle) {
                Item::Data(data) => (&data.name, data.is_public),
                Item::TypeAlias(alias) => (&alias.name, alias.is_public),
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Proposition(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_) => return Err(incomplete()),
            };
            let file = files
                .file_at(name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(incomplete)?;
            if !is_public && !file.origin.is_toolchain() {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public type of `{public_owner}`",
                    name.as_str(ast)
                )));
            }
            let path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                name.as_str(ast)
            );
            let identity =
                declarations::nominal_identity_from_parts(file, &path, toolchain_sources)?;
            let owner_atom = match &identity.owner {
                PackageReviewNominalOwner::Package(package) => {
                    byte_atom(OwnerForm::Package, &package.digest())
                }
                PackageReviewNominalOwner::ToolchainSource(source) => {
                    byte_atom(OwnerForm::ToolchainSource, &source.digest)
                }
                PackageReviewNominalOwner::Unresolved => return Err(incomplete()),
            };
            let nominal = compound(
                NameForm::Nominal,
                [owner_atom, atom(Label::Path, &identity.path)],
            );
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
