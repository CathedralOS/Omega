// Admits Build's interpreted providers, host boundary bindings, network/diagnostic/filesystem grants, and runtime supplies before entry.

use diagnostics::Diagnostic;
use package_compilation::build_execution::{
    BuildNetworkInvocation, BuildNetworkPeer, DatagramAccess,
};
use source_compiler::publication::TerminalBuildRequestOperation as Action;

#[derive(Clone, PartialEq, Eq, Default)]
pub(crate) struct BuildProviderScope {
    owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    packages: Option<package_compilation::PackageCompilationInputs>,
    supplied_scope: Option<declaration_scope::PackageDeclarationScope>,
    reach_policy: semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
}

pub(crate) struct AdmittedDatagram {
    pub(crate) access: DatagramAccess,
    pub(crate) boundary: semantic_vocabulary::BoundaryMachineId,
    pub(crate) peer: BuildNetworkPeer,
    pub(crate) call_path: String,
}

fn datagram_access(action: Action) -> Option<DatagramAccess> {
    match action {
        Action::SendDatagram => Some(DatagramAccess::Send),
        Action::ReceiveDatagram => Some(DatagramAccess::ReceiveReply),
        Action::LaunchProgram
        | Action::ArtifactOnly
        | Action::InheritNetwork
        | Action::DelegateProgram
        | Action::RemapDirectory
        | Action::PathDependency
        | Action::BundledDependency
        | Action::GitDependency
        | Action::InputBinding
        | Action::AddBinding
        | Action::ExtendReach
        | Action::ExtendWorkspace
        | Action::CopyBytes
        | Action::PrepareDependency
        | Action::ValidateDependency
        | Action::ValidateBinding
        | Action::LogLine
        | Action::ConfigureTestFixture
        | Action::ConfigureTestEngine
        | Action::ConfigureTestTag
        | Action::SandboxWrite => None,
    }
}

impl AdmittedDatagram {
    fn admit(
        access: DatagramAccess,
        network: &BuildNetworkInvocation,
        root_path: &std::path::Path,
        module: &terminal_psi::TerminalModule,
        machines: Vec<semantic_vocabulary::MachineId>,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut path = Vec::with_capacity(machines.len() + 1);
        for machine in machines {
            let name = module
                .machine(machine)
                .and_then(|body| body.declaration.as_ref())
                .and_then(|decl| module.identities.text(decl.callable))
                .map(|name| {
                    application_identity::type_identity::callable_display_path(name).into_owned()
                })
                .unwrap_or_else(|| format!("{machine:?}"));
            path.push(name);
        }
        let identity = module
            .boundary_machine(boundary)
            .and_then(|decl| module.identities.text(decl.identity))
            .ok_or_else(|| failure("live network import lost its declaration"))?;
        path.push(
            application_identity::type_identity::callable_display_path(identity).into_owned(),
        );
        let path = path.join(" -> ");
        let peer = match network {
            BuildNetworkInvocation::Granted { peer: Some(peer) } => *peer,
            BuildNetworkInvocation::Granted { peer: None } => {
                return Err(failure(format!(
                    "Build `{}` requires Network before entry; no fixed UDP peer was supplied; call path: {path}",
                    root_path.display()
                )));
            }
            BuildNetworkInvocation::Offline => {
                return Err(failure(format!(
                    "Build `{}` requires Network before entry; this Build occurrence has no Network grant; call path: {path}",
                    root_path.display()
                )));
            }
        };
        Ok(Self {
            access,
            boundary,
            peer,
            call_path: path,
        })
    }
}

/// Exact host adapter selected for one admitted Build boundary import before entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BuildHostBinding {
    Request,
    Binding,
    Filesystem,
}

pub(crate) struct BuildProviderInstallation {
    pub(crate) program: terminal_interpreter::TerminalProgram<'static>,
    pub(crate) imports: Vec<semantic_vocabulary::BoundaryMachineId>, // Reachable boundary imports from `execution_requirements`.
    pub(crate) host_bindings: Vec<(semantic_vocabulary::BoundaryMachineId, BuildHostBinding)>, // Admitted host adapters for non-awaited imports.
    pub(crate) diagnostic_output_bytes: Option<u64>,
    pub(crate) network: Vec<AdmittedDatagram>,
    pub(crate) supplies: terminal_interpreter::TerminalRuntimeSupplies,
    pub(crate) awaited: Vec<semantic_vocabulary::BoundaryMachineId>, // Strictly sorted deferred provider-readiness boundaries.
}

impl BuildProviderInstallation {
    /// Admit a side-table Build invocation's interpreted providers, host boundary
    /// bindings (`Request`, `Binding`, `Filesystem`), awaited provider readiness
    /// boundaries, network/diagnostic/filesystem grants, and runtime supplies
    /// directly from [`source_compiler::publication::ProducedTerminalProgram`]
    /// without touching legacy `TypedTrees`.
    pub(crate) fn for_summary(
        produced: &source_compiler::publication::ProducedTerminalProgram,
        diagnostic_output_bytes: Option<u64>,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        network: &BuildNetworkInvocation,
        root_path: &std::path::Path,
    ) -> Result<Self, Vec<Diagnostic>> {
        BuildProviderScope::default().admit_for_summary(
            produced,
            &semantic_vocabulary::dependency_reach::DependencyCallOrigins::default(),
            diagnostic_output_bytes,
            filesystem_scope,
            network,
            root_path,
        )
    }
}

impl BuildProviderScope {
    pub(crate) fn for_packages(
        packages: Option<&package_compilation::PackageCompilationInputs>,
        libraries: &[package_compilation::source_imports::SuppliedBuildLibrary],
        owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> Self {
        use package_compilation::build_declarations::DependencyPurpose;
        let mut reach_policy = packages
            .map(|inputs| inputs.execution_reach_policy(DependencyPurpose::Build))
            .unwrap_or_default();
        reach_policy.root = owner;
        for library in libraries {
            let dependency = library.dependency();
            reach_policy.edges.push(
                semantic_vocabulary::dependency_reach::DependencyServiceEdge {
                    requester: owner,
                    package: dependency.inputs.root(),
                    alias: dependency.alias.clone(),
                    max_reach: library.max_reach().clone(),
                },
            );
            let child = dependency
                .inputs
                .execution_reach_policy(DependencyPurpose::Product);
            reach_policy.extend_package_names(child.package_names);
            reach_policy.edges.extend(child.edges);
            reach_policy
                .service_descriptions
                .extend(child.service_descriptions);
            reach_policy.extend_enabled_unsafe(child.enabled_unsafe);
            if let Some(handoff) = &dependency.generated {
                reach_policy.insert_enabled_unsafe(
                    Some(handoff.package()),
                    *handoff.enabled_unsafe_atoms(),
                );
            }
        }
        Self {
            owner,
            packages: packages.cloned(),
            reach_policy,
            supplied_scope:
                package_compilation::source_imports::SuppliedBuildLibrary::declaration_scope(
                    libraries, owner,
                ),
        }
    }

    pub(crate) fn admit_prepared_unsafe_atoms(
        &mut self,
        atoms: semantic_vocabulary::dependency_reach::UnsafeAtomSet,
    ) {
        self.reach_policy.insert_enabled_unsafe(self.owner, atoms);
    }

    pub(crate) fn selection_scope(
        &self,
        purpose: package_compilation::build_declarations::DependencyPurpose,
    ) -> Option<declaration_scope::PackageDeclarationScope> {
        self.packages
            .as_ref()
            .map(|packages| packages.declaration_scope(purpose))
            .or_else(|| self.supplied_scope.clone())
    }

    pub(crate) fn admit_for_summary(
        &self,
        program: &source_compiler::publication::ProducedTerminalProgram,
        dependency_calls: &semantic_vocabulary::dependency_reach::DependencyCallOrigins,
        diagnostic_output_bytes: Option<u64>,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        network: &BuildNetworkInvocation,
        root_path: &std::path::Path,
    ) -> Result<BuildProviderInstallation, Vec<Diagnostic>> {
        self.admit_with_unsafe_services(
            program,
            dependency_calls,
            None,
            diagnostic_output_bytes,
            filesystem_scope,
            network,
            root_path,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn admit_with_unsafe_services(
        &self,
        program: &source_compiler::publication::ProducedTerminalProgram,
        side_table_dependency_calls: &semantic_vocabulary::dependency_reach::DependencyCallOrigins,
        unsafe_services: Option<&semantic_vocabulary::dependency_reach::UnsafeServices>,
        diagnostic_output_bytes: Option<u64>,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        network: &BuildNetworkInvocation,
        root_path: &std::path::Path,
    ) -> Result<BuildProviderInstallation, Vec<Diagnostic>> {
        let artifact = program.view();
        let module = artifact.module();
        let entry = module
            .entry
            .ok_or_else(|| failure("Build declaration admission has no entry"))?;
        let checked = psi_provider_selections::logical_reach::admit_interpreted_providers(
            artifact,
            Some(
                semantic_vocabulary::source_selections::ProductTarget::Interpreter.canonical_name(),
            ),
        )?;
        let implementations = checked
            .providers()
            .map(|(boundary, machine)| {
                terminal_semantics::callable_values::CallableBoundaryImplementation {
                    boundary,
                    machine,
                }
            })
            .collect::<Vec<_>>();
        let has_source_selections = program.source_selections().is_some();
        if has_source_selections || unsafe_services.is_some() {
            let selections = program
                .source_selections()
                .and_then(|selections| selections.questions_for(artifact))
                .ok_or_else(|| failure("Build lost the source choices for its executable"))?;
            let empty_unsafe = semantic_vocabulary::dependency_reach::UnsafeServices::default();
            let _ = psi_provider_selections::dependency_reach::check(
                module,
                entry,
                &implementations,
                None,
                psi_provider_selections::dependency_reach::SourceReach {
                    policy: &self.reach_policy,
                    unsafe_services: unsafe_services.unwrap_or(&empty_unsafe),
                    imported_calls: &selections.dependency_calls,
                },
                psi_provider_selections::dependency_reach::Findings::Admission,
            )?;
            let authority = self
                .selection_scope(package_compilation::build_declarations::DependencyPurpose::Build);
            let pending = build_model::admission::admit_declaration_selections(
                artifact,
                None,
                entry,
                &checked,
                self.owner,
                authority
                    .as_ref()
                    .map(|a| a as &dyn declaration_scope::DeclarationSelectionAuthority),
            )
            .map_err(failure)?;
            program
                .source_selections()
                .ok_or_else(|| failure("Build lost its source-issued declarations"))?
                .admit_captured_execution(artifact, pending.entry, &pending.calls)
                .map_err(failure)?;
        } else if !self.reach_policy.edges.is_empty() {
            let mut build_policy = self.reach_policy.clone();
            let module_services: Vec<(
                semantic_vocabulary::ServiceId,
                &str,
                &[semantic_vocabulary::ServiceId],
            )> = module
                .interfaces
                .services
                .iter()
                .filter_map(|svc| {
                    let identity = module.identities.text(svc.identity)?;
                    Some((svc.id, identity, svc.parents.as_slice()))
                })
                .collect();
            fn service_short_name(identity: &str) -> Option<&str> {
                if !identity.starts_with("trait-application(") {
                    return Some(identity.rsplit("::").next().unwrap_or(identity));
                }
                if let Some(rest) = identity
                    .strip_prefix(r"trait-application(declaration(nominal\(toolchain-owner\,path\(")
                    && let Some(inner) = rest.strip_suffix(r"\)\)),arguments(),lifetimes())")
                {
                    return Some(inner.rsplit("::").next().unwrap_or(inner));
                }
                if let Some(pos) = identity.rfind(r"path\(") {
                    let after = &identity[pos + 6..];
                    if let Some(end) = after.find(r"\)") {
                        let inner = &after[..end];
                        return Some(inner.rsplit("::").next().unwrap_or(inner));
                    }
                }
                None
            }
            let build_host_protocols = [
                "BuildRequestOperations",
                "BuildBindingOperations",
                "BuildProductOperations",
            ];
            for edge in &mut build_policy.edges {
                let resolved_edge = edge
                    .max_reach
                    .resolve_available(|path| {
                        let needle = path.rsplit("::").next().unwrap_or(path);
                        let mut matched: Vec<String> = Vec::new();
                        let mut queue: Vec<semantic_vocabulary::ServiceId> = Vec::new();
                        for &(svc_id, identity, _) in &module_services {
                            if identity == path || service_short_name(identity) == Some(needle) {
                                queue.push(svc_id);
                            }
                        }
                        if queue.is_empty() {
                            return Ok(None);
                        }
                        let mut seen = Vec::new();
                        while let Some(svc_id) = queue.pop() {
                            if seen.contains(&svc_id) {
                                continue;
                            }
                            seen.push(svc_id);
                            if let Some(&(_, identity, parents)) =
                                module_services.iter().find(|&&(id, ..)| id == svc_id)
                            {
                                matched.push(identity.to_owned());
                                queue.extend_from_slice(parents);
                            }
                        }
                        Ok(Some(matched))
                    })
                    .map_err(failure)?;
                let mut services: Vec<String> =
                    resolved_edge.services().map(str::to_owned).collect();
                for protocol in build_host_protocols {
                    services.push(protocol.to_owned());
                    for &(_, identity, _) in &module_services {
                        if service_short_name(identity) == Some(protocol) {
                            services.push(identity.to_owned());
                        }
                    }
                }
                let deferred: Vec<String> = resolved_edge
                    .deferred_service_paths()
                    .map(str::to_owned)
                    .collect();
                edge.max_reach =
                    semantic_vocabulary::dependency_reach::DependencyReach::from_checked_services(
                        services,
                    )
                    .with_deferred(deferred);
            }
            let empty_unsafe = semantic_vocabulary::dependency_reach::UnsafeServices::default();
            let _ = psi_provider_selections::dependency_reach::check(
                module,
                entry,
                &implementations,
                None,
                psi_provider_selections::dependency_reach::SourceReach {
                    policy: &build_policy,
                    unsafe_services: &empty_unsafe,
                    imported_calls: side_table_dependency_calls,
                },
                psi_provider_selections::dependency_reach::Findings::Admission,
            )?;
        }
        let requests = program
            .build_requests()
            .calls_for(artifact)
            .ok_or_else(|| failure("Build requests lost their artifact custody"))?;
        let bindings = program
            .build_bindings()
            .calls_for(artifact)
            .ok_or_else(|| failure("Build bindings lost their artifact custody"))?;
        let queries = program
            .build_bindings()
            .queries_for(artifact)
            .ok_or_else(|| failure("Build queries lost their artifact custody"))?;
        let filesystem = program
            .build_filesystem()
            .calls_for(artifact)
            .ok_or_else(|| failure("Build filesystem calls lost their artifact custody"))?;
        let mut awaited = Vec::new();
        for call in bindings.iter() {
            if let source_compiler::representations::declaration_selection::BuildSelectionRequest::ProviderReadiness(request) = &call.request {
                awaited.extend_from_slice(&request.requirement.boundaries);
            }
        }
        if awaited.len() > 1 && !awaited.windows(2).all(|pair| pair[0] < pair[1]) {
            if !awaited.is_sorted() {
                awaited.sort_unstable();
            }
            awaited.dedup();
        }

        let mut selected_boundaries: Vec<_> = implementations
            .iter()
            .map(|provider| provider.boundary)
            .collect();
        if selected_boundaries.len() > 1
            && !selected_boundaries.windows(2).all(|pair| pair[0] < pair[1])
        {
            if !selected_boundaries.is_sorted() {
                selected_boundaries.sort_unstable();
            }
            selected_boundaries.dedup();
        }
        let uses_selected_provider = |boundary| {
            contains_sorted_boundary(&selected_boundaries, boundary)
                || contains_sorted_boundary(&awaited, boundary)
        };
        let mut candidate_bindings: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            BuildHostBinding,
        )> = Vec::with_capacity(requests.len() + bindings.len() + queries.len() + filesystem.len());
        for call in requests.iter().filter(|call| {
            datagram_access(call.action).is_none() || !uses_selected_provider(call.site.boundary)
        }) {
            let kind = if call.action.configures_test_group() {
                BuildHostBinding::Binding
            } else {
                BuildHostBinding::Request
            };
            candidate_bindings.push((call.site.boundary, kind));
        }
        for call in bindings.iter() {
            candidate_bindings.push((call.site.boundary, BuildHostBinding::Binding));
        }
        for call in queries.iter() {
            candidate_bindings.push((call.site.boundary, BuildHostBinding::Binding));
        }
        for call in filesystem.iter() {
            let boundary = call.site.boundary;
            let optional =
                crate::build_execution::host::filesystem::installed_operation(call.action);
            if !optional || !uses_selected_provider(boundary) {
                candidate_bindings.push((boundary, BuildHostBinding::Filesystem));
            }
        }
        if let Err(conflict_boundary) = dedup_and_check_host_bindings(&mut candidate_bindings) {
            let name = module
                .boundary_machine(conflict_boundary)
                .and_then(|declaration| module.identities.text(declaration.identity))
                .unwrap_or("<unknown boundary>");
            return Err(failure(format!(
                "Build import `{name}` matched conflicting host bindings before entry"
            )));
        }
        let host_imports: Vec<_> = candidate_bindings
            .iter()
            .map(|(boundary, _)| *boundary)
            .collect();

        let (target_machines, target_layouts) =
            if module.layouts.target_layout_applications.is_empty()
                && !module
                    .access
                    .access_lifecycle_plans
                    .iter()
                    .any(|plan| plan.target.is_some())
            {
                (None, None)
            } else {
                let profile = target::TargetProfile::host();
                let targets =
                    psi_target_layouts::terminal_target_context(artifact, profile.target_name());
                let target_facts = profile
                    .layout_target_facts()
                    .ok_or_else(|| failure("Build host target has no representation facts"))?;
                let layouts =
                    psi_target_layouts::admit_target_layouts(artifact, &targets, &target_facts)
                        .map_err(|reason| {
                            failure(format!("Build selected provider layouts: {reason:?}"))
                        })?;
                (Some(targets), Some(layouts))
            };

        let terminal_program = terminal_interpreter::TerminalProgram::retain(program.retain_code())
            .map_err(|error| {
                vec![
                    diagnostics::Diagnostic::error(error.to_string())
                        .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
                ]
            })?;
        let mut supplies = terminal_program
            .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
                installation: Some(&checked),
                native_code_layouts: None,
                host_imports: &host_imports,
                external_completions: &[],
                entry: None,
                x86_flags: None,
                memory_ordering: None,
                target_machines: target_machines.as_ref(),
                target_layouts: target_layouts.as_ref(),
            })
            .map_err(|reason| failure(format!("Build selected provider supplies: {reason:?}")))?;
        for &boundary in &awaited {
            supplies = terminal_program
                .defer_component(supplies, boundary)
                .map_err(|error| failure(format!("Build awaited provider: {error:?}")))?;
        }
        let mut network_calls = requests
            .iter()
            .filter(|call| !uses_selected_provider(call.site.boundary))
            .filter_map(|call| Some((call, datagram_access(call.action)?)))
            .peekable();
        // Only compute per-import call paths when the Build actually contains
        // live datagram requests that need a call-path diagnostic on refusal.
        let (demand, import_paths) = if network_calls.peek().is_some() {
            terminal_program.execution_requirements_with_import_paths(Some(&supplies))
        } else {
            terminal_program
                .execution_requirements(Some(&supplies))
                .map(|demand| (demand, terminal_interpreter::TerminalImportPaths::default()))
        }
        .map_err(|reason| {
            failure(format!(
                "Build selected provider execution closure: {reason:?}"
            ))
        })?;
        let mut live_calls = Vec::new();
        for (call, access) in
            network_calls.filter(|(call, _)| demand.imports.contains(&call.site.boundary))
        {
            if live_calls
                .iter()
                .any(|admitted: &AdmittedDatagram| admitted.boundary == call.site.boundary)
            {
                continue;
            }
            let machines = import_paths
                .call_path(call.site.boundary)
                .ok_or_else(|| failure("live network import lost its call path"))?;
            live_calls.push(AdmittedDatagram::admit(
                access,
                network,
                root_path,
                module,
                machines,
                call.site.boundary,
            )?);
        }
        if diagnostic_output_bytes.is_none()
            && let Some(call) = requests.iter().find(|row| {
                row.action == Action::SandboxWrite && demand.imports.contains(&row.site.boundary)
            })
        {
            let name = module
                .boundary_machine(call.site.boundary)
                .and_then(|decl| module.identities.text(decl.identity))
                .unwrap_or("<unknown boundary>");
            return Err(failure(format!(
                "Build requires `{name}` before entry; the caller supplied no bounded StandardOutput diagnostic sink"
            )));
        }
        use source_compiler::publication::TerminalBuildFilesystemOperation as Fs;
        for call in filesystem
            .iter()
            .filter(|call| demand.imports.contains(&call.site.boundary))
        {
            match call.action {
                Fs::ReadAll | Fs::OpenFile | Fs::ReadFile | Fs::CloseFile
                    if !filesystem_scope.has_captured_files() =>
                {
                    return Err(failure(
                        "Build requires captured filesystem input for the installed reader before entry",
                    ));
                }
                Fs::WriteAll | Fs::CreateDirectory
                    if !filesystem_scope.has_private_staging()
                        || !filesystem_scope.has_captured_files() =>
                {
                    return Err(failure(
                        "Build filesystem mutation requires captured package input and private staging before entry",
                    ));
                }
                Fs::ResolveSource
                | Fs::ResolveOutput
                | Fs::Require
                | Fs::CanComplete
                | Fs::Complete
                | Fs::Fail
                | Fs::RequiredPath
                | Fs::ReadAll
                | Fs::WriteAll
                | Fs::CreateDirectory
                | Fs::MapDirectory
                | Fs::ForwardDirectory
                | Fs::OpenFile
                | Fs::ReadFile
                | Fs::CloseFile
                | Fs::MemoryCreate
                | Fs::MemoryWrite
                | Fs::MemoryRead
                | Fs::MemoryIntoView
                | Fs::MemoryBorrowView
                | Fs::MemoryBorrowMutableView
                | Fs::DirectoryView => {}
            }
        }
        let missing_diagnostic = |slot: semantic_vocabulary::BoundaryMachineId| {
            let requirement = module
                .boundary_machine(slot)
                .and_then(|declaration| module.identities.text(declaration.identity));
            Diagnostic::error(format!(
                "Build requires `{}` before entry; no interpreter provider or host binding was supplied",
                requirement.unwrap_or("<unknown boundary>"),
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
        };
        let mut errors: Vec<_> = demand
            .missing_providers
            .iter()
            .map(|&slot| missing_diagnostic(slot))
            .collect();
        let mut host_bindings = if errors.is_empty() {
            Vec::with_capacity(demand.imports.len())
        } else {
            Vec::new()
        };
        for &slot in &demand.imports {
            if contains_sorted_boundary(&awaited, slot) {
                continue;
            }
            match lookup_sorted_host_binding(&candidate_bindings, slot) {
                Some(kind) => {
                    if errors.is_empty() {
                        host_bindings.push((slot, kind));
                    }
                }
                None => errors.push(missing_diagnostic(slot)),
            }
        }
        if !errors.is_empty() {
            return Err(errors);
        }
        Ok(BuildProviderInstallation {
            program: terminal_program,
            imports: demand.imports,
            host_bindings,
            network: live_calls,
            supplies,
            awaited,
            diagnostic_output_bytes,
        })
    }
}

#[inline]
fn contains_sorted_boundary(
    sorted: &[semantic_vocabulary::BoundaryMachineId],
    target: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = sorted[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    last_index > 1 && sorted[1..last_index].binary_search(&target).is_ok()
}

#[inline]
fn lookup_sorted_host_binding(
    sorted: &[(semantic_vocabulary::BoundaryMachineId, BuildHostBinding)],
    target: semantic_vocabulary::BoundaryMachineId,
) -> Option<BuildHostBinding> {
    let &(first, first_kind) = sorted.first()?;
    if target < first {
        return None;
    }
    if target == first {
        return Some(first_kind);
    }
    let last_index = sorted.len() - 1;
    if last_index == 0 {
        return None;
    }
    let (last, last_kind) = sorted[last_index];
    if target > last {
        return None;
    }
    if target == last {
        return Some(last_kind);
    }
    if last_index <= 1 {
        return None;
    }
    let offset = sorted[1..last_index]
        .binary_search_by_key(&target, |(boundary, _)| *boundary)
        .ok()?;
    Some(sorted[1 + offset].1)
}

fn dedup_and_check_host_bindings(
    bindings: &mut Vec<(semantic_vocabulary::BoundaryMachineId, BuildHostBinding)>,
) -> Result<(), semantic_vocabulary::BoundaryMachineId> {
    if bindings.len() <= 1 || bindings.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return Ok(());
    }
    if !bindings.is_sorted_by_key(|(boundary, _)| *boundary) {
        bindings.sort_unstable_by_key(|(boundary, _)| *boundary);
    }
    let mut write_index = 1usize;
    for read_index in 1..bindings.len() {
        let (boundary, kind) = bindings[read_index];
        let (previous_boundary, previous_kind) = bindings[write_index - 1];
        if boundary == previous_boundary {
            if kind != previous_kind {
                return Err(boundary);
            }
        } else {
            if write_index != read_index {
                bindings[write_index] = (boundary, kind);
            }
            write_index += 1;
        }
    }
    bindings.truncate(write_index);
    Ok(())
}

fn failure(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
    ]
}

#[cfg(test)]
mod tests {
    use super::{
        BuildHostBinding, contains_sorted_boundary, dedup_and_check_host_bindings,
        lookup_sorted_host_binding,
    };
    use semantic_vocabulary::BoundaryMachineId;

    fn boundary_id(raw: u64) -> BoundaryMachineId {
        BoundaryMachineId::new(raw).expect("non-zero boundary id")
    }

    #[test]
    fn dedup_and_check_host_bindings_merges_matching_and_rejects_conflicts() {
        let mut bindings = vec![
            (boundary_id(30), BuildHostBinding::Filesystem),
            (boundary_id(10), BuildHostBinding::Request),
            (boundary_id(30), BuildHostBinding::Filesystem),
            (boundary_id(20), BuildHostBinding::Binding),
        ];
        dedup_and_check_host_bindings(&mut bindings).expect("matching duplicates deduplicate");
        assert_eq!(
            bindings,
            vec![
                (boundary_id(10), BuildHostBinding::Request),
                (boundary_id(20), BuildHostBinding::Binding),
                (boundary_id(30), BuildHostBinding::Filesystem),
            ]
        );
        // Strictly ascending input takes the zero-write fast path.
        dedup_and_check_host_bindings(&mut bindings).expect("strictly ascending bindings stay ok");
        assert_eq!(lookup_sorted_host_binding(&bindings, boundary_id(5)), None);
        assert_eq!(
            lookup_sorted_host_binding(&bindings, boundary_id(10)),
            Some(BuildHostBinding::Request)
        );
        assert_eq!(
            lookup_sorted_host_binding(&bindings, boundary_id(20)),
            Some(BuildHostBinding::Binding)
        );
        assert_eq!(
            lookup_sorted_host_binding(&bindings, boundary_id(30)),
            Some(BuildHostBinding::Filesystem)
        );
        assert_eq!(lookup_sorted_host_binding(&bindings, boundary_id(40)), None);

        let sorted_ids = [boundary_id(10), boundary_id(20), boundary_id(30)];
        assert!(!contains_sorted_boundary(&sorted_ids, boundary_id(5)));
        assert!(contains_sorted_boundary(&sorted_ids, boundary_id(10)));
        assert!(contains_sorted_boundary(&sorted_ids, boundary_id(20)));
        assert!(contains_sorted_boundary(&sorted_ids, boundary_id(30)));
        assert!(!contains_sorted_boundary(&sorted_ids, boundary_id(40)));

        bindings.push((boundary_id(20), BuildHostBinding::Request));
        assert_eq!(
            dedup_and_check_host_bindings(&mut bindings),
            Err(boundary_id(20))
        );
    }
}
