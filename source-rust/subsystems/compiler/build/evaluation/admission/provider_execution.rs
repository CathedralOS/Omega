//! Admit Build's published provider choices and reachable imports before entry.
//! Package authority comes from the supplied Build graph. Selecting a provider
//! cannot grant that graph a host operation.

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
        _ => None,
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
    pub(crate) imports: Vec<semantic_vocabulary::BoundaryMachineId>,
    pub(crate) host_bindings: Vec<(semantic_vocabulary::BoundaryMachineId, BuildHostBinding)>,
    pub(crate) diagnostic_output_bytes: Option<u64>,
    pub(crate) network: Vec<AdmittedDatagram>,
    pub(crate) supplies: terminal_interpreter::TerminalRuntimeSupplies,
    pub(crate) awaited: Vec<semantic_vocabulary::BoundaryMachineId>,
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
            reach_policy.package_names.extend(child.package_names);
            reach_policy.edges.extend(child.edges);
            reach_policy.enabled_unsafe.extend(child.enabled_unsafe);
            if let Some(handoff) = &dependency.generated {
                reach_policy.enabled_unsafe.insert(
                    Some(handoff.package()),
                    handoff.enabled_unsafe_atoms().clone(),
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
        atoms: std::collections::BTreeSet<semantic_vocabulary::dependency_reach::UnsafeAtom>,
    ) {
        self.reach_policy.enabled_unsafe.insert(self.owner, atoms);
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

    pub(crate) fn admit(
        &self,
        program: &source_compiler::publication::ProducedTerminalProgram,
        prepared: &source_compiler::publication::AcceptedTerminalSource,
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
        let selections = program
            .source_selections()
            .and_then(|selections| selections.questions_for(artifact))
            .ok_or_else(|| failure("Build lost the source choices for its executable"))?;
        let _ = psi_provider_selections::dependency_reach::check(
            module,
            entry,
            &implementations,
            None,
            psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &prepared.unsafe_services()?,
                imported_calls: &selections.dependency_calls,
            },
            psi_provider_selections::dependency_reach::Findings::Admission,
        )?;
        let authority =
            self.selection_scope(package_compilation::build_declarations::DependencyPurpose::Build);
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
        awaited.sort_unstable();
        awaited.dedup();

        let uses_selected_provider = |boundary| {
            implementations
                .iter()
                .any(|provider| provider.boundary == boundary)
                || awaited.binary_search(&boundary).is_ok()
        };
        let mut candidate_bindings: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            BuildHostBinding,
        )> = Vec::new();
        let mut record_host_binding =
            |boundary: semantic_vocabulary::BoundaryMachineId, kind: BuildHostBinding| {
                match candidate_bindings.binary_search_by_key(&boundary, |(entry, _)| *entry) {
                    Ok(index) => {
                        if candidate_bindings[index].1 != kind {
                            let name = module
                                .boundary_machine(boundary)
                                .and_then(|declaration| {
                                    module.identities.text(declaration.identity)
                                })
                                .unwrap_or("<unknown boundary>");
                            return Err(failure(format!(
                                "Build import `{name}` matched conflicting host bindings before entry"
                            )));
                        }
                    }
                    Err(index) => candidate_bindings.insert(index, (boundary, kind)),
                }
                Ok(())
            };
        for call in requests.iter().filter(|call| {
            datagram_access(call.action).is_none() || !uses_selected_provider(call.site.boundary)
        }) {
            let kind = if call.action.configures_test_group() {
                BuildHostBinding::Binding
            } else {
                BuildHostBinding::Request
            };
            record_host_binding(call.site.boundary, kind)?;
        }
        for call in bindings.iter() {
            record_host_binding(call.site.boundary, BuildHostBinding::Binding)?;
        }
        for call in queries.iter() {
            record_host_binding(call.site.boundary, BuildHostBinding::Binding)?;
        }
        for call in filesystem.iter() {
            let boundary = call.site.boundary;
            let optional =
                crate::build_execution::host::filesystem::installed_operation(call.action);
            if !optional || !uses_selected_provider(boundary) {
                record_host_binding(boundary, BuildHostBinding::Filesystem)?;
            }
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

        let program = terminal_interpreter::TerminalProgram::borrow(artifact).map_err(|error| {
            vec![
                diagnostics::Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
        })?;
        let mut supplies = program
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
            supplies = program
                .defer_component(supplies, boundary)
                .map_err(|error| failure(format!("Build awaited provider: {error:?}")))?;
        }
        let mut network_calls = requests
            .iter()
            .filter(|call| !uses_selected_provider(call.site.boundary))
            .filter_map(|call| Some((call, datagram_access(call.action)?)))
            .peekable();
        let (demand, import_paths) = if network_calls.peek().is_some() {
            program.execution_requirements_with_import_paths(Some(&supplies))
        } else {
            program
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
                _ => {}
            }
        }
        let missing = demand
            .missing_providers
            .iter()
            .chain(demand.imports.iter().filter(|slot| {
                host_imports.binary_search(slot).is_err() && awaited.binary_search(slot).is_err()
            }));
        let errors: Vec<_> = missing.map(|slot| {
            let requirement = module.boundary_machine(*slot)
                .and_then(|declaration| module.identities.text(declaration.identity));
            Diagnostic::error(format!(
                "Build requires `{}` before entry; no interpreter provider or host binding was supplied",
                requirement.unwrap_or("<unknown boundary>"),
            )).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)
        }).collect();
        if !errors.is_empty() {
            return Err(errors);
        }
        let host_bindings = demand
            .imports
            .iter()
            .filter(|slot| awaited.binary_search(slot).is_err())
            .map(|slot| {
                let kind = candidate_bindings
                    .binary_search_by_key(slot, |(boundary, _)| *boundary)
                    .map(|index| candidate_bindings[index].1)
                    .map_err(|_| {
                        failure("admitted Build import lost its exact host binding before entry")
                    })?;
                Ok((*slot, kind))
            })
            .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
        Ok(BuildProviderInstallation {
            imports: demand.imports,
            host_bindings,
            network: live_calls,
            supplies,
            awaited,
            diagnostic_output_bytes,
        })
    }
}

fn failure(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
    ]
}
