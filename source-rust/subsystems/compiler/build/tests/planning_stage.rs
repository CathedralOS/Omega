// Integration tests covering `prepare`/`interpret` planning-stage behavior:
// provider selections, successor views, Build-library supply, staging/output
// isolation, foreign export locators, target partitioning, and side-table
// publication.

#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

use package_compilation::BuildExecutionInputs;
use package_compilation::build_declarations::BuildDeclaration;
use package_manager::{
    operations::begin_local_project_preparation, resolution::source::ExecutedSourceResolution,
};
use project_build::{PlanningRequest, PlanningSources, interpret, prepare};
use semantic_vocabulary::NativeBindingLocator;
use std::sync::OnceLock;
use target::TargetProfile;

/// Serves declaration queries for builds that inspect their own Product declarations
/// (such as `source/library/system/build.omg` via `|reflect|::parameter`).
struct ProductQueries<'a> {
    root: &'a package_manager::resolution::source::AcquiredBuildSource, // Captured root package backing `declared_source` queries.
}

impl project_build::PlanningServices for ProductQueries<'_> {
    fn query_dependencies(
        &mut self,
        _activation: &project_build::build_execution::TerminalBuildActivation,
        _query: &project_build::build_execution::host::bindings::BuildProductQuery,
    ) -> Result<
        Vec<package_compilation::source_imports::ProductQueryDependency>,
        project_build::build_execution::CompileFailure,
    > {
        Ok(Vec::new())
    }

    fn declared_source(
        &mut self,
        activation: &project_build::build_execution::TerminalBuildActivation,
    ) -> Result<
        Option<package_compilation::PackageCompilationInputs>,
        project_build::build_execution::CompileFailure,
    > {
        self.root
            .declared_source_inputs(activation)
            .map(Some)
            .map_err(|reason| vec![diagnostics::Diagnostic::error(reason)].into())
    }
}

#[test]
fn alpha_service_defaults_are_returned_by_the_standard_library_build() {
    use semantic_vocabulary::source_selections::ProductTarget;
    use source_declarations::declaration_selection::BuildOperation;

    configure_library();
    let build_path = fixture_repository::root().join("source/library/system/build.omg");
    let standard_package =
        begin_local_project_preparation(&build_path, &[TargetProfile::AlphaBootstrap], true)
            .unwrap()
            .acquire_root()
            .unwrap();
    let files = standard_package.source_capture().tree();
    let standard = files
        .read_to_string(std::path::Path::new("build.omg"))
        .unwrap();
    let exit = "Build::select_provider::<|process|::ProcessExit, |process_exit|::NativeProcessExit>(builder, alpha_bootstrap);";
    let console = "Build::select_provider::<|console|::Console, |console|::AlphaConsole>(builder, alpha_bootstrap);";
    assert_eq!(standard.matches(exit).count(), 1);
    assert_eq!(standard.matches(console).count(), 1);
    let selected_console = (
        "|console|::Console",
        "|console|::AlphaConsole",
        "configure_console",
    );
    let selected_exit = (
        "|process|::ProcessExit",
        "|process_exit|::NativeProcessExit",
        "configure_process_exit",
    );
    for (source, expected) in [
        (standard.as_ref(), vec![selected_console, selected_exit]),
        (&standard.replace(exit, ""), vec![selected_console]),
        (&standard.replace(console, ""), vec![selected_exit]),
    ] {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "system-alpha-service-selections",
            false,
        )
        .unwrap();
        for (path, _) in files
            .entries()
            .filter(|(path, _)| path.extension().is_some_and(|ext| ext == "omg"))
        {
            let destination = temp.path().join(path);
            std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
            std::fs::write(destination, files.read_to_string(path).unwrap().as_bytes()).unwrap();
        }
        let root = temp.path().join("build.omg");
        std::fs::write(&root, source).unwrap();
        let project =
            begin_local_project_preparation(&root, &[TargetProfile::AlphaBootstrap], true).unwrap();
        let acquired = project.acquire_root().unwrap();
        let prepared = prepare(
            PlanningRequest {
                root: &acquired.entry_path(),
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let evaluated = interpret(prepared, &mut ProductQueries { root: &acquired })
            .unwrap()
            .complete(None)
            .unwrap();
        let mut alpha = Vec::new();
        for event in &evaluated.configuration.product_selection_requests {
            if event.target == Some(ProductTarget::AlphaBootstrap)
                && event.request.operation == BuildOperation::ProviderSelection
            {
                let [service, provider] = event.request.operands.as_ref() else {
                    panic!("provider selection needs its service and provider");
                };
                // Rows keep the authored, file-qualified service and provider names.
                if matches!(
                    service.path.as_ref(),
                    "|console|::Console" | "|process|::ProcessExit"
                ) {
                    let span = event
                        .selecting_machine
                        .expect("provider selection author")
                        .span;
                    let author = &source[span.start..span.end];
                    alpha.push((service.path.as_ref(), provider.path.as_ref(), author));
                }
            }
        }
        alpha.sort_unstable();
        assert_eq!(alpha, expected);
    }
}

#[test]
fn successor_admission_reads_the_last_settings_written_by_the_build() {
    use platform_custody::temporary_directory::TemporaryDirectory;

    configure_library();
    for (writes, accepted) in [
        ("builder.tests.disabled = true;", false),
        ("builder.proof.index_expansion_terms = 63;", false),
        (
            "builder.tests.disabled = true; builder.tests.disabled = false;",
            true,
        ),
    ] {
        let temp = TemporaryDirectory::create("successor-settings", false).unwrap();
        let entry = temp.path().join("build.omg");
        std::fs::write(
            &entry,
            format!(
                r#"machine build(builder: @mutable BuildPlan) {{
            {writes}
            builder.product = BuildProduct::InterpretedBuild {{ entry: "next.omg" }};
        }}"#
            ),
        )
        .unwrap();
        std::fs::write(
            temp.path().join("next.omg"),
            r#"machine build(b: @mutable BuildPlan) {
            b.product = BuildProduct::Package { name: "terminal" };
        }"#,
        )
        .unwrap();
        let project =
            begin_local_project_preparation(&entry, &[TargetProfile::LinuxX64], true).unwrap();
        let acquired = project.acquire_root().unwrap();
        let prepared = prepare(
            PlanningRequest {
                root: &entry,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let result = interpret(prepared, &mut ())
            .unwrap()
            .finish_successor(Vec::new());
        if accepted {
            result.unwrap();
        } else {
            let errors = result
                .err()
                .expect("successor ignored a nondefault setting")
                .into_diagnostics();
            assert!(
                errors.iter().any(|diagnostic| diagnostic
                    .message
                    .contains("unsupported executable selection or setting")),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn successor_runs_the_entry_and_helper_in_the_view_supplied_by_its_invoker() {
    use platform_custody::temporary_directory::TemporaryDirectory;

    configure_library();
    let temporary = TemporaryDirectory::create("issued-successor-view", false).unwrap();
    let root = temporary.path();
    let entry = root.join("build.omg");
    std::fs::create_dir(root.join("generated")).unwrap();
    std::fs::write(
        &entry,
        r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::InterpretedBuild { entry: "generated/configure.omg" };
    }"#,
    )
    .unwrap();
    // An ordinary generator supplies files to this invocation before capture.
    std::fs::write(
        root.join("generated/configure.omg"),
        r#"use generated/policy.omg;
        machine build(builder: @mutable BuildPlan) { |policy|::configure(builder); }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("generated/policy.omg"),
        r#"public machine configure(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "from_generated_files" };
    }"#,
    )
    .unwrap();
    let project =
        begin_local_project_preparation(&entry, &[TargetProfile::LinuxX64], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let run = |path: &std::path::Path, sources| {
        let prepared = prepare(
            PlanningRequest {
                root: path,
                sources,
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        interpret(prepared, &mut ()).unwrap()
    };
    let returned = run(&entry, PlanningSources::Captured(acquired.source_capture()));
    // Replacing every generated file on the host cannot change that return.
    std::fs::rename(root.join("generated"), root.join("withdrawn")).unwrap();
    std::fs::create_dir(root.join("generated")).unwrap();
    std::fs::write(root.join("generated/configure.omg"), "machine build() {}").unwrap();
    let successor = returned.finish_successor(Vec::new()).unwrap();
    let next_entry = successor.path().to_owned();
    let result = run(&next_entry, PlanningSources::Successor(successor));
    let Some(BuildDeclaration::Package(package)) = result.returned().declaration() else {
        panic!("expected the package declared by the captured helper");
    };
    assert_eq!(package.name.as_str(), "from_generated_files");
}

#[test]
fn authored_build_returns_its_application_and_target_bindings() {
    configure_library();
    let fixture = fixture_repository::root()
        .join("tests/fixtures/providers/run/native_boundary_supply/main.omg");
    let project =
        begin_local_project_preparation(&fixture, &[TargetProfile::LinuxX64], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let capture = acquired.source_capture();
    let root = acquired.entry_path();
    let evaluation = prepare(
        PlanningRequest {
            root: &root,
            sources: PlanningSources::Captured(capture),
            execution: BuildExecutionInputs::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .unwrap();

    let mut stage = interpret(evaluation, &mut ()).unwrap();
    let Some(BuildDeclaration::Application(application)) = stage.returned().declaration() else {
        panic!("the captured Build must return an application");
    };
    assert_eq!(application.name.as_str(), "native_boundary_supply");
    let observed = stage.observe_source_declaration().unwrap();
    assert_eq!(
        observed.source_capture().normalized().content_identity,
        capture.normalized().content_identity
    );
    assert!(!observed.is_settled());
    // The same source bytes under a different requested inventory do not own this return.
    use package_compilation::{BuildSourceCaptureObligation, BuildSourceCaptureRequest};
    let selected = BuildSourceCaptureRequest::new([
        (b"main.omg".to_vec(), BuildSourceCaptureObligation::Required),
        (
            b"build.omg".to_vec(),
            BuildSourceCaptureObligation::Required,
        ),
        (
            b"unused.omg".to_vec(),
            BuildSourceCaptureObligation::Optional,
        ),
    ])
    .unwrap();
    let scoped = project.acquire_selected_root(&selected).unwrap();
    assert_eq!(scoped.source_capture().tree(), capture.tree());
    assert_ne!(
        scoped.source_capture().selection_identity(),
        capture.selection_identity()
    );
    assert!(scoped.declare_build(stage.returned()).is_err());
    assert!(
        scoped
            .declare_source_result(&stage.source_result().unwrap())
            .is_err()
    );
    let mut acquisitions = project.source_acquisitions().unwrap();
    let acquired = acquisitions.retain_root(acquired).unwrap();
    let declaration = acquired.declare_build(stage.returned()).unwrap();
    let subject = declaration.identity();
    let mut next = declaration.resolve().unwrap();
    let mut dependency_ordinal = 0;
    let graph = loop {
        match next {
            ExecutedSourceResolution::Complete(graph) => break graph,
            ExecutedSourceResolution::Request(pending) => {
                let package_manager::resolution::source::AcquiredSourceSelection::Source(source) =
                    acquisitions
                        .acquire_issued(
                            &acquired,
                            stage.returned().requests(),
                            package_compilation::build_declarations::DependencyPurpose::Product,
                            dependency_ordinal,
                        )
                        .unwrap()
                else {
                    panic!("unexpected workspace dependency");
                };
                dependency_ordinal += 1;
                match pending.select(source).unwrap() {
                    package_manager::resolution::source::BuildSourceAcquisition::Reused(
                        _,
                        resolved,
                    ) => {
                        next = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Execute(
                        dependency,
                    ) => {
                        let dep_entry = dependency.entry_path();
                        let dep_prepared = prepare(
                            PlanningRequest {
                                root: &dep_entry,
                                sources: PlanningSources::Captured(dependency.source_capture()),
                                execution: BuildExecutionInputs::default(),
                                artifact_only: false,
                            },
                            Default::default(),
                            Default::default(),
                        )
                        .unwrap();
                        let dep_stage = interpret(
                            dep_prepared,
                            &mut ProductQueries {
                                root: dependency.acquired_source(),
                            },
                        )
                        .unwrap();
                        let dep_declaration = dependency
                            .acquired_source()
                            .declare_build(dep_stage.returned())
                            .unwrap();
                        let (_, resolved) = dependency.complete_declared(&dep_declaration).unwrap();
                        next = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Workspace {
                        ..
                    } => panic!("unexpected workspace dependency"),
                }
            }
        }
    };
    let inputs = graph
        .join_source_result(subject, &mut stage.source_result().unwrap())
        .unwrap();
    let product = stage.open_product(Some(&inputs)).unwrap();
    assert!(product.source().product_sources.is_none());
    assert!(
        product
            .source()
            .parsed
            .files
            .selected_files()
            .any(|file| file.path.as_ref() == root.as_path())
    );
    assert_eq!(product.package_inputs().unwrap().root(), subject);
    let planned = product.product_stage(&[TargetProfile::LinuxX64]).unwrap();
    let program = planned
        .program(TargetProfile::LinuxX64, Vec::new())
        .unwrap();
    let compiler::Program::Source { source, target, .. } = &program else {
        panic!("the named project must produce a source request");
    };
    assert_eq!(source.product.subject, Some(subject));
    assert_eq!(source.product.calling_targets, &["linux_x86_64"]);
    assert!(std::ptr::eq(
        source.product.build_accounting.unwrap(),
        &product.evaluated().source_completion_accounting,
    ));
    assert_eq!(
        target.settings.application.name.as_deref(),
        Some("native_boundary_supply")
    );
    assert_eq!(source.product.policy.native_bindings.len(), 4);
    assert!(source.product.native_bindings.evaluation.is_some());
    let computed = &product.evaluated().configuration;
    let [checked_build] = computed.accepted_builds.as_slice() else {
        panic!("this Build executes one published program");
    };
    assert_eq!(
        product.evaluated().subject_validation,
        project_build::build_execution::BuildSubjectValidation::Checked
    );
    let checked = checked_build.view();
    assert_eq!(checked.closed_module().identity(), checked.identity());
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = checked.module().entry else {
        panic!("the authored Build selects a checked source machine");
    };
    assert!(
        checked
            .module()
            .machine(entry)
            .unwrap()
            .declaration
            .is_some()
    );
    assert_eq!(
        source
            .product
            .native_bindings
            .evaluation
            .as_ref()
            .unwrap()
            .terminal_code,
        checked.custody_identity().semantic()
    );
    assert_eq!(computed.root_binding_requests.len(), 6);
    assert!(
        computed
            .root_binding_requests
            .iter()
            .any(|binding| binding.slot.as_ref() == "alpha_bootstrap::ProgramEntry")
    );
    assert_eq!(computed.native_binding_requests.len(), 4);
    for (target, syscall) in [("linux_x86_64", 39), ("linux_arm64", 172)] {
        let binding = computed
            .native_binding_requests
            .iter()
            .find(|row| row.target.canonical_name() == target)
            .expect("Build issued the target's native binding");
        assert_eq!(
            binding.locator,
            NativeBindingLocator::Syscall { number: syscall }
        );
    }
    let compiler::Artifact::Native(output) = compiler::compile(
        compiler::CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .expect("the selected getpid binding must reach the native emitter")
    .artifact
    else {
        panic!("the Linux request must yield a native executable");
    };
    let artifact = output.retained_native_artifact().unwrap();
    assert!(artifact.image().output().bytes.starts_with(b"\x7fELF"));
    let module = artifact.psi_artifact().semantic_module();
    let [entry] = module.interfaces.program_entry_contracts.as_slice() else {
        panic!("the selected Linux entry must be the only published physical entry");
    };
    assert_eq!(entry.target.as_ref(), "linux_x86_64");
    // The declaration roster covers all targets. The package provider uses the default
    // calling convention and only the selected syscall contributes a foreign ABI.
    let package =
        build_consent::source_acquisition::bundled_store::format_hex_digest(&subject.digest());
    assert_eq!(module.interfaces.calling_signatures.len(), 2);
    let mut machine_names = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        let declaration = &boundary.declaration.as_ref().unwrap().source;
        assert_eq!(declaration.callable, boundary.identity);
        let name = module
            .identities
            .text(declaration.machine.identity())
            .unwrap();
        machine_names.push(name);
        if name == "LinuxArm64HostProcessId::get" {
            continue;
        }
        let abi = module.boundary_calling_abi(boundary.id).unwrap();
        assert_eq!(abi.requirement_identity, boundary.identity);
        assert_eq!(abi.default_eligible, name == "HostProcessId::get");
        if !abi.default_eligible {
            assert_eq!(
                module
                    .calling_abi_identity(boundary.id)
                    .unwrap()
                    .requirement_identity
                    .as_ref(),
                format!("package:{package}::main.omg::LinuxX86HostProcessId::get")
            );
        }
    }
    machine_names.sort_unstable();
    assert_eq!(
        machine_names,
        [
            "HostProcessId::get",
            "LinuxArm64HostProcessId::get",
            "LinuxX86HostProcessId::get"
        ]
    );
    // A saved program enters with the receiving host's installation. The
    // source Build's syscall choice cannot authorize an otherwise empty host.
    let reopened = std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.psi_artifact().to_bytes())
            .unwrap(),
    );
    let profile = TargetProfile::LinuxX64;
    let host = psi_authorization::HostProducerTrust::accept("checked project fixture");
    let authorized = psi_authorization::authorize_terminal_artifact(reopened, Some(&host)).unwrap();
    let settings = Default::default();
    let saved = compiler::Program::Psi {
        target: compiler::NativeTarget {
            profile,
            installation: compiler::TargetProviderInstallation::new(
                authorized.identity(),
                profile,
                Default::default(),
            ),
            requested_boundaries: Vec::new(),
            application: Default::default(),
            optimizations: &settings,
            behavior_exclusions: &[],
            x86_features: target::X86FeatureSet::EMPTY,
            x86_scalar_fma_provider: None,
        },
        program: authorized,
    };
    let refusal = compiler::compile(
        compiler::CompileRequest::Native {
            program: saved,
            entry_memory: &[],
        },
        Default::default(),
    )
    .err()
    .expect("a saved program needs the receiving host's process-ID provider")
    .into_diagnostics();
    assert!(
        refusal
            .iter()
            .any(|diagnostic| diagnostic.message.contains("has no provider")
                && diagnostic.message.contains("HostProcessId")),
        "{refusal:?}",
    );
}

fn configure_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        package_compilation::toolchain_library::configure(
            &fixture_repository::root().join("source/library"),
        )
        .unwrap()
    });
}

fn cold_dependency_fixture(
    children: usize,
) -> platform_custody::temporary_directory::TemporaryDirectory {
    configure_library();
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "cold-dependency-open",
        false,
    )
    .unwrap();
    let root = directory.path().canonicalize().unwrap();
    let mut script = String::from(
        "use {omega}/build/dependency.omg;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"root\" };\n",
    );
    for index in 0..children {
        let name = format!("child_{index}");
        let child = root.join(&name);
        std::fs::create_dir(&child).unwrap();
        std::fs::write(child.join("build.omg"), format!("machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"{name}\" }}; }}\n")).unwrap();
        std::fs::write(
            child.join("public.omg"),
            "public machine value() -> u32 { 7 }\n",
        )
        .unwrap();
        script.push_str(&format!("    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: \"{name}\" }}));\n"));
    }
    script.push_str("}\n");
    let entry = root.join("build.omg");
    std::fs::write(&entry, script).unwrap();
    std::fs::write(root.join("root.omg"), "machine root() {}\n").unwrap();
    directory
}
#[test]
fn cold_dependency_open_reproduces_the_product() {
    let directory = cold_dependency_fixture(100);
    let root = directory.path().canonicalize().unwrap();
    let first = measure_cold_dependency_open(&root);
    assert_same_product(&first, &measure_cold_dependency_open(&root));
}

#[test]
fn compiler_foundation_open_reproduces_the_product() {
    configure_library();
    let entry = fixture_repository::root().join("source/subsystems/compiler/foundation/build.omg");
    let profile = TargetProfile::WindowsX64;
    let open = || {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "foundation-open",
            false,
        )
        .unwrap();
        let products = package_manager::project::open_products(
            package_manager::project::ProjectInput::File(&entry),
            &[profile],
            true,
            false,
            directory.path(),
            Default::default(),
        )
        .unwrap();
        products.into_single().unwrap().0
    };
    let first = open();
    assert!(
        first
            .package_inputs()
            .unwrap()
            .dependency_build_handoffs()
            .next()
            .is_some()
    );
    assert_same_product(&first, &open());
}

fn assert_same_product(
    first: &project_build::PlannedProduct,
    second: &project_build::PlannedProduct,
) {
    assert!(
        first
            .evaluated()
            .same_product_and_observations(second.evaluated())
    );
    assert_eq!(first.package_inputs(), second.package_inputs());
    assert_eq!(first.source().parsed.roots, second.source().parsed.roots);
    assert_eq!(
        first.source().parsed.imports,
        second.source().parsed.imports
    );
    assert!(
        first.source().parsed.files.selected_files().eq(second
            .source()
            .parsed
            .files
            .selected_files())
    );
}

fn measure_cold_dependency_open(root: &std::path::Path) -> project_build::PlannedProduct {
    use package_manager::project::{ProjectInput, open_products};
    let entry = root.join("build.omg");
    let profile = TargetProfile::WindowsX64;
    let started = std::time::Instant::now();
    let products = open_products(
        ProjectInput::File(&entry),
        &[profile],
        true,
        true,
        &root.join("out"),
        Default::default(),
    )
    .unwrap();
    let elapsed = started.elapsed();
    let product = std::hint::black_box(products.select(profile).unwrap());
    let inputs = product.package_inputs().unwrap();
    assert!(product.evaluated().configuration.product_selection_requests.iter().all(|event| {
        event.request.operation != source_declarations::declaration_selection::BuildOperation::BoundaryAcceptance
    }));
    let mut children = Vec::new();
    for handoff in inputs.dependency_build_handoffs() {
        children.push(inputs.package_name(handoff.package()).unwrap());
        assert_eq!(handoff.target(), profile);
        assert!(handoff.sources().is_empty());
        assert!(handoff.provider_selections().is_empty());
        assert!(handoff.enabled_unsafe_atoms().is_empty());
    }
    children.sort_unstable();
    let mut expected = (0..100)
        .map(|index| format!("child_{index}"))
        .collect::<Vec<_>>();
    expected.sort_unstable();
    assert_eq!(children, expected);
    let opened = product
        .handoff_timings()
        .phases()
        .iter()
        .find(|phase| {
            phase
                .phase
                .starts_with("dependency handoff / open Product:")
        })
        .unwrap();
    assert_eq!(opened.measurements, 100);
    let phases = product.dependency_timings().phases();
    let checked = phases
        .iter()
        .find(|phase| phase.output_kind == Some("checked_instructions"))
        .unwrap();
    assert_eq!(checked.measurements, 100);
    assert!(checked.output_units.unwrap() >= 100);
    eprintln!("Open {elapsed:?}");
    for phase in products
        .open_timings()
        .phases()
        .iter()
        .chain(product.dependency_timings().phases())
        .chain(product.handoff_timings().phases())
    {
        eprintln!("{phase:?}");
    }
    // A fallback to full resolution for every child used to pass all
    // output checks while visiting over 1.6 million nodes. Leave room for
    // the installed declarations to grow beyond the current 17k nodes.
    let resolution = phases
        .iter()
        .find(|phase| phase.input_kind == Some("syntax_nodes"))
        .unwrap();
    assert!(resolution.input_units.unwrap() < 100_000, "{resolution:?}");
    products.into_single().unwrap().0
}

#[test]
fn original_build_bindings_retain_their_real_toolchain_requirement_calls() {
    use package_compilation::source_assembly::{
        CapturedBuildEntry, ImmutableSourceParseCheckpoint,
    };
    use source_admission::SourceOrigin;
    use source_compiler::CompileTimings;
    use std::sync::Arc;

    configure_library();
    // Read the existing program and the production Build prelude through
    // the normal source owner. Preparing their calls supplies no receiver,
    // provider, invocation verdict or host activation ticket.
    let root = fixture_repository::root()
        .join("tests/fixtures/generics/run/implementation_parameter_contract/build.omg");
    let mut catalogue = source_compiler::CompilationSources::default();
    let mut timings = CompileTimings::default();
    let checkpoint = ImmutableSourceParseCheckpoint::prepare(
        CapturedBuildEntry::Initial(&root),
        None,
        None,
        &mut timings,
        &mut catalogue,
    )
    .expect("the original program's source capture");
    let (_, assembled) = checkpoint
        .assemble(None, &Default::default(), &mut timings, &mut catalogue)
        .expect("the ordinary Build source and real toolchain prelude");
    let sources = Arc::clone(&assembled.parsed.files);
    assert!(
        sources
            .files()
            .any(|file| file.origin == SourceOrigin::Toolchain
                && source_admission::source_identity::is_build_prelude_path(&file.path))
    );
    let judgment = assembled
        .build_stage_source()
        .unwrap()
        .prepare_side_table(&Default::default(), &mut timings)
        .and_then(|interval| {
            interval.judge_and_publish(
                source_compiler::BuildEntry::Selected,
                terminal_codec::TerminalPublication::Invocation,
                &mut timings,
            )
        })
        .expect("the installed Build calls must resolve, check and publish");
    let produced = &judgment.invocation.produced;
    let module = produced.view().module();
    let mut occurrences = Vec::new();
    for call in produced
        .build_bindings()
        .calls_for(produced.view())
        .unwrap()
        .iter()
    {
        let source_compiler::representations::declaration_selection::BuildSelectionRequest::Entry(
            binding,
        ) = &call.request
        else {
            continue;
        };
        let requirement = module.boundary_machine(call.site.boundary).unwrap();
        let expected = match call.action {
            source_compiler::publication::TerminalBuildBindingOperation::Prepare => {
                "BuildBindingOperations::prepare"
            }
            source_compiler::publication::TerminalBuildBindingOperation::Bind => {
                "BuildBindingOperations::bind"
            }
            source_compiler::publication::TerminalBuildBindingOperation::AwaitProvider
            | source_compiler::publication::TerminalBuildBindingOperation::DescribeService
            | source_compiler::publication::TerminalBuildBindingOperation::EnableUnsafe
            | source_compiler::publication::TerminalBuildBindingOperation::PrepareTests
            | source_compiler::publication::TerminalBuildBindingOperation::BindNative
            | source_compiler::publication::TerminalBuildBindingOperation::ExportNative
            | source_compiler::publication::TerminalBuildBindingOperation::Select
            | source_compiler::publication::TerminalBuildBindingOperation::SelectProvider
            | source_compiler::publication::TerminalBuildBindingOperation::SelectProviderOption
            | source_compiler::publication::TerminalBuildBindingOperation::RegisterTestGroup
            | source_compiler::publication::TerminalBuildBindingOperation::Exclude => {
                panic!("entry request published on a foreign Build operation")
            }
        };
        assert_eq!(module.identities.text(requirement.identity), Some(expected));
        let authored = sources
            .file_at(binding.source_span)
            .expect("the Build request retains its authored source");
        assert!(
            authored.path.ends_with(
                "tests/fixtures/generics/run/implementation_parameter_contract/build.omg"
            )
        );
        occurrences.push(binding.source_span);
    }
    occurrences.sort_by_key(|span| (span.source_id.0, span.span.start, span.span.end));
    occurrences.dedup();
    assert_eq!(
        occurrences.len(),
        5,
        "all five original target bindings survive"
    );
}

#[test]
fn an_unbound_conditional_import_refuses_before_the_build_can_write() {
    configure_library();
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-conditional-import",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let entry = root.join("build.omg");
    std::fs::write(root.join("main.omg"), "machine main() {}").unwrap();
    let build = r#"use main.omg as app;
use {scores}/value.omg as scores;
use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine build(builder: @mutable BuildPlan) suspends? blocks? {
    builder.product = BuildProduct::Application { name: "fixed_wait" };
    _ = blocks? |fs|::write_all("ran.txt", "ran");
    builder.tests.disabled = false;
    transition builder.tests.disabled {
        true -> suspends? later(builder),
        _ -> done(builder)
    }
    machine later(builder: @mutable BuildPlan) suspends? {
        let request: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "lib" }));
        suspends? Build::prepare_dependency(builder, request);
        let value: i32 = |scores|::value();
    }
    machine done(builder: @mutable BuildPlan) {
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }
}
"#;
    std::fs::write(&entry, build).unwrap();
    let profile = TargetProfile::host_if_supported().unwrap();
    let project = begin_local_project_preparation(&entry, &[profile], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let rows = prepare(
        PlanningRequest {
            root: &acquired.entry_path(),
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: BuildExecutionInputs::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .err()
    .expect("a Build with an unbound import must not reach interpretation")
    .into_diagnostics();
    assert!(
        rows.iter().any(|row| {
            row.message
                .contains("Build import `{scores}/value.omg as scores` has no supplied source")
                && row
                    .source_span
                    .is_some_and(|span| Some(span.span.start) == build.find("{scores}"))
        }),
        "{rows:?}"
    );
}

#[test]
fn an_artifact_only_build_requests_its_scoped_filesystem_once() {
    use package_compilation::build_execution::{RestrictedBuildOperation, RestrictedBuildRequest};
    use project_build::build_execution::RestrictedBuildGrants;
    use std::sync::{Arc, Mutex};

    struct Consent(Arc<Mutex<Vec<RestrictedBuildRequest>>>);
    impl RestrictedBuildGrants for Consent {
        fn admits(
            &mut self,
            _: &package_compilation::build_execution::RestrictedBuildSite,
            request: &RestrictedBuildRequest,
        ) -> Result<bool, Vec<diagnostics::Diagnostic>> {
            self.0.lock().unwrap().push(request.clone());
            Ok(true)
        }
    }

    configure_library();
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-artifact-consent",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let entry = root.join("build.omg");
    std::fs::write(root.join("main.omg"), "machine main() {}\n").unwrap();
    std::fs::write(
        &entry,
        r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "artifacts" };
        Build::artifact_only(builder);
        _ = Build::source_path(builder, "main.omg");
    }"#,
    )
    .unwrap();
    let profile = TargetProfile::host_if_supported().unwrap();
    let project = begin_local_project_preparation(&entry, &[profile], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let entry = acquired.entry_path();
    let staging = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-reviewed-staging",
        false,
    )
    .unwrap();
    let sponsor =
        build_consent::filesystem_authority::FilesystemSponsor::new(staging.path()).unwrap();
    let requests = Arc::new(Mutex::new(Vec::new()));
    let _prepared = prepare(
        PlanningRequest {
            root: &entry,
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: BuildExecutionInputs {
                profile: Some(profile),
                directory: Some(staging.path().join("output").into_boxed_path()),
                filesystem_sponsor: Some(sponsor),
                restricted_grants: Some(Box::new(Consent(Arc::clone(&requests)))),
                ..Default::default()
            },
            artifact_only: true,
        },
        Default::default(),
        Default::default(),
    )
    .unwrap();
    let requests = requests.lock().unwrap();
    let [request] = requests.as_slice() else {
        panic!("one activation asked for different filesystem consent: {requests:?}");
    };
    assert_eq!(
        request.operation(),
        &RestrictedBuildOperation::ScopedFilesystemExecution
    );
    assert!(request.bounds().artifact_only());
}

#[test]
fn the_invoker_supplies_a_library_before_the_build_runs() {
    use package_compilation::build_declarations::{
        BuildDependencySource, DependencyPurpose, ProjectName,
    };
    use package_manager::project::{BuildLibraryRequest, ProjectInput, open_products};

    configure_library();
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "supplied-build-library",
        false,
    )
    .unwrap();
    let root = temp.path().join("app");
    let helper = root.join("implementation");
    std::fs::create_dir(&root).unwrap();
    std::fs::create_dir(&helper).unwrap();
    std::fs::write(
        helper.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "library" }; }"#,
    )
    .unwrap();
    std::fs::write(
        helper.join("helper.omg"),
        "public machine visible() -> bool8 { true }\nmachine secret() -> bool8 { true }\n",
    )
    .unwrap();
    std::fs::write(root.join("main.omg"), "machine main() {}\n").unwrap();
    let entry = root.join("build.omg");
    let source = r#"use {authored}/helper.omg as kit;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    let valid: bool8 = |kit|::visible();
    transition valid { true -> named(builder), false -> wrong(builder), }
    machine named(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "consumer" };
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }
    machine wrong(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "wrong" }; }
}
"#;
    std::fs::write(&entry, source).unwrap();
    let libraries = [BuildLibraryRequest {
        max_reach: Default::default(),
        alias: ProjectName::parse("authored").unwrap(),
        source: BuildDependencySource::Path("implementation".into()),
    }];
    let compile = || {
        open_products(
            ProjectInput::WithBuildLibraries {
                file: &entry,
                libraries: &libraries,
            },
            &[TargetProfile::LinuxX64],
            true,
            false,
            &temp.path().join("out"),
            Default::default(),
        )
    };
    let products = compile().unwrap();
    let product = products.select(TargetProfile::LinuxX64).unwrap();
    let inputs = product.package_inputs().unwrap();
    assert_eq!(inputs.package_name(inputs.root()), Some("consumer"));
    let helper = inputs
        .dependency_target_for_purpose(inputs.root(), DependencyPurpose::Build, "authored")
        .unwrap();
    assert_eq!(inputs.package_name(helper), Some("library"));
    assert_eq!(
        inputs.dependency_target_for_purpose(inputs.root(), DependencyPurpose::Product, "authored"),
        None
    );
    assert_eq!(
        inputs
            .dependency_build_handoffs()
            .filter(|handoff| handoff.package() == helper
                && handoff.purpose() == DependencyPurpose::Build)
            .count(),
        1
    );
    std::fs::write(&entry, source.replace("::visible()", "::secret()")).unwrap();
    // Diagnostics name the captured file by its canonical path.
    let canonical_entry = entry.canonicalize().unwrap();
    let diagnostics = compile()
        .err()
        .expect("supplying the library does not expose its private machine");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("side-table resolution refused (UndeclaredIdentifier)")
                && diagnostic
                    .resolved_location
                    .as_ref()
                    .is_some_and(|location| {
                        location.path == canonical_entry
                            && location.line == 5
                            && location.column == 24
                    })
        }),
        "{diagnostics:?}"
    );
}

/// A Build cannot call code from a dependency it registers itself. The
/// compiler checks the imports the Build needs before it runs, and preparing
/// the dependency later cannot supply one
/// (wiki/spec/build/scoped_execution.md, "Checked Build stages"). The fixture
/// registers `helper` as `support`, waits for it, then calls its `configure`,
/// so planning refuses that import before any dependency is prepared.
#[test]
fn a_build_cannot_call_a_dependency_it_registers_itself() {
    configure_library();
    let fixture = fixture_repository::root()
        .join("tests/fixtures/build/fail/build_calls_self_registered_dependency");
    let build = std::fs::read_to_string(fixture.join("build.omg")).unwrap();
    let project = begin_local_project_preparation(
        &fixture.join("main.omg"),
        &[TargetProfile::LinuxX64],
        true,
    )
    .unwrap();
    let root = project.acquire_root().unwrap();
    let diagnostics = prepare(
        PlanningRequest {
            root: &root.entry_path(),
            sources: PlanningSources::Captured(root.source_capture()),
            execution: BuildExecutionInputs::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .err()
    .expect("a self-registered dependency's import must refuse before the Build runs")
    .into_diagnostics();
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.message
                == "Build import `{support}/configure/configure.omg as configure` has no supplied source"
                && diagnostic
                    .source_span
                    .is_some_and(|span| Some(span.span.start) == build.find("{support}"))
        }),
        "{diagnostics:?}"
    );
}

#[test]
fn authored_queries_describe_the_deferred_product_before_build_returns() {
    use package_compilation::source_imports::ProductQueryDependency;
    use project_build::PlanningServices;
    use project_build::build_execution::host::bindings::BuildProductQuery;
    use project_build::build_execution::{CompileFailure, TerminalBuildActivation};
    use source_compiler::publication::TerminalBuildQueryOperation;

    #[derive(Default)]
    struct QueryServices(Vec<TerminalBuildQueryOperation>);

    impl PlanningServices for QueryServices {
        fn query_dependencies(
            &mut self,
            _activation: &TerminalBuildActivation,
            query: &BuildProductQuery,
        ) -> Result<Vec<ProductQueryDependency>, CompileFailure> {
            self.0.push(query.operation);
            Ok(Vec::new())
        }
    }

    configure_library();
    let fixture = fixture_repository::root()
        .join("tests/fixtures/build/pass/product_description_paths_exit/main.omg");
    let project =
        begin_local_project_preparation(&fixture, &[TargetProfile::LinuxX64], true).unwrap();
    let root = project.acquire_root().unwrap();
    let stage = prepare(
        PlanningRequest {
            root: &root.entry_path(),
            sources: PlanningSources::Captured(root.source_capture()),
            execution: Default::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .unwrap();
    let mut services = QueryServices::default();
    let returned = interpret(stage, &mut services).unwrap();
    assert!(matches!(
        returned.returned().declaration(),
        Some(BuildDeclaration::Application(_))
    ));
    // The authored Build asks a third, invalid entry query if either path is wrong.
    assert_eq!(
        services.0,
        [
            TerminalBuildQueryOperation::Schema,
            TerminalBuildQueryOperation::Provider
        ]
    );
}

#[test]
fn provider_queries_reject_data_machines_and_the_satisfied_trait_name() {
    configure_library();
    let fixture =
        fixture_repository::root().join("tests/fixtures/build/pass/product_description_paths_exit");
    let build = std::fs::read_to_string(fixture.join("build.omg")).unwrap();
    for name in ["Provider", "Packet", "ordinary", "Reader"] {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "provider-role",
            false,
        )
        .unwrap();
        let root = directory.path();
        std::fs::create_dir(root.join("payload")).unwrap();
        std::fs::copy(fixture.join("main.omg"), root.join("main.omg")).unwrap();
        let payload = std::fs::read_to_string(fixture.join("payload/payload.omg")).unwrap();
        std::fs::write(
            root.join("payload/payload.omg"),
            format!("{payload}\npublic machine ordinary() {{}}\n"),
        )
        .unwrap();
        let path = format!("|payload|::{name}");
        let entry = root.join("build.omg");
        std::fs::write(&entry, build.replace("|payload|::Provider", &path)).unwrap();
        let acquired = begin_local_project_preparation(&entry, &[TargetProfile::LinuxX64], true)
            .unwrap()
            .acquire_root()
            .unwrap();
        let stage = prepare(
            PlanningRequest {
                root: &acquired.entry_path(),
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: Default::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let result = interpret(stage, &mut ProductQueries { root: &acquired });
        if name == "Provider" {
            assert!(result.is_ok(), "the declared provider must be visible");
            continue;
        }
        let Err(failure) = result else {
            panic!("accepted {path} as a provider");
        };
        let messages = diagnostics::join_messages(&failure.into_diagnostics());
        assert!(
            messages.contains(&format!(
                "product provider `{path}` is not a product declaration visible from this build occurrence's package"
            )),
            "{messages}"
        );
    }
}

#[test]
fn sandbox_standard_output_requires_a_bounded_sink_and_preserves_exact_bytes() {
    configure_library();
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "build-standard-output",
        false,
    )
    .unwrap();
    let entry = directory.path().join("build.omg");
    std::fs::write(
        &entry,
        r#"use main.omg as product;
use {omega}/language/core/sandbox/streams.omg as sandbox;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "with_output" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |product|::main);
    |sandbox|::SandboxOutput::write("x");
    let tail: [u8; 1] = [255u8];
    |sandbox|::SandboxOutput::write(@tail[..]);
}"#,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("main.omg"),
        r#"use {omega}/language/core/sandbox/streams.omg as sandbox;
use {omega}/language/core/authority/process_authority.omg as streams;
public machine main() reaches |streams|::StandardOutput {
    |sandbox|::SandboxOutput::write("outside the Build");
}"#,
    )
    .unwrap();
    let project =
        begin_local_project_preparation(&entry, &[TargetProfile::LinuxX64], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    let run = |limit| {
        let prepared = prepare(
            PlanningRequest {
                root: &entry,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs {
                    diagnostic_output_bytes: limit,
                    ..Default::default()
                },
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )?;
        interpret(prepared, &mut ())
    };
    let refused = run(None)
        .err()
        .expect("no sink supplied")
        .into_diagnostics();
    assert!(
        refused
            .iter()
            .any(|diagnostic| diagnostic.message.contains("before entry")
                && diagnostic
                    .message
                    .contains("StandardOutput diagnostic sink")),
        "{refused:?}"
    );
    let refused = run(Some(1))
        .err()
        .expect("second byte exceeds the activation limit")
        .into_diagnostics();
    assert!(
        refused.iter().any(|diagnostic| diagnostic
            .message
            .contains("diagnostic sink byte limit exceeded")),
        "{refused:?}"
    );
    let mut stage = run(Some(2)).unwrap();
    let declaration = acquired.declare_build(stage.returned()).unwrap();
    let subject = declaration.identity();
    let ExecutedSourceResolution::Complete(graph) = declaration.resolve().unwrap() else {
        panic!("stock sandbox operations require no package registration")
    };
    let inputs = graph
        .join_source_result(subject, &mut stage.source_result().unwrap())
        .unwrap();
    let product = stage.open_product(Some(&inputs)).unwrap();
    assert_eq!(
        product
            .evaluated()
            .configuration
            .observation_summary
            .as_ref()
            .unwrap()
            .build_log(),
        b"x\xff"
    );
    let planned = product.product_stage(&[TargetProfile::LinuxX64]).unwrap();
    let program = planned
        .program(TargetProfile::LinuxX64, Vec::new())
        .unwrap();
    let rejected = compiler::compile(
        compiler::CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .err()
    .expect("the Build's stream backing cannot supply its native Product")
    .into_diagnostics();
    assert!(
        rejected
            .iter()
            .any(|diagnostic| diagnostic.message.contains("SandboxOutput")
                && diagnostic.message.contains("provider")),
        "{rejected:?}"
    );
}

#[test]
fn a_product_reads_source_only_from_the_staging_directory_its_invoker_selected() {
    use package_compilation::build_execution::BuildSnapshotRequest;
    use platform_custody::temporary_directory::TemporaryDirectory;

    configure_library();
    let root = TemporaryDirectory::create("generated-from-staging", false).unwrap();
    let profile = TargetProfile::LinuxX64;
    let entry = root.path().join("build.omg");
    std::fs::write(&entry, r#"
        use {omega}/build/filesystem.omg as fs;
        use main.omg as app;
        machine build(plan: @mutable BuildPlan) blocks? {
            _ = blocks? |fs|::write_all("generated.omg", "public machine answer() -> u32 { 17u32 }");
            plan.product = BuildProduct::Application { name: "from_staging" };
            Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
        }
    "#).unwrap();
    std::fs::write(
        root.path().join("main.omg"),
        r#"
        use generated.omg;
        public machine main() crashes? Trap {
            match |generated|::answer() == 17u32 {
                true -> done(),
                false -> wrong()
            };
            machine done() {}
            machine wrong() crashes? Trap { crash Trap; }
        }
    "#,
    )
    .unwrap();
    let project = begin_local_project_preparation(&entry, &[profile], true).unwrap();
    let acquired = project.acquire_root().unwrap();
    for selected in [false, true] {
        let mut snapshot = BuildSnapshotRequest::for_activation(false);
        if selected {
            snapshot = snapshot.with_product_source_directory(Vec::new()).unwrap();
        }
        let prepared = prepare(
            PlanningRequest {
                root: &entry,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs {
                    snapshot: Some(snapshot),
                    ..Default::default()
                },
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let mut stage = interpret(prepared, &mut ()).unwrap();
        let declaration = acquired.declare_build(stage.returned()).unwrap();
        let subject = declaration.identity();
        let ExecutedSourceResolution::Complete(graph) = declaration.resolve().unwrap() else {
            panic!("the application registers no dependencies");
        };
        let inputs = graph
            .join_source_result(subject, &mut stage.source_result().unwrap())
            .unwrap();
        let result = stage.open_product(Some(&inputs));
        if selected {
            let product = result.unwrap();
            let observed = product
                .evaluated()
                .configuration
                .observation_summary
                .as_ref()
                .unwrap();
            let tree = observed
                .product_source_tree()
                .expect("the caller selected private staging");
            assert!(tree.sealed_entry(b"generated.omg").is_some());
            let stage = product.product_stage(&[profile]).unwrap();
            compiler::compile(
                compiler::CompileRequest::Psi(stage.source()),
                Default::default(),
            )
            .unwrap();
        } else {
            let diagnostics = result
                .err()
                .expect("an ordinary scratch file must stay private")
                .into_diagnostics();
            assert!(
                diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.message.contains("generated.omg")),
                "{diagnostics:?}"
            );
        }
    }
}

#[test]
fn shared_library_product_records_typed_foreign_exports_and_rejects_invalid_locators() {
    use semantic_vocabulary::ForeignExportCandidate;

    configure_library();
    let evaluate_single_build = |source: &str| {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "shared-library-build-eval",
            false,
        )
        .unwrap();
        let root = temp.path().join("build.omg");
        std::fs::write(&root, source).unwrap();
        let project = begin_local_project_preparation(&root, &[TargetProfile::WindowsX64], true)
            .map_err(|error| format!("{error:?}"))?;
        let acquired = project
            .acquire_root()
            .map_err(|error| format!("{error:?}"))?;
        let prepared = prepare(
            PlanningRequest {
                root: &acquired.entry_path(),
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .map_err(|error| format!("{error:?}"))?;
        interpret(prepared, &mut ())
            .map_err(|error| format!("{error:?}"))?
            .complete(None)
            .map_err(|error| format!("{error:?}"))
    };

    let build_source = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<Plugin::clap_entry>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: "",
        },
    );
    Build::export_native::<Plugin::get_factory>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByOrdinal {
            ordinal: 7u16,
            export: "GetPluginFactory",
            section: ".text",
        },
    );
    Build::export_native::<Plugin::clap_entry>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {
            symbol: "clap_entry",
            version: "",
            section: ".data.rel.ro",
        },
    );
    Build::export_native::<Plugin::clap_entry>(
        builder,
        macos_arm64,
        |native|::ForeignExport::MachOSymbol {
            symbol: "_clap_entry",
            section: "",
        },
    );
}
"#;
    let evaluated =
        evaluate_single_build(build_source).expect("valid SharedLibrary Build evaluates");
    let Some(BuildDeclaration::SharedLibrary(library)) =
        evaluated.configuration.project_declaration.as_ref()
    else {
        panic!("expected SharedLibrary declaration");
    };
    assert_eq!(library.name.as_str(), "audio_plugin");

    let exports = &evaluated.configuration.native_export_requests;
    assert_eq!(exports.len(), 4);
    assert_eq!(
        exports[0].locator,
        ForeignExportCandidate::PeByName {
            export: b"clap_entry".to_vec(),
            section: Vec::new(),
        }
    );
    assert_eq!(
        exports[1].locator,
        ForeignExportCandidate::PeByOrdinal {
            ordinal: 7,
            export: b"GetPluginFactory".to_vec(),
            section: b".text".to_vec(),
        }
    );
    assert_eq!(
        exports[2].locator,
        ForeignExportCandidate::ElfVersioned {
            symbol: b"clap_entry".to_vec(),
            version: Vec::new(),
            section: b".data.rel.ro".to_vec(),
        }
    );
    assert_eq!(
        exports[3].locator,
        ForeignExportCandidate::MachOSymbol {
            symbol: b"_clap_entry".to_vec(),
            section: Vec::new(),
        }
    );

    // Negative twin 1: empty PeByName export name rejects.
    let bad_empty_name = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<Plugin::clap_entry>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_single_build(bad_empty_name).is_err());

    // Negative twin 2: zero PeByOrdinal ordinal rejects.
    let bad_zero_ordinal = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<Plugin::get_factory>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByOrdinal {
            ordinal: 0u16,
            export: "",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_single_build(bad_zero_ordinal).is_err());

    // Negative twin 3: Build::export_native on a Package product rejects.
    let bad_package_role = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "not_a_dll" };
    Build::export_native::<Plugin::clap_entry>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_single_build(bad_package_role).is_err());

    // Negative twin 4: mismatched target format (PE locator on Linux target) rejects.
    let bad_target_format = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<Plugin::clap_entry>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::PeByName {
            export: "clap_entry",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_single_build(bad_target_format).is_err());

    // Negative twin 5: duplicate export symbol name on the same target rejects.
    let bad_duplicate_symbol = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "audio_plugin" };
    Build::export_native::<Plugin::a>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "dup_sym",
            section: "",
        },
    );
    Build::export_native::<Plugin::b>(
        builder,
        windows_x86_64,
        |native|::ForeignExport::PeByName {
            export: "dup_sym",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_single_build(bad_duplicate_symbol).is_err());
}

#[test]
fn wasm_foreign_locators_validate_and_reject_mismatched_targets() {
    use semantic_vocabulary::{ForeignExportCandidate, ForeignLocatorCandidate};

    configure_library();
    let evaluate_for_target = |target: TargetProfile, source: &str| -> Result<_, String> {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "wasm-locator-build-eval",
            false,
        )
        .unwrap();
        let root = temp.path().join("build.omg");
        std::fs::write(&root, source).unwrap();
        let project = begin_local_project_preparation(&root, &[target], true)
            .map_err(|error| format!("{error:?}"))?;
        let acquired = project
            .acquire_root()
            .map_err(|error| format!("{error:?}"))?;
        let prepared = prepare(
            PlanningRequest {
                root: &acquired.entry_path(),
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .map_err(|error| format!("{error:?}"))?;
        interpret(prepared, &mut ())
            .map_err(|error| format!("{error:?}"))?
            .complete(None)
            .map_err(|error| format!("{error:?}"))
    };

    // Positive: WasmExport and WasmImport succeed on Wasm targets.
    let valid_wasm = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "wasm_plugin" };
    Build::export_native::<Plugin::run>(
        builder,
        wasm32_wasi,
        |native|::ForeignExport::WasmExport { name: "run" },
    );
    Build::bind_native::<Host::log>(
        builder,
        wasm32_wasi_p2,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::WasmImport {
                module: "env",
                name: "log",
            },
        },
    );
}
"#;
    let evaluated = evaluate_for_target(TargetProfile::Wasm32Wasi, valid_wasm)
        .expect("valid WasmExport and WasmImport evaluate on Wasm targets");
    assert_eq!(
        evaluated.configuration.native_export_requests[0].locator,
        ForeignExportCandidate::WasmExport {
            name: b"run".to_vec(),
        }
    );
    assert_eq!(
        evaluated.configuration.native_binding_requests[0].locator,
        NativeBindingLocator::Import(ForeignLocatorCandidate::WasmImport {
            module: b"env".to_vec(),
            name: b"log".to_vec(),
        })
    );

    // Negative twin 1: empty WasmExport name rejects.
    let empty_export = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "wasm_plugin" };
    Build::export_native::<Plugin::run>(
        builder,
        wasm32_wasi,
        |native|::ForeignExport::WasmExport { name: "" },
    );
}
"#;
    assert!(evaluate_for_target(TargetProfile::Wasm32Wasi, empty_export).is_err());

    // Negative twin 2: WasmExport on non-Wasm target rejects.
    let wasm_on_linux = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "wasm_plugin" };
    Build::export_native::<Plugin::run>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::WasmExport { name: "run" },
    );
}
"#;
    assert!(evaluate_for_target(TargetProfile::LinuxX64, wasm_on_linux).is_err());

    // Negative twin 3: ELF locator on Wasm target rejects.
    let elf_on_wasm = r#"
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "wasm_plugin" };
    Build::export_native::<Plugin::run>(
        builder,
        wasm32_wasi,
        |native|::ForeignExport::ElfVersioned {
            symbol: "run",
            version: "",
            section: "",
        },
    );
}
"#;
    assert!(evaluate_for_target(TargetProfile::Wasm32Wasi, elf_on_wasm).is_err());
}

#[test]
fn bound_program_entries_partition_mixed_width_check_targets() {
    configure_library();
    let check_partition = |name: &str,
                           bound_targets: &[(&str, TargetProfile)],
                           expect_shared_psi: bool| {
        let temp =
            platform_custody::temporary_directory::TemporaryDirectory::create(name, false).unwrap();
        let mut binds = String::new();
        let mut profiles = Vec::new();
        for (target_name, profile) in bound_targets {
            binds.push_str(&format!(
                "    Build::bind(build, {target_name}::ProgramEntry, |app|::main);\n"
            ));
            profiles.push(*profile);
        }
        let build_path = temp.path().join("build.omg");
        std::fs::write(
            &build_path,
            format!(
                "use main.omg as app;\n\nmachine build(build: @mutable BuildPlan) {{\n    build.product = BuildProduct::Application {{ name: \"{name}\" }};\n{binds}}}\n"
            ),
        )
        .unwrap();
        std::fs::write(temp.path().join("main.omg"), "machine main() {}\n").unwrap();
        let build_out = temp.path().join(".omega-build");
        let product = package_manager::project::open_product(
            &build_path,
            profiles[0],
            true,
            &build_out,
            None,
        )
        .unwrap();
        let stage = product.product_stage(&profiles).unwrap();
        let mut timings = source_compiler::CompileTimings::default();
        let checked = stage
            .check_targets(&profiles, None, &mut timings)
            .unwrap_or_else(|err| panic!("{name} check_targets failed: {err:?}"));
        assert_eq!(
            checked.published_psi().is_some(),
            expect_shared_psi,
            "{name}"
        );
        for profile in profiles {
            checked
                .for_target(profile)
                .unwrap_or_else(|err| panic!("{name} {profile:?}: {err:?}"));
        }
    };

    // Homogeneous 32-bit targets share a single 32-bit PublishedPsi.
    check_partition(
        "wasm_homogeneous_32",
        &[
            ("wasm32_wasi", TargetProfile::Wasm32Wasi),
            ("wasm32_freestanding", TargetProfile::Wasm32Freestanding),
            ("wasm32_wasi_p2", TargetProfile::Wasm32WasiP2),
        ],
        true,
    );

    // Mixed 32-bit + 64-bit targets partition cleanly by pointer width.
    check_partition(
        "mixed_32_64",
        &[
            ("wasm32_wasi", TargetProfile::Wasm32Wasi),
            ("wasm64_wasi", TargetProfile::Wasm64Wasi),
            ("wasm64_freestanding", TargetProfile::Wasm64Freestanding),
            ("alpha_bootstrap", TargetProfile::AlphaBootstrap),
            ("linux_x86_64", TargetProfile::LinuxX64),
        ],
        false,
    );
}

#[test]
fn cpu_feature_queries_fold_for_each_deployment() {
    configure_library();
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "deployment_queries",
        false,
    )
    .unwrap();
    let build_path = temp.path().join("build.omg");
    std::fs::write(
        &build_path,
        include_str!("fixtures/cpu_features/positive/deployments/build.omg"),
    )
    .unwrap();
    std::fs::write(
        temp.path().join("main.omg"),
        include_str!("fixtures/cpu_features/positive/deployments/main.omg"),
    )
    .unwrap();
    let profiles = [TargetProfile::WindowsX64, TargetProfile::LinuxX64];
    let product = package_manager::project::open_product(
        &build_path,
        TargetProfile::LinuxX64,
        true,
        &temp.path().join(".omega-build"),
        None,
    )
    .unwrap();
    let stage = product.product_stage(&profiles).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    let checked = stage.check_targets(&profiles, None, &mut timings).unwrap();
    assert!(checked.published_psi().is_none());
    let published = stage
        .publish(&mut Vec::new(), &mut Default::default(), &mut timings)
        .unwrap();
    for profile in profiles {
        checked.for_target(profile).unwrap();
        let compiler::Program::SideTableCheckedSource { compiled, .. } =
            published.program(profile, Vec::new()).unwrap()
        else {
            panic!("expected checked source");
        };
        let artifact = &compiled.psi;
        let mut constants = Vec::new();
        let module = artifact.semantic_module();
        for machine in &module.machines {
            let name = machine
                .contract
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.machine.identity()));
            if !name.is_some_and(|name| name.contains("available")) {
                continue;
            }
            for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
                match operation.kind {
                    terminal_psi::OperationKind::CpuSupports { .. } => {
                        panic!("unfolded query for {profile:?}")
                    }
                    terminal_psi::OperationKind::BooleanConstant { value } => constants.push(value),
                    _ => {}
                }
            }
        }
        assert_eq!(constants, [profile == TargetProfile::LinuxX64]);
    }
}

#[test]
fn real_named_build_omg_publishes_via_side_table_checked_source() {
    let target = TargetProfile::host();
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap()
        .to_path_buf();
    let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));
    let path = root.join("samples/spec/language/saturating_integer_arithmetic/build.omg");
    let acquired =
        package_manager::operations::begin_local_project_preparation(&path, &[target], true)
            .unwrap()
            .acquire_root()
            .unwrap();
    let prepared = prepare(
        PlanningRequest {
            root: &path,
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: Default::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .unwrap();
    let mut stage = interpret(prepared, &mut ()).unwrap();
    let declaration = acquired.declare_build(stage.returned()).unwrap();
    let subject = declaration.identity();
    let package_manager::resolution::source::ExecutedSourceResolution::Complete(graph) =
        declaration.resolve().unwrap()
    else {
        panic!("expected single-package sample graph");
    };
    let mut sr = stage.source_result().unwrap();
    let inputs = graph.join_source_result(subject, &mut sr).unwrap();
    let product = stage.open_product(Some(&inputs)).unwrap();
    let pstage = product.product_stage(&[target]).unwrap();
    let mut st_timings = source_compiler::CompileTimings::default();
    let compiled =
        compiler::compile_product_via_side_tables(&pstage.source(), None, &mut st_timings).expect(
            "named build.omg sample should compile via side tables after rejoin_product_occurrence",
        );
    assert!(
        compiled.psi.view().module().entry.is_some(),
        "named build.omg sample should lower its resolved root binding entry machine"
    );
    let module = compiled.psi.view().module();
    let contract = module
        .program_entry_contract(target.target_name())
        .expect("named build.omg side-table Psi should carry TerminalProgramEntryContract");
    let schema = module
        .service_schema(contract.schema_declaration, contract.schema_application)
        .expect("named build.omg side-table Psi should carry matching TerminalServiceSchema");
    assert!(
        schema
            .surface
            .entry_requirement("HostedProgramEntry::enter")
            .is_ok(),
        "emitted entry schema should declare HostedProgramEntry::enter"
    );
    assert!(
        !module.interfaces.calling_policy_requests.is_empty(),
        "named build.omg side-table Psi should carry CallingPolicyRequest"
    );
    let mut check_timings = source_compiler::CompileTimings::default();
    let checked = pstage
        .check_targets(&[target], None, &mut check_timings)
        .expect("named build.omg sample should pass ProductStage::check_targets");
    checked
        .for_target(target)
        .expect("named build.omg target row should pass");
    let mut pub_adv = Vec::new();
    let mut pub_usage = source_compiler::DeclarationUsageAdvisories::default();
    let mut pub_timings = source_compiler::CompileTimings::default();
    let published = pstage
        .publish(&mut pub_adv, &mut pub_usage, &mut pub_timings)
        .expect("named build.omg sample should publish via side tables");
    assert!(
        matches!(
            published.program(target, Vec::new()),
            Ok(compiler::Program::SideTableCheckedSource { .. })
        ),
        "named build.omg sample should publish live Program::SideTableCheckedSource"
    );
}

#[test]
fn cross_target_named_build_omg_publishes_via_side_table_checked_source() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap()
        .to_path_buf();
    let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));
    let path = root.join("samples/spec/language/saturating_integer_arithmetic/build.omg");
    for target in [
        TargetProfile::LinuxX64,
        TargetProfile::LinuxArm64,
        TargetProfile::MacosArm64,
        TargetProfile::MacosX64,
        TargetProfile::WindowsX64,
        TargetProfile::WindowsArm64,
    ] {
        let acquired =
            package_manager::operations::begin_local_project_preparation(&path, &[target], true)
                .unwrap()
                .acquire_root()
                .unwrap();
        let prepared = prepare(
            PlanningRequest {
                root: &path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: Default::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let mut stage = interpret(prepared, &mut ()).unwrap();
        let declaration = acquired.declare_build(stage.returned()).unwrap();
        let subject = declaration.identity();
        let ExecutedSourceResolution::Complete(graph) = declaration.resolve().unwrap() else {
            panic!("expected single-package sample graph for {target:?}");
        };
        let mut sr = stage.source_result().unwrap();
        let inputs = graph.join_source_result(subject, &mut sr).unwrap();
        let product = stage.open_product(Some(&inputs)).unwrap();
        let pstage = product.product_stage(&[target]).unwrap();
        let mut check_timings = source_compiler::CompileTimings::default();
        let checked = pstage
            .check_targets(&[target], None, &mut check_timings)
            .unwrap_or_else(|diags| {
                panic!("target {target:?} should pass ProductStage::check_targets: {diags:?}")
            });
        checked
            .for_target(target)
            .unwrap_or_else(|diags| panic!("target {target:?} row should pass: {diags:?}"));
        let mut pub_adv = Vec::new();
        let mut pub_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut pub_timings = source_compiler::CompileTimings::default();
        let published = pstage
            .publish(&mut pub_adv, &mut pub_usage, &mut pub_timings)
            .unwrap_or_else(|diags| panic!("target {target:?} should publish: {diags:?}"));
        let program = published
            .program(target, Vec::new())
            .unwrap_or_else(|diags| panic!("target {target:?} should build program: {diags:?}"));
        assert!(
            matches!(program, compiler::Program::SideTableCheckedSource { .. }),
            "target {target:?} should publish live Program::SideTableCheckedSource"
        );
        let mut target_timings = source_compiler::CompileTimings::default();
        program
            .check_target(None, &mut target_timings)
            .unwrap_or_else(|diags| {
                panic!("target {target:?} should pass Program::check_target: {diags:?}")
            });
    }
}

#[test]
fn boundary_provider_and_float_comparison_publish_via_side_table_checked_source() {
    let target = TargetProfile::host();
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap()
        .to_path_buf();
    let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));

    for (rel_path, expect_provider_selections) in [
        (
            "samples/spec/language/boundary_zero_origin/local/build.omg",
            true,
        ),
        (
            "samples/spec/language/float_comparison_route/build.omg",
            false,
        ),
    ] {
        let path = root.join(rel_path);
        let acquired =
            package_manager::operations::begin_local_project_preparation(&path, &[target], true)
                .unwrap()
                .acquire_root()
                .unwrap();
        let prepared = prepare(
            PlanningRequest {
                root: &path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: Default::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let mut stage = interpret(prepared, &mut ()).unwrap();
        let declaration = acquired.declare_build(stage.returned()).unwrap();
        let subject = declaration.identity();
        let ExecutedSourceResolution::Complete(graph) = declaration.resolve().unwrap() else {
            panic!("expected single-package sample graph for {rel_path}");
        };
        let mut sr = stage.source_result().unwrap();
        let inputs = graph.join_source_result(subject, &mut sr).unwrap();
        let product = stage.open_product(Some(&inputs)).unwrap();
        let pstage = product.product_stage(&[target]).unwrap();
        let mut pub_adv = Vec::new();
        let mut pub_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut pub_timings = source_compiler::CompileTimings::default();
        let published = pstage
            .publish(&mut pub_adv, &mut pub_usage, &mut pub_timings)
            .unwrap_or_else(|diags| panic!("{rel_path} should publish: {diags:?}"));
        let program = published
            .program(target, Vec::new())
            .unwrap_or_else(|diags| panic!("{rel_path} should build program: {diags:?}"));
        let compiler::Program::SideTableCheckedSource { ref compiled, .. } = program else {
            panic!(
                "{rel_path} must publish live Program::SideTableCheckedSource without legacy fallback"
            );
        };
        let module = compiled.psi.semantic_module();
        if expect_provider_selections {
            assert!(
                !module.interfaces.provider_selections.is_empty(),
                "{rel_path} must publish TerminalProviderSelection rows on side-table path"
            );
            assert!(
                !module.interfaces.provider_candidates.is_empty(),
                "{rel_path} must publish Stage-06-proved ProviderCandidateConformance rows on side-table path"
            );
        }
        let mut target_timings = source_compiler::CompileTimings::default();
        program
            .check_target(None, &mut target_timings)
            .unwrap_or_else(|diags| {
                panic!("{rel_path} should pass Program::check_target on SideTableCheckedSource: {diags:?}")
            });
    }
}

#[test]
#[ignore = "25-sample live Build+Product side-table hit-rate probe"]
fn probe_25_samples_side_table_hit_rate() {
    let target = TargetProfile::host();
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap()
        .to_path_buf();
    let _ = package_compilation::toolchain_library::configure(&root.join("source/library"));

    let mut build_files = Vec::new();
    let lang_root = root.join("samples/spec/language");
    let mut stack = vec![lang_root];
    while let Some(dir) = stack.pop() {
        if let Ok(entries) = std::fs::read_dir(&dir) {
            let mut paths: Vec<std::path::PathBuf> = entries
                .flatten()
                .map(|directory_entry| directory_entry.path())
                .collect();
            paths.sort();
            for path in paths {
                if path.is_dir() {
                    let name = path
                        .file_name()
                        .and_then(|file_name| file_name.to_str())
                        .unwrap_or("");
                    if !name.contains("invalid")
                        && !name.contains("negative")
                        && !name.contains("refusal")
                        && !name.contains("fail")
                    {
                        stack.push(path);
                    }
                } else if path.file_name().and_then(|file_name| file_name.to_str())
                    == Some("build.omg")
                {
                    build_files.push(path);
                }
            }
        }
    }
    build_files.sort();
    let stride = (build_files.len() / 25).max(1);
    let selected: Vec<std::path::PathBuf> =
        build_files.into_iter().step_by(stride).take(25).collect();

    let mut open_ok = 0usize;
    let mut prod_st_hit = 0usize;
    let mut prod_st_fallback = 0usize;
    let mut prod_check_ok = 0usize;
    let mut prod_publish_ok = 0usize;
    let mut prod_program_st = 0usize;
    let mut prod_program_legacy = 0usize;
    let mut prod_reasons: std::collections::BTreeMap<String, usize> = Default::default();

    for path in &selected {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string();
        let acquired = match package_manager::operations::begin_local_project_preparation(
            path,
            &[target],
            true,
        )
        .and_then(|project| project.acquire_root())
        {
            Ok(a) => a,
            Err(err) => {
                eprintln!("[ACQUIRE_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let prepared = match prepare(
            PlanningRequest {
                root: path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: Default::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        ) {
            Ok(opened_project) => opened_project,
            Err(err) => {
                eprintln!("[PREPARE_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let mut stage = match interpret(prepared, &mut ()) {
            Ok(s) => s,
            Err(err) => {
                eprintln!("[INTERPRET_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let declaration = match acquired.declare_build(stage.returned()) {
            Ok(build_declaration) => build_declaration,
            Err(err) => {
                eprintln!("[DECLARE_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let subject = declaration.identity();
        let graph = match declaration.resolve() {
            Ok(package_manager::resolution::source::ExecutedSourceResolution::Complete(g)) => g,
            Ok(_) => {
                eprintln!("[EXTERNAL_DEPS] {rel}");
                continue;
            }
            Err(err) => {
                eprintln!("[RESOLVE_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let mut sr = match stage.source_result() {
            Ok(s) => s,
            Err(err) => {
                eprintln!("[SOURCE_RESULT_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let inputs = match graph.join_source_result(subject, &mut sr) {
            Ok(i) => i,
            Err(err) => {
                eprintln!("[JOIN_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let product = match stage.open_product(Some(&inputs)) {
            Ok(opened_product) => opened_product,
            Err(err) => {
                eprintln!("[OPEN_PRODUCT_ERR] {rel}: {err:?}");
                continue;
            }
        };
        let pstage = match product.product_stage(&[target]) {
            Ok(product_stage) => product_stage,
            Err(err) => {
                eprintln!("[PRODUCT_STAGE_ERR] {rel}: {err:?}");
                continue;
            }
        };
        open_ok += 1;
        let source = pstage.source();
        let mut st_timings = source_compiler::CompileTimings::default();
        match compiler::compile_product_via_side_tables(&source, None, &mut st_timings) {
            Ok(_) => {
                prod_st_hit += 1;
                eprintln!("[PROD_ST_HIT] {rel}");
            }
            Err(diags) => {
                prod_st_fallback += 1;
                let summary = diags
                    .first()
                    .map(|diagnostic| format!("{:?}: {}", diagnostic.stage, diagnostic.message))
                    .unwrap_or_else(|| "empty diagnostics".to_string());
                let key: String = summary.chars().take(120).collect();
                *prod_reasons.entry(key.clone()).or_default() += 1;
                eprintln!("[PROD_ST_FALLBACK] {rel}: {key}");
            }
        }
        let mut check_timings = source_compiler::CompileTimings::default();
        if pstage
            .check_targets(&[target], None, &mut check_timings)
            .is_ok()
        {
            prod_check_ok += 1;
        }
        let mut pub_adv = Vec::new();
        let mut pub_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut pub_timings = source_compiler::CompileTimings::default();
        if let Ok(published) = pstage.publish(&mut pub_adv, &mut pub_usage, &mut pub_timings) {
            prod_publish_ok += 1;
            match published.program(target, Vec::new()) {
                Ok(compiler::Program::SideTableCheckedSource { .. }) => prod_program_st += 1,
                Ok(_) => prod_program_legacy += 1,
                Err(err) => eprintln!("[PROGRAM_ERR] {rel}: {err:?}"),
            }
        }
    }
    eprintln!(
        "=== SUMMARY ({} selected, {} opened) ===\nPROD_ST: hit={} fallback={}\nPROD_E2E: check_ok={} publish_ok={} Program::SideTable={} Program::Legacy={}",
        selected.len(),
        open_ok,
        prod_st_hit,
        prod_st_fallback,
        prod_check_ok,
        prod_publish_ok,
        prod_program_st,
        prod_program_legacy
    );
    for (reason, count) in prod_reasons {
        eprintln!("  PROD_REASON ({count}): {reason}");
    }
}

#[test]
fn build_receiver_facet_calls_apply_optimizations_report_and_log() {
    use package_compilation::optimization_requests::{
        OptimizationReportRequest, OptimizationRollback,
    };

    configure_library();
    let evaluate = |build_body: &str, prefix: &str| {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(prefix, false)
            .unwrap();
        std::fs::write(temp.path().join("main.omg"), "public machine main() {}\n").unwrap();
        let build_path = temp.path().join("build.omg");
        std::fs::write(
            &build_path,
            format!(
                "use main.omg as app;\n\
                 machine build(builder: @mutable BuildPlan) {{\n\
                     builder.product = BuildProduct::Application {{ name: \"receiver_opts\" }};\n\
                     Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
                     {build_body}\n\
                 }}\n"
            ),
        )
        .unwrap();
        let project =
            begin_local_project_preparation(&build_path, &[TargetProfile::LinuxX64], true).unwrap();
        let acquired = project.acquire_root().unwrap();
        let prepared = prepare(
            PlanningRequest {
                root: &build_path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
        .unwrap();
        let mut stage = interpret(prepared, &mut ()).unwrap();
        let declaration = acquired.declare_build(stage.returned()).unwrap();
        let subject = declaration.identity();
        let ExecutedSourceResolution::Complete(graph) = declaration.resolve().unwrap() else {
            panic!("stock build requires no external dependencies");
        };
        let inputs = graph
            .join_source_result(subject, &mut stage.source_result().unwrap())
            .unwrap();
        let product = stage.open_product(Some(&inputs)).unwrap();
        let configuration = &product.evaluated().configuration;
        (
            configuration.settings.optimizations.clone(),
            configuration.optimization_report_request,
            configuration
                .observation_summary
                .as_ref()
                .unwrap()
                .build_log()
                .to_vec(),
        )
    };

    let (receiver_opts, receiver_report, receiver_log) = evaluate(
        "builder.optimizations.disable_all();\n\
         builder.optimizations.enable(Optimization::CopyPropagation);\n\
         builder.optimizations.disable(Optimization::CopyPropagation);\n\
         builder.optimizations.enable(Optimization::ControlFlowCleanup);\n\
         builder.optimizations.enable(Optimization::AutoVectorize);\n\
         builder.optimizations.emit_report();\n\
         builder.log.write_line(\"receiver build log\");",
        "build-receiver-facet-calls",
    );
    let (qualified_opts, qualified_report, qualified_log) = evaluate(
        "|Optimizations|::disable_all(@mutable builder.optimizations);\n\
         |Optimizations|::enable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
         |Optimizations|::disable(@mutable builder.optimizations, Optimization::CopyPropagation);\n\
         |Optimizations|::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);\n\
         |Optimizations|::enable(@mutable builder.optimizations, Optimization::AutoVectorize);\n\
         |Optimizations|::emit_report(@mutable builder.optimizations);\n\
         |BuildLog|::write_line(@mutable builder.log, \"receiver build log\");",
        "build-qualified-facet-calls",
    );

    assert_eq!(receiver_opts, qualified_opts);
    let selected_names: Vec<&str> = receiver_opts
        .as_slice()
        .iter()
        .map(|optimization| optimization.build_case_name())
        .collect();
    assert_eq!(selected_names, vec!["ControlFlowCleanup", "AutoVectorize"]);
    assert_eq!(receiver_report, OptimizationReportRequest::EmitHumanText);
    assert_eq!(receiver_report, qualified_report);
    assert_eq!(receiver_log, b"receiver build log\n");
    assert_eq!(receiver_log, qualified_log);

    let rollback = OptimizationRollback::from_exact_names(["AutoVectorize"]).unwrap();
    let receipt = rollback
        .settle(&receiver_opts)
        .into_receipt()
        .expect("disabling a selected rule must produce a receipt");
    assert_eq!(
        receipt.to_string(),
        "requested=[AutoVectorize]; applied=[AutoVectorize]; effective=[ControlFlowCleanup]"
    );
}

#[test]
fn build_receiver_facet_calls_enforce_mutability_and_argument_types() {
    configure_library();
    let expect_refused = |build_source: &str, prefix: &str, reason: &str| {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(prefix, false)
            .unwrap();
        std::fs::write(temp.path().join("main.omg"), "public machine main() {}\n").unwrap();
        let build_path = temp.path().join("build.omg");
        std::fs::write(&build_path, build_source).unwrap();
        let project =
            begin_local_project_preparation(&build_path, &[TargetProfile::LinuxX64], true).unwrap();
        let acquired = project.acquire_root().unwrap();
        let result = prepare(
            PlanningRequest {
                root: &build_path,
                sources: PlanningSources::Captured(acquired.source_capture()),
                execution: BuildExecutionInputs::default(),
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        );
        assert!(result.is_err(), "{reason}");
    };

    for operation in [
        "enable(Optimization::ControlFlowCleanup)",
        "disable(Optimization::ControlFlowCleanup)",
        "disable_all()",
    ] {
        let source = format!(
            "use main.omg as app;\n\
             machine change_readonly(plan: @BuildPlan) {{\n\
                 plan.optimizations.{operation};\n\
             }}\n\
             machine build(builder: @mutable BuildPlan) {{\n\
                 builder.product = BuildProduct::Application {{ name: \"readonly_opt\" }};\n\
                 Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
                 change_readonly(builder);\n\
             }}\n"
        );
        expect_refused(
            &source,
            "build-receiver-readonly",
            &format!("{operation} must fail when the BuildPlan receiver is shared"),
        );
    }
    expect_refused(
        "use main.omg as app;\n\
         machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"wrong_arg_opt\" };\n\
             Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
             builder.optimizations.enable(42u64);\n\
         }\n",
        "build-receiver-wrong-arg",
        "receiver optimization enable must reject a non-Optimization argument",
    );
    expect_refused(
        "use main.omg as app;\n\
         machine build(builder: @mutable BuildPlan) {\n\
             builder.product = BuildProduct::Application { name: \"wrong_arity_opt\" };\n\
             Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
             builder.optimizations.enable();\n\
         }\n",
        "build-receiver-wrong-arity",
        "receiver optimization enable must reject missing arguments",
    );
}
