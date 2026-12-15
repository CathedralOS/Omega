//! Cross-target provider authority on the public source and saved-Psi paths.
mod checked_entry_outgoing;
mod cohort_identity;
mod conformances;
mod device_network_classification;
mod domains;
mod embedded_entry;
mod file_handle_release_classification;
mod fixed_image;
#[path = "../../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;
mod function_table;
mod linux_arguments;
mod owned_psi;
mod provider_grants;
mod structural_callback;

use compiler::{Artifact, CompileRequest, NativeTarget, Program, TargetProviderInstallation};
use host_provider_inputs::ProviderInstallationInputs;
use package_compilation::{
    BuildExecutionInputs, BuildSourceCaptureObligation, BuildSourceCaptureRequest,
};
use package_manager::{
    operations::begin_local_project_preparation, resolution::source::ExecutedSourceResolution,
};
use project_build::{PlannedProduct, PlanningRequest, PlanningSources};
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use std::path::Path;
use std::sync::{Arc, OnceLock};
use target::TargetProfile;
use terminal_codec::CanonicalTerminalArtifact;

fn open_project(path: &Path, targets: &[TargetProfile]) -> PlannedProduct {
    let (returned, inputs) = run_project_build(path, targets);
    returned.open_product(Some(&inputs)).unwrap()
}

fn run_project_build(
    path: &Path,
    targets: &[TargetProfile],
) -> (
    project_build::ReturnedPlanningStage,
    package_compilation::PackageCompilationInputs,
) {
    run_project_build_with_sources(path, targets, &["main.omg", "build.omg"])
}

/// Run the project's Build, settle it as a dependency and review its policy.
fn reviewed_policy(path: &Path, target: TargetProfile) -> project_build::CheckedPackagePolicy {
    try_reviewed_policy(path, target).unwrap()
}

fn try_reviewed_policy(
    path: &Path,
    target: TargetProfile,
) -> Result<
    project_build::CheckedPackagePolicy,
    project_build::build_evaluation_result::CompileFailure,
> {
    let (returned, inputs) = run_project_build(path, &[target]);
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs).unwrap();
    product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
}

/// A Build's declaration selectors, such as `|reflect|::parameter`, ask the
/// coordinator for the Product dependencies visible to the query and for the
/// root acquired under the executed Build declaration. The CLI coordinator
/// answers with one graph per registered Product dependency; these fixtures
/// register none, so that answer is empty. The planner still refuses the
/// answer if the Build issued a registration it does not cover.
struct ProductQueries<'a> {
    root: &'a package_manager::resolution::source::AcquiredBuildSource,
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

fn run_project_build_with_sources(
    path: &Path,
    targets: &[TargetProfile],
    files: &[&str],
) -> (
    project_build::ReturnedPlanningStage,
    package_compilation::PackageCompilationInputs,
) {
    static LIBRARY: OnceLock<()> = OnceLock::new();
    LIBRARY.get_or_init(|| {
        package_compilation::toolchain_library::configure(
            &fixture_repository::root().join("source/library"),
        )
        .unwrap()
    });
    let project = begin_local_project_preparation(path, targets, true).unwrap();
    let selected = BuildSourceCaptureRequest::new(files.iter().map(|name| {
        (
            name.as_bytes().to_vec(),
            BuildSourceCaptureObligation::Required,
        )
    }))
    .unwrap();
    let acquired = project.acquire_selected_root(&selected).unwrap();
    let prepared = project_build::prepare(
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
    let mut services = ProductQueries { root: &acquired };
    let mut returned = project_build::interpret(prepared, &mut services).unwrap();
    let mut acquisitions = project.source_acquisitions().unwrap();
    let acquired = acquisitions.retain_root(acquired).unwrap();
    let declaration = acquired.declare_build(returned.returned()).unwrap();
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
                            returned.returned().requests(),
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
                        let dep_prepared = project_build::prepare(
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
                        let dep_stage = project_build::interpret(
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
        .join_source_result(subject, &mut returned.source_result().unwrap())
        .unwrap();
    (returned, inputs)
}

#[test]
fn a_mixed_build_keeps_a_firmware_provider_selection_scoped_to_uefi() {
    let temporary =
        platform_custody::temporary_directory::TemporaryDirectory::create("mixed-provider", false)
            .unwrap();
    let root = temporary.path().join("main.omg");
    std::fs::write(
        &root,
        r"use {omega}/language/core/memory/extent.omg;
boundary trait Sensor { machine read() -> u32 reaches none; }
FirmwareSensor satisfies Sensor { machine read() -> u32 { 17u32 } }
boundary trait Counter { machine value() -> u64 reaches none; }
LocalCounter satisfies Counter { machine value() -> u64 { 42u64 } }
boundary trait Clock { machine tick() -> u64 reaches none; }
FixedClock satisfies Clock { machine tick() -> u64 { 0u64 } }
machine hosted() {}
machine firmware(image: |extent|::Extent in Granted, initial_storage: |extent|::Extent in Granted)
    crashes Abort { crash Abort; }",
    )
    .unwrap();
    std::fs::write(
        temporary.path().join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "mixed" };
    Build::select_provider::<|app|::Counter, |app|::LocalCounter>(builder);
    let mode: CompositionMode = fused_mode();
    Build::select_provider::<|app|::Clock, |app|::FixedClock>(builder, mode);
    Build::select_provider::<|app|::Sensor, |app|::FirmwareSensor>(builder, uefi_x86_64);
    Build::select_provider::<|app|::Clock, |app|::FixedClock>(builder, interpreter);
    Build::bind(builder, uefi_x86_64::ProgramEntry, |app|::firmware);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::hosted);
}
machine fused_mode() -> CompositionMode { CompositionMode::Fused }"#,
    )
    .unwrap();
    let targets = [TargetProfile::UefiX64, TargetProfile::LinuxX64];
    let project = open_project(&root, &targets);
    let returned = &project.evaluated().configuration;
    assert_eq!(returned.root_binding_requests.len(), 2);
    use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
    let policies: Vec<_> = returned
        .product_selection_requests
        .iter()
        .map(|selection| (selection.target, selection.composition))
        .collect();
    assert_eq!(
        policies,
        [
            (None, Some(CompositionMode::Fused)),
            (None, Some(CompositionMode::Fused)),
            (
                Some(ProductTarget::UefiX86_64),
                Some(CompositionMode::Fused)
            ),
            (
                Some(ProductTarget::Interpreter),
                Some(CompositionMode::Fused)
            ),
        ]
    );
}

#[test]
fn one_portable_program_carries_the_four_selected_entry_contracts() {
    let targets = [
        TargetProfile::LinuxX64,
        TargetProfile::LinuxArm64,
        TargetProfile::MacosArm64,
        TargetProfile::WindowsX64,
    ];
    let fixture =
        fixture_repository::root().join("tests/fixtures/calls/run/scalar_contract_route_exit");
    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "entry-contract-collision",
        false,
    )
    .unwrap();
    let root = temp.path().canonicalize().unwrap();
    std::fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    // The application owns an unrelated source at the exact relative path of
    // the Linux contract. It remains an ordinary declaration of this package.
    let linux = TargetProfile::LinuxX64
        .program_entry_slot()
        .physical_contract_package
        .unwrap();
    let relative = linux.package_relative_source();
    let other = root.join(relative);
    std::fs::create_dir_all(other.parent().unwrap()).unwrap();
    std::fs::write(&other, "public data UnrelatedEntry {}").unwrap();
    let program = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    std::fs::write(
        root.join("main.omg"),
        format!("use {relative} as application_entry;\n{program}"),
    )
    .unwrap();
    let (returned, inputs) = run_project_build_with_sources(
        &root.join("build.omg"),
        &targets,
        &["main.omg", "build.omg", relative],
    );
    let project = returned.open_product(Some(&inputs)).unwrap();
    assert!(project.source().parsed.files.selected_files().any(|file| {
        file.path == other
            && file.package_identity == Some(inputs.root())
            && file.dependency_scope == source_provenance::DependencyScope::Product
    }));
    let firmware = TargetProfile::UefiX64
        .program_entry_slot()
        .physical_contract_package
        .unwrap();
    assert!(
        project
            .source()
            .parsed
            .files
            .selected_files()
            .all(|file| !file.path.ends_with(firmware.package_relative_source())),
        "this four-target executable did not declare a UEFI entry"
    );
    let stage = project.product_stage(&targets).unwrap();
    let Artifact::Psi(published) =
        compiler::compile(CompileRequest::Psi(stage.source()), Default::default())
            .unwrap()
            .artifact
    else {
        panic!("expected portable program");
    };
    let module = published.semantic_module();
    let evidence = published.published_evidence().unwrap();
    assert_eq!(evidence.module, published.manifest().semantic());
    assert!(!evidence.seals.is_empty());
    let mut expected = std::collections::BTreeSet::new();
    for profile in targets {
        let slot = profile.program_entry_slot();
        let contract = module
            .program_entry_contract(profile.target_name())
            .unwrap();
        assert_eq!(
            contract.physical_source_digest,
            *target::entry_contract::exact_physical_contract_package_source_digest(
                slot.physical_contract_package.unwrap()
            )
            .as_bytes()
        );
        let schema = &module
            .service_schema(contract.schema_declaration, contract.schema_application)
            .unwrap()
            .surface;
        for requirement in [
            slot.semantic_arrival_requirement,
            slot.physical_arrival_requirement.unwrap(),
        ] {
            let (owner, name) = requirement.rsplit_once("::").unwrap();
            let mut matches = schema
                .methods
                .iter()
                .filter(|method| method.requirement_owner == owner && method.name == name);
            let method = matches.next().unwrap();
            assert!(matches.next().is_none(), "ambiguous {requirement}");
            expected.insert(schema.identity_text(method.requirement_identity).to_owned());
        }
    }
    let actual: std::collections::BTreeSet<_> = module
        .interfaces
        .calling_abi_signatures
        .iter()
        .map(|abi| {
            assert!(abi.storage.is_ok(), "{:?}", abi.storage);
            abi.identity(&module.identities)
                .unwrap()
                .requirement_identity
        })
        .collect();
    assert_eq!(expected.len(), 5);
    assert_eq!(
        module.interfaces.calling_abi_signatures.len(),
        expected.len()
    );
    assert_eq!(actual, expected);
    let linear = module
        .types
        .structural_types
        .iter()
        .find(|row| row.owns_linear_claim)
        .unwrap();
    assert_eq!(
        linear.multiplicity,
        terminal_psi::StructuralMultiplicity::Linear
    );
    assert!(!linear.is_copyable() && !linear.no_code_affine_cleanup && !linear.descriptor_cleanup);
}

#[test]
fn private_entry_requires_the_target_of_its_parent() {
    use provider_realization::{CallableExecutionPreparation, ProgramExecutionPreparation, bind};
    let project = platform_custody::temporary_directory::TemporaryDirectory::create(
        "native-entry-target",
        false,
    )
    .unwrap();
    let main = project.path().join("main.omg");
    std::fs::write(&main, "machine main() {}").unwrap();
    std::fs::write(
        project.path().join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Application { name: "entry_target" };
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
        Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    }"#,
    )
    .unwrap();
    let targets = [TargetProfile::LinuxX64, TargetProfile::LinuxArm64];
    let project = open_project(&main, &targets);
    let stage = project.product_stage(&targets).unwrap();
    let [x64, arm64] = targets.map(|target| {
        let Artifact::Runtime(product) = compiler::compile(
            CompileRequest::Runtime {
                program: stage.program(target, vec![]).unwrap(),
                entry_memory: &[],
            },
            Default::default(),
        )
        .unwrap()
        .artifact
        else {
            panic!("expected runtime product")
        };
        product.into_retained_terminal_artifact().unwrap()
    });
    assert_eq!(
        x64.artifact().view().identity(),
        arm64.artifact().view().identity()
    );
    let parent = bind(ProgramExecutionPreparation {
        proposal: x64.native_realization_proposal(),
        authorization: x64.authorization(),
    })
    .unwrap();
    // The same machines can be published with different evidence. Only the original
    // publication is authorized for this proposal and its private entries.
    let module = x64.artifact().semantic_module();
    let debug = x64
        .artifact()
        .debug_bytes()
        .is_none()
        .then(|| terminal_codec::TerminalDebugMap {
            semantic: x64.artifact().view().identity(),
            files: vec![],
            sites: vec![],
        });
    let republished = CanonicalTerminalArtifact::from_parts(
        module.clone(),
        terminal_codec::build_identity_optimization_execution_record(module).unwrap(),
        debug.as_ref(),
    )
    .unwrap();
    let producer = psi_authorization::HostProducerTrust::accept("entry test");
    let republished = psi_authorization::authorize_terminal_artifact(
        std::sync::Arc::new(republished),
        Some(&producer),
    )
    .unwrap();
    assert_eq!(
        republished.artifact().view().identity(),
        x64.artifact().view().identity()
    );
    assert_ne!(republished.identity(), x64.authorization().identity());
    let proposal = x64.native_realization_proposal();
    let providers = proposal.providers();
    let mut entry = proposal.program_entry().unwrap().clone();
    assert_eq!(
        entry
            .bind_physical_adapter(
                republished.artifact(),
                &providers.selection,
                &providers.checked_adapters,
            )
            .unwrap_err(),
        "physical adapter belongs to another canonical artifact",
    );
    let errors = bind(ProgramExecutionPreparation {
        proposal: x64.native_realization_proposal(),
        authorization: &republished.clone().into(),
    })
    .err()
    .expect("the proposal must use its original publication");
    assert_eq!(
        errors[0].message,
        "native proposal belongs to another canonical artifact"
    );
    let errors = bind(CallableExecutionPreparation {
        proposal: x64.native_realization_proposal(),
        execution: &parent,
        artifact: republished.artifact(),
        entry: x64.native_realization_proposal().root_callable(),
    })
    .err()
    .expect("the private entry must use the publication authorized by its parent");
    assert_eq!(
        errors[0].message,
        x64.authorization()
            .require_artifact(republished.artifact())
            .unwrap_err()
            .to_string()
    );
    let errors = bind(CallableExecutionPreparation {
        proposal: arm64.native_realization_proposal(),
        execution: &parent,
        artifact: x64.artifact(),
        entry: x64.native_realization_proposal().root_callable(),
    })
    .err()
    .expect("the x64 parent cannot supply layouts for an Arm64 entry");
    assert_eq!(
        errors[0].message,
        "native execution belongs to another target"
    );
}

#[test]
fn saved_windows_image_requires_the_exact_getpid_binding_and_entry() {
    let profile = TargetProfile::WindowsX64;
    let path = fixture_repository::root()
        .join("tests/fixtures/providers/run/native_boundary_supply/main.omg");
    let product = open_project(&path, &[profile]);
    let stage = product.product_stage(&[profile]).unwrap();
    let Artifact::Native(direct) = compiler::compile(
        CompileRequest::Native {
            program: stage.program(profile, vec![]).unwrap(),
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap()
    .artifact
    else {
        panic!("expected source image")
    };
    let publication =
        source_compiler::compile_for_target(stage.source(), profile.target_name(), None).unwrap();
    let (published, providers, exclusions) = publication.into_parts();
    let reopened = Arc::new(CanonicalTerminalArtifact::from_bytes(&published.to_bytes()).unwrap());
    let trust = HostProducerTrust::accept("source-produced Windows fixture");
    let authorized = authorize_terminal_artifact(Arc::clone(&reopened), Some(&trust)).unwrap();
    let source_compiler::publication::SourceProviderDemand::Target { bindings, .. } =
        providers.receive(&reopened, profile.target_name()).unwrap()
    else {
        panic!("source did not issue a Windows deployment");
    };
    let Program::Source { target, .. } = stage.program(profile, vec![]).unwrap() else {
        panic!("expected source target")
    };
    let install = |bindings| {
        TargetProviderInstallation::new(
            authorized.identity(),
            profile,
            ProviderInstallationInputs {
                bindings,
                package_permissions: target.package_permissions.clone(),
                semantic_bindings: Arc::clone(&target.semantic_bindings),
            },
        )
    };
    let saved = |installation| Program::Psi {
        program: authorized.clone(),
        target: NativeTarget {
            profile,
            installation,
            application: target.settings.application.clone(),
            optimizations: target.settings.optimizations,
            x86_features: target.settings.x86_features,
            x86_scalar_fma_provider: target.settings.x86_scalar_fma_provider,
            requested_boundaries: Vec::new(),
            behavior_exclusions: &exclusions,
        },
    };
    let mut changed = bindings.clone();
    changed[0].as_mut().unwrap().service_declaration[0] ^= 1;
    for (inputs, reason) in [
        (changed, "different service contract"),
        (Vec::new(), "has no provider"),
    ] {
        let refusal = compiler::compile(
            CompileRequest::Native {
                program: saved(install(inputs)),
                entry_memory: &[],
            },
            Default::default(),
        )
        .err()
        .expect("foreign import requires its exact checked declaration")
        .into_diagnostics();
        assert!(
            refusal
                .iter()
                .any(|diagnostic| diagnostic.message.contains(reason)),
            "{refusal:?}"
        );
    }
    let installation = install(bindings);
    let Artifact::Native(received) = compiler::compile(
        CompileRequest::Native {
            program: saved(installation.clone()),
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap()
    .artifact
    else {
        panic!("expected saved native image")
    };
    let image = &received
        .retained_native_artifact()
        .unwrap()
        .image()
        .output()
        .bytes;
    assert!(image.windows(8).any(|bytes| bytes == b"_getpid\0"));
    assert_eq!(
        image,
        &direct
            .retained_native_artifact()
            .unwrap()
            .image()
            .output()
            .bytes
    );
    let Artifact::Runtime(runtime) = compiler::compile(
        CompileRequest::Runtime {
            program: saved(installation),
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap()
    .artifact
    else {
        panic!("expected runtime admission")
    };
    let runtime = runtime.runtime_provisions().unwrap();
    assert_eq!(runtime.identity(), reopened.view().identity());
    assert_eq!(runtime.target_slot().owner, profile);
    assert_eq!(
        runtime.source_signature_identity(),
        received
            .runtime_provisions()
            .unwrap()
            .source_signature_identity()
    );
    let module = reopened.semantic_module();
    let contract = module
        .program_entry_contract(profile.target_name())
        .unwrap();
    let entry = module.machine(contract.entry).unwrap();
    assert_eq!(entry.id, runtime.entry());
    let declared = &entry.declaration.as_ref().unwrap().machine;
    let identity = module.identities.text(declared.identity()).unwrap();
    let root = terminal_psi::PreparedNominalRoot::new(identity, "diagnostic alias", None).unwrap();
    let receipt = terminal_codec::entry_receipt::prepare_program_entry_receipt(
        &root,
        runtime.source_signature_identity(),
        &reopened,
    )
    .unwrap();
    assert_eq!(receipt.terminal_entry(), runtime.entry());
    assert_eq!(receipt.terminal_psi_identity(), runtime.identity());
    let wrong_owner =
        terminal_psi::PreparedNominalRoot::new("other-package::main", "main", None).unwrap();
    assert!(
        terminal_codec::entry_receipt::prepare_program_entry_receipt(
            &wrong_owner,
            runtime.source_signature_identity(),
            &reopened,
        )
        .is_err()
    );
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "windows-getpid",
            false,
        )
        .unwrap();
        let file = directory.path().join("getpid.exe");
        std::fs::write(&file, image).unwrap();
        let status = std::process::Command::new(file)
            .stdin(std::process::Stdio::null())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(0));
    }
}

fn folded_product(path: &Path, profile: TargetProfile) -> product_publication::CompletedProduct {
    let product = open_project(path, &[profile]);
    let stage = product.product_stage(&[profile]).unwrap();
    let source = source_compiler::compile(stage.source(), None).unwrap_or_else(|reasons| {
        panic!(
            "portable publication of {} for {}: {reasons:?}",
            path.display(),
            profile.target_name()
        )
    });
    let original_bytes = source.to_bytes();
    assert!(
        source
            .semantic_module()
            .scalars
            .folded_constants
            .dependencies
            .is_empty()
    );
    let Artifact::Runtime(folded) = compiler::compile(
        CompileRequest::Runtime {
            program: stage.program(profile, vec![]).unwrap(),
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap()
    .artifact
    else {
        panic!("expected folded product")
    };
    let artifact = folded.artifact().unwrap();
    assert_ne!(artifact.view().identity(), source.view().identity());
    let mut without_fold = artifact.semantic_module().clone();
    without_fold.scalars.folded_constants = Default::default();
    assert_eq!(&without_fold, source.semantic_module());
    assert_eq!(artifact.debug_bytes(), source.debug_bytes());
    assert_eq!(source.to_bytes(), original_bytes);
    folded
}

#[test]
fn folded_layout_reopens_only_with_its_selected_target_and_plan_preimages() {
    let sample =
        fixture_repository::root().join("samples/spec/build/target_layout_derived_constant");
    let temporary =
        platform_custody::temporary_directory::TemporaryDirectory::create("provider-fold", false)
            .unwrap();
    let root = temporary.path().join("main.omg");
    let build = temporary.path().join("build.omg");
    std::fs::copy(sample.join("main.omg"), &root).unwrap();
    let original_build = std::fs::read_to_string(sample.join("build.omg")).unwrap();
    std::fs::write(&build, &original_build).unwrap();
    let linux = TargetProfile::LinuxX64;
    let original = folded_product(&root, linux)
        .into_retained_terminal_artifact()
        .unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&original.artifact().to_bytes()).unwrap();
    let view = reopened.view();
    let proposal = original.native_realization_proposal();
    let execution = provider_realization::bind(provider_realization::ProgramExecutionPreparation {
        proposal,
        authorization: original.authorization(),
    })
    .unwrap();
    let root_reach = execution.scope().reach();
    assert!(!root_reach.scalar_application_demand().is_empty());
    // The empty transition arm reads none of the size-dependent constants in main.
    let done = view
        .module()
        .machines
        .iter()
        .find(|machine| {
            root_reach.contains_machine(machine.id)
                && machine.operations().next().is_none()
                && machine.blocks.iter().all(|block| {
                    matches!(
                        block.terminator,
                        terminal_psi::Terminator::ReturnUnit { .. }
                    )
                })
        })
        .expect("the native program reaches its empty done arm");
    let callable = provider_realization::bind(provider_realization::CallableExecutionPreparation {
        proposal,
        execution: &execution,
        artifact: original.artifact(),
        entry: terminal_psi::TargetMachineCallable::Machine(done.id),
    })
    .unwrap();
    let (_, _, _, _, scope, _) = callable.into_parts();
    assert!(std::ptr::eq(scope.reach().layouts(), root_reach.layouts()));
    assert!(scope.reach().scalar_application_demand().is_empty());

    let plans = proposal.providers().selection.plans();
    let preimages = target_provider_admission::matching_folded_constant_dependencies(
        view,
        linux.target_name(),
        plans.iter(),
    )
    .unwrap();
    assert!(!preimages.is_empty());
    let admit = |target, inputs: &[Vec<u8>]| {
        psi_provider_selections::admit_provider_installation(view, &[])
            .unwrap()
            .admit_folded_constant_closure(view, target, inputs)
    };
    admit(linux.target_name(), &preimages).unwrap();
    assert_eq!(
        admit("linux_arm64", &preimages).unwrap_err(),
        "folded constant closure belongs to another target"
    );
    let mut repeated = preimages.clone();
    repeated.push(preimages[0].clone());
    for incomplete in [&[][..], repeated.as_slice()] {
        assert_eq!(
            admit(linux.target_name(), incomplete).unwrap_err(),
            "folded constant selected realization closure is incomplete or repeated"
        );
    }
    let digests: Vec<_> = view
        .module()
        .scalars
        .folded_constants
        .dependencies
        .iter()
        .filter(|dependency| dependency.target == linux.target_name())
        .map(|dependency| dependency.plan.to_vec())
        .collect();
    assert_eq!(
        admit(linux.target_name(), &digests).unwrap_err(),
        "folded constant normalized plan input differs from its retained commitment"
    );

    // Small and Same both return four. Swapping the chosen implementation
    // must be observable even when the resulting language-level value agrees.
    let selection = "Build::select_provider::<|app|::Answer, |app|::Small>(builder, linux_x86_64);";
    assert_eq!(original_build.matches(selection).count(), 1);
    std::fs::write(
        &build,
        original_build.replace(selection, &selection.replace("Small", "Same")),
    )
    .unwrap();
    let other = folded_product(&root, linux)
        .into_retained_terminal_artifact()
        .unwrap();
    let mismatched =
        provider_realization::bind(provider_realization::ProgramExecutionPreparation {
            proposal,
            authorization: other.authorization(),
        })
        .err()
        .expect("the original proposal cannot prepare a different folded program");
    assert_eq!(mismatched.len(), 1);
    assert_eq!(
        mismatched[0].message,
        "native proposal belongs to another canonical artifact"
    );
    let other_plans = other
        .native_realization_proposal()
        .providers()
        .selection
        .plans();
    let reason = target_provider_admission::matching_folded_constant_dependencies(
        view,
        linux.target_name(),
        other_plans.iter(),
    )
    .unwrap_err();
    assert!(
        reason.contains("differs from the selected provider plan"),
        "{reason}"
    );
    let other_inputs = target_provider_admission::matching_folded_constant_dependencies(
        other.artifact().view(),
        linux.target_name(),
        other_plans.iter(),
    )
    .unwrap();
    assert_eq!(
        admit(linux.target_name(), &other_inputs).unwrap_err(),
        "folded constant normalized plan input differs from its retained commitment"
    );

    std::fs::write(&build, &original_build).unwrap();
    let windows = folded_product(&root, TargetProfile::WindowsX64);
    let observation = terminal_runtime::execute(terminal_runtime::TerminalRuntimeRequest {
        entry: None,
        filesystem: Default::default(),
        native_services: Default::default(),
        native_provider: None,
        x86_flags: None,
        cpu_features: None,
        memory_ordering: None,
        provider_proposal: None,
        artifact: windows.artifact().unwrap(),
        target: Some("windows_x86_64"),
        provisions: windows
            .runtime_provisions()
            .map(|runtime| runtime.execution()),
        work_budget: 100_000,
        domain_exit: terminal_runtime::TerminalDomainExitDelegation::IsolatedContainingDomain,
        output_limits: None,
        standard_input: None,
        clock: None,
        program_launch: Default::default(),
        guest_arguments: Vec::new(),
        containment: None,
    })
    .unwrap();
    use terminal_interpreter::{TerminalExecutionResult, TerminalExecutionStatus};
    let success = match &observation.status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => true,
        TerminalExecutionStatus::ExternalCompletion(completion) => completion.return_code == 0,
        _ => false,
    };
    assert!(success, "{:?}", observation.status);
}

#[test]
fn root_and_private_callable_enforce_the_selected_process_exit() {
    use provider_realization::abstract_lowering::{
        NativeCallableLowering, NativeRealizationAdmission, RetainedNativeProviderInputs, lower,
        test_support::{lower_native_execution, prepare_native_providers},
    };
    use provider_realization::{CallableExecutionPreparation, ProgramExecutionPreparation, bind};

    let workspace =
        platform_custody::temporary_directory::TemporaryDirectory::create("exit-scope", false)
            .unwrap();
    let source = workspace.path().join("main.omg");
    std::fs::write(
        workspace.path().join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "exit_scope" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
    )
    .unwrap();
    let profile = TargetProfile::LinuxX64;
    let publish = |literal: &str| {
        std::fs::write(
            &source,
            format!(
                r"use {{omega}}/language/core/types/never.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/process/process_exit_native.omg;
machine exit_helper(code: i32) reaches |process_exit|::ProcessExit {{ |process_exit_native|::ProcessExitPrimitive(code); }}
machine passthrough(value: i32) -> i32 {{ value }}
machine main() reaches |process_exit|::ProcessExit {{ exit_helper(passthrough({literal})); }}"
            ),
        )
        .unwrap();
        let product = open_project(&source, &[profile]);
        let stage = product.product_stage(&[profile]).unwrap();
        let Artifact::Runtime(product) = compiler::compile(
            CompileRequest::Runtime {
                program: stage.program(profile, vec![]).unwrap(),
                entry_memory: &[],
            },
            Default::default(),
        )
        .unwrap()
        .artifact
        else {
            panic!("expected runtime admission")
        };
        product.into_retained_terminal_artifact().unwrap()
    };
    let retained = publish("1i32");
    let artifact = retained.artifact();
    let proposal = retained.native_realization_proposal();
    let execution = bind(ProgramExecutionPreparation {
        proposal,
        authorization: retained.authorization(),
    })
    .unwrap();
    let module = artifact.semantic_module();
    let selected = execution
        .compiler_builtins()
        .iter()
        .find(|row| {
            row.identity()
                == Some(native_intrinsics::CompilerIntrinsicExecutionIdentity::HostedExitProcessI32)
        })
        .expect("the process exit requirement retains its selected builtin");
    let boundary = selected.boundary();
    assert_eq!(selected.artifact(), artifact.view().identity());
    let helper = |name: &str| {
        let machine = module
            .machines
            .iter()
            .find_map(|machine| {
                let identity = machine.declaration.as_ref()?.machine.identity();
                module
                    .identities
                    .text(identity)?
                    .contains(name)
                    .then_some(machine.id)
            })
            .expect(name);
        assert!(execution.scope().reach().contains_machine(machine));
        assert_ne!(execution.scope().reach().entry(), machine);
        terminal_psi::TargetMachineCallable::Machine(machine)
    };
    let exit = helper("exit_helper");
    let passthrough = helper("passthrough");

    let selection = execution.selection();
    assert!(selected.belongs_to(selection));
    let index = selection
        .plans()
        .iter()
        .position(|plan| std::ptr::eq(plan, selected.plan()))
        .expect("the builtin retains the exact selected plan");
    let mut changed = selection.recovery_candidate();
    changed.plans[index].provider_declaration = Some("OtherExitDeclaration".into());
    let changed = changed.validate().unwrap();
    let other = &changed.plans()[index];
    assert_eq!(other.identity_digest(), selected.plan().identity_digest());
    assert_ne!(
        other.provider_declaration,
        selected.plan().provider_declaration
    );
    assert!(!selected.belongs_to(&changed));

    let permissions = provider_admission::terminal_authority_permissions::admit_package_terminal_authority_permissions(
        proposal.package_terminal_authority_permissions().to_vec(),
        proposal.package_terminal_authority_permission_identities().clone(),
        "test package permissions",
    ).unwrap();
    let providers = prepare_native_providers(
        proposal,
        RetainedNativeProviderInputs {
            execution: &execution,
            optimization_selections: proposal.post_terminal_optimizations().selections(),
            accepted_package_permissions: &permissions,
        },
    )
    .unwrap();
    let settlements = providers.program_settlements();
    let policy = provider_admission::current_terminal_authority_policy();
    let base = providers.admission_request(&settlements, &policy, &None, None, &[]);
    let second = publish("2i32");
    let second_proposal = second.native_realization_proposal();
    let second_execution = bind(ProgramExecutionPreparation {
        proposal: second_proposal,
        authorization: second.authorization(),
    })
    .unwrap();
    assert_ne!(selected.artifact(), second.artifact().view().identity());
    assert!(selected.belongs_to(second_execution.selection()));
    assert!(
        second_execution
            .compiler_builtins()
            .iter()
            .any(|row| row.boundary() == boundary && row.requirement() == selected.requirement())
    );
    let second_input =
        lower_native_execution(second_proposal, &second_execution, &[], None).unwrap();
    let errors = lower(NativeRealizationAdmission {
        input: second_input,
        artifact: second.artifact(),
        request: &base,
    })
    .err()
    .expect("the same local process exit boundary cannot be replayed across Psi artifacts");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("different Psi artifact")),
        "{errors:?}"
    );
    let mut other_owner = base;
    other_owner.providers.selected_provider_plans = &changed;
    let root = lower_native_execution(proposal, &execution, &[], None).unwrap();
    let errors = lower(NativeRealizationAdmission {
        input: root,
        artifact,
        request: &other_owner,
    })
    .err()
    .expect("the selected process exit cannot be admitted for another owner");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("different provider selection")),
        "{errors:?}"
    );
    let missing = Some(provider_admission::terminal_authority_permissions::admit_package_terminal_authority_permissions(vec![], Default::default(), "no process-exit permission").unwrap());
    let mut root_context = None;
    for (entry, needs_exit) in [(None, true), (Some(exit), true), (Some(passthrough), false)] {
        for restricted in [false, true] {
            let mut request = base;
            if restricted {
                request.providers.terminal_authority_permission_policy = &missing;
            }
            let coverage;
            let input = if let Some(entry) = entry {
                let callable = bind(CallableExecutionPreparation {
                    proposal,
                    execution: &execution,
                    artifact,
                    entry,
                })
                .unwrap();
                let (input, callable_coverage) = lower(NativeCallableLowering {
                    callable,
                    scalars: None,
                })
                .unwrap();
                coverage = callable_coverage;
                request.entry = entry;
                request.providers.program_provider_context = Some(root_context.as_ref().unwrap());
                request.boundary_application_coverage = Some(&coverage);
                input
            } else {
                lower_native_execution(proposal, &execution, &[], None).unwrap()
            };
            let result = lower(NativeRealizationAdmission {
                input,
                artifact,
                request: &request,
            });
            if needs_exit && restricted {
                let errors = result
                    .err()
                    .expect("a process-exit call needs receiving permission");
                assert!(
                    errors
                        .iter()
                        .any(|error| error.message.contains("permission policy has no exact row")),
                    "{errors:?}"
                );
            } else {
                let admitted = result.unwrap();
                let settled_exit = admitted.providers.settlements.iter().any(|row| {
                    row.boundary == boundary
                        && matches!(
                            row.execution,
                            provider_admission::AdmittedBoundaryExecution::CompilerBuiltin(_)
                        )
                });
                assert_eq!(settled_exit, needs_exit);
                if entry.is_none() {
                    root_context = Some(Arc::clone(admitted.providers.program_provider_context()));
                }
            }
        }
    }
}

#[test]
fn fresh_review_records_the_build_that_declared_the_package() {
    use review_evidence::record::{PackagePolicyCallableRole, PackageReviewNominalOwner};

    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "fresh-build-identity",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Application { name: "review_example" }; Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main); }"#,
    )
    .unwrap();
    std::fs::write(root.join("main.omg"), "machine main() {}").unwrap();

    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&root.join("build.omg"), &[target]);
    let owner = inputs.root();
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs).unwrap();
    let checked = product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
        .unwrap();
    let mut builds = checked
        .policy
        .callables
        .callables()
        .iter()
        .filter(|callable| callable.role == PackagePolicyCallableRole::Build);
    let build = builds
        .next()
        .expect("the executed Build is part of the review");
    assert!(builds.next().is_none());
    assert_eq!(
        build.identity.owner,
        PackageReviewNominalOwner::Package(owner)
    );
    assert_eq!(build.identity.path, "build.omg::build");
}

#[test]
fn public_service_ceilings_are_reviewed_without_an_installed_provider_or_grant() {
    let target = TargetProfile::LinuxX64;
    // Imported names resolve only through their file alias.
    let imported = r"use {omega}/language/core/authority/process_authority.omg as authority;";
    for (name, service, reach, critical) in [
        (
            "StandardInput",
            imported,
            "|authority|::StandardInput",
            true,
        ),
        (
            "StandardOutput",
            imported,
            "|authority|::StandardOutput",
            true,
        ),
        (
            "StandardOutput",
            "public boundary trait StandardOutput {}",
            "StandardOutput",
            false,
        ),
    ] {
        let project = platform_custody::temporary_directory::TemporaryDirectory::create(
            "review-callable-service-ceiling",
            false,
        )
        .unwrap();
        let root = project.path();
        std::fs::write(
            root.join("build.omg"),
            r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "review_ceiling" }; }"#,
        )
        .unwrap();
        std::fs::write(root.join("main.omg"), format!("{service}\npublic machine inspect_value(value: u32) -> u32 reaches {reach} {{ value }}\n")).unwrap();
        let checked = reviewed_policy(&root.join("build.omg"), target);
        let callable = checked
            .policy
            .callables
            .callables
            .iter()
            .find(|row| row.identity.path == "main.omg::inspect_value")
            .unwrap();
        let reach = callable.declared_service_reach.as_deref().unwrap();
        assert_eq!(reach.len(), 1);
        assert_eq!(
            reach[0].path(),
            if critical {
                name
            } else {
                "main.omg::StandardOutput"
            }
        );
        assert_eq!(
            checked.policy.dangerous_capabilities.len(),
            usize::from(critical)
        );
        assert_eq!(checked.policy.slack_uses.len(), usize::from(critical));
        assert!(checked.policy.selected_providers.plans.is_empty());
        assert!(checked.policy.terminal_permissions.services.is_empty());
        assert!(checked.semantic_binding_candidates.is_empty());
    }
}

#[test]
fn review_nominates_the_referenced_host_declaration() {
    use build_providers::acceptance::AcceptedSemanticBindingRole;

    let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-host-by-file",
        false,
    )
    .unwrap();
    let root = temp.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "host_by_file" }; }"#,
    )
    .unwrap();
    std::fs::create_dir(root.join("other")).unwrap();
    std::fs::write(
        root.join("other/host.omg"),
        "public boundary trait TimeHost {}",
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    for (reference, expected_file, nominates_host) in [
        ("TimeHost", "main.omg::TimeHost", true),
        ("|other|::TimeHost", "other/host.omg::TimeHost", false),
    ] {
        std::fs::write(
            root.join("main.omg"),
            format!(
                "use other/host.omg as other; public boundary trait TimeHost {{}} \
                public machine probe() reaches {reference} {{}}"
            ),
        )
        .unwrap();
        let (returned, inputs) = run_project_build_with_sources(
            &root.join("build.omg"),
            &[target],
            &["build.omg", "main.omg", "other/host.omg"],
        );
        let owner = inputs.root();
        let product = returned
            .settle_dependency(inputs.clone())
            .unwrap()
            .open_product(inputs)
            .unwrap();
        let checked = product
            .product_stage(&[target])
            .unwrap()
            .review_policy(target)
            .unwrap();
        let probe = checked
            .policy
            .callables
            .callables()
            .iter()
            .find(|row| row.identity.path == "main.omg::probe")
            .unwrap();
        let [reached] = probe.declared_service_reach.as_deref().unwrap() else {
            panic!("probe names one service")
        };
        assert_eq!(reached.path(), expected_file);
        let candidates = &checked.semantic_binding_candidates;
        if nominates_host {
            let [host] = candidates.as_slice() else {
                panic!("expected one host nomination")
            };
            assert_eq!(
                host.binding().role(),
                AcceptedSemanticBindingRole::TimeHostService
            );
            assert_eq!(host.binding().package(), owner);
            assert_eq!(host.binding().declaration_path(), "TimeHost");
        } else {
            assert!(candidates.is_empty());
        }
    }
}

#[test]
fn reviewing_a_selected_hosted_exit_uses_its_product_declaration() {
    use build_providers::acceptance::AcceptedSemanticBindingRole;
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-hosted-exit-product",
        false,
    )
    .unwrap();
    let root = temporary.path();
    std::fs::write(
        root.join("build.omg"),
        r#"use main.omg as app;
use {omega}/language/core/process/process_exit.omg;
        machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "exit_provider" };
            Build::select_provider::<|process_exit|::ProcessExit, |app|::LeafExit>(builder, linux_x86_64);
        }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg;
        public LeafExit satisfies |process_exit|::ProcessExit {
            machine exit_process(code: i32) -> |never|::Never reaches |process_exit|::ProcessExit {
                |process_exit_native|::ProcessExitPrimitive(code);
            }
        }
        public machine finish(code: i32) -> |never|::Never reaches |process_exit|::ProcessExit {
            |process_exit|::ProcessExit::exit_process(code);
        }"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&root.join("build.omg"), &[target]);
    let product = returned
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let checked = product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
        .unwrap();
    let [exit] = checked.semantic_binding_candidates.as_slice() else {
        panic!("expected the selected process-exit nomination");
    };
    assert_eq!(
        exit.binding().role(),
        AcceptedSemanticBindingRole::ProcessExitExitProcessI32
    );
    assert_eq!(exit.binding().terminal_authority_permissions().len(), 1);
    assert!(checked.policy.terminal_permissions.services.is_empty());
}

#[test]
fn review_records_an_explicit_empty_grant_and_the_unpermitted_sibling() {
    use build_providers::acceptance::{
        AcceptedSemanticBinding, AcceptedSemanticBindingRole, ServiceTerminalAuthorityPermission,
    };
    use build_providers::plans::ServiceSchema;
    use semantic_vocabulary::TerminalAuthorityDisposition;

    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-receiver-policy",
        false,
    )
    .unwrap();
    let root = temporary.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "receiver_review" }; }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public boundary trait TimeHost {
    machine ticks() -> u64 reaches none;
    machine frequency() -> u64 reaches TimeHost;
}
"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&root.join("build.omg"), &[target]);
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs.clone()).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let (declarations, _) = source_compiler::review_package(
        stage.source(),
        target.target_name(),
        &mut Default::default(),
    )
    .unwrap();
    let checked = declarations.accepted().unwrap();
    let source = checked.source();
    let service = source
        .traits()
        .iter()
        .find(|decl| {
            decl.name.as_str() == "TimeHost"
                && source.symbols.symbol_package_identity(decl.symbol) == Some(inputs.root())
        })
        .unwrap();
    let declaration = source.symbols.display_path(service.symbol, "::");
    let schema = ServiceSchema::from_declaration(checked.slot_schema(service.symbol).unwrap());
    let role = AcceptedSemanticBindingRole::TimeHostService;
    let digest = schema.identity_digest();
    let binding =
        AcceptedSemanticBinding::new_service(role, inputs.root(), declaration, digest).unwrap();
    let ticks = schema
        .declaration
        .methods
        .iter()
        .find(|row| row.name == "ticks")
        .unwrap();
    let review = |requirement: &str| {
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let grant = ServiceTerminalAuthorityPermission::new(
            digest,
            identities.intern(requirement),
            TerminalAuthorityDisposition::from_classes([]),
        );
        let accepted = binding
            .clone()
            .with_terminal_authority_permissions(vec![grant], &identities.build())
            .unwrap();
        let bound = inputs
            .clone()
            .with_accepted_semantic_bindings(vec![accepted])
            .unwrap();
        let product = settled.open_product(bound).unwrap();
        product
            .product_stage(&[target])
            .unwrap()
            .review_policy(target)
    };
    let checked = review(schema.identity_text(ticks.requirement_identity)).unwrap();
    let [service] = checked.policy.terminal_permissions.services.as_slice() else {
        panic!("expected one receiver permission service")
    };
    assert_eq!(
        service
            .methods
            .iter()
            .map(|row| row.name.as_str())
            .collect::<Vec<_>>(),
        schema
            .declaration
            .methods
            .iter()
            .map(|method| method.name.as_str())
            .collect::<Vec<_>>()
    );
    assert_eq!(service.methods.len(), 2);
    for method in &service.methods {
        match method.name.as_str() {
            "ticks" => assert!(method.authority.service_reach.is_empty()),
            "frequency" => assert_eq!(
                method.authority.service_reach.as_slice(),
                std::slice::from_ref(&service.service),
            ),
            unexpected => panic!("unexpected permission method {unexpected}"),
        }
    }
    let frequency = &service
        .methods
        .iter()
        .find(|method| method.name == "frequency")
        .unwrap()
        .requirement;
    assert!(
        checked
            .policy
            .callables
            .callables()
            .iter()
            .any(|callable| callable.identity() == frequency)
    );
    assert!(service.service.application.is_none());
    let host = checked
        .policy
        .public_api
        .traits
        .iter()
        .find(|item| item.identity == service.service.declaration)
        .unwrap();
    assert!(
        host.requirements
            .iter()
            .any(|requirement| &requirement.identity == frequency)
    );
    let method = service
        .methods
        .iter()
        .find(|method| method.name == "ticks")
        .unwrap();
    let [grant] = service.permissions.as_slice() else {
        panic!("only the supplied permission belongs to the receiver")
    };
    assert_eq!(grant.requirement, method.requirement);
    assert!(grant.permitted.classes().is_empty());
    assert!(review("unrelated::ticks").is_err());
}

#[test]
fn public_method_contracts_keep_their_declaration_binders() {
    use review_evidence::record::{
        PackagePolicyBaseline, PackagePolicyTypeParameterKind, PackageReviewContractBinaryOperator,
        PackageReviewContractExpression as Expression, PackageReviewContractFact,
        PackageReviewContractKind,
    };
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "public-method-binders",
        false,
    )
    .unwrap();
    let build = directory.path().join("build.omg");
    std::fs::write(
        &build,
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "receiver" }; }"#,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("main.omg"),
        r#"
public boundary trait Receiver {
    machine send<const Count: u64>(text: @[u8; Count]) -> u64
    requires Count > 0 reaches none;
}
public machine deliver<'input>(text: @'input [u8; 22]) -> u64
reaches none invokes Receiver { Receiver::send(text) }

public boundary trait Framed<Frame> {
    machine send<const Count: u64>(text: @[u8; Count]) -> u64
    requires Count > 0 requires text[Count - 1] == 0 reaches none;
}
public data Socket [linear] dropped by close_socket { handle: u64; }
machine close_socket(socket: Socket) { let Socket { handle } = move socket; }
public boundary trait ReferenceOrder {
    machine compare(first: @u64, second: @u64) requires $first < $second reaches none;
}
"#,
    )
    .unwrap();

    let target = TargetProfile::LinuxX64;
    let reviewed = reviewed_policy(&build, target);
    let bytes = reviewed.policy.canonical_bytes().unwrap();
    let policy = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    policy
        .validate_package_membership(|owner| owner == policy.package, Default::default())
        .unwrap();
    assert!(
        policy
            .canonical_text()
            .unwrap()
            .contains("main.omg::close_socket")
    );
    let socket = policy
        .public_data()
        .iter()
        .find(|data| data.identity.path == "main.omg::Socket")
        .unwrap();
    assert_eq!(
        socket.cleanup.as_ref().unwrap().path,
        "main.omg::close_socket"
    );
    let reference_order = policy
        .public_api
        .traits
        .iter()
        .find(|row| row.identity.path == "main.omg::ReferenceOrder")
        .unwrap();
    let [compare] = reference_order.requirements.as_slice() else {
        panic!("expected compare");
    };
    let dereference = |ordinal| Expression::Unary {
        operator: review_evidence::record::PackageReviewContractUnaryOperator::Dereference,
        operand: Box::new(Expression::Parameter(ordinal)),
    };
    let [contract] = compare.contracts.as_slice() else {
        panic!("expected one reference precondition");
    };
    assert_eq!(contract.kind, PackageReviewContractKind::Requires);
    assert_eq!(
        contract.fact,
        PackageReviewContractFact::Expression(Expression::Binary {
            meaning: review_evidence::record::PackageReviewContractOperatorMeaning::Builtin,
            operator: PackageReviewContractBinaryOperator::Less,
            left: Box::new(dereference(0)),
            right: Box::new(dereference(1)),
        })
    );
    for (path, count_binder) in [("main.omg::Receiver", 0), ("main.omg::Framed", 1)] {
        let owner = policy
            .public_api
            .traits
            .iter()
            .find(|row| row.identity.path == path)
            .unwrap();
        let [send] = owner.requirements.as_slice() else {
            panic!("expected one method on {path}")
        };
        let callable = policy
            .callables
            .callables()
            .iter()
            .find(|row| row.identity == send.identity)
            .unwrap();
        let expected_parameters = owner
            .type_parameters
            .iter()
            .chain(&send.type_parameters)
            .cloned()
            .collect::<Vec<_>>();
        assert_eq!(callable.type_parameters, expected_parameters);
        assert_eq!(callable.contracts, send.contracts);
        let [count] = send.type_parameters.as_slice() else {
            panic!("expected the method's Count binder")
        };
        assert!(
            matches!(&count.kind, PackagePolicyTypeParameterKind::Const(carrier) if carrier.canonical().contains("u64"))
        );
        let [text] = send.parameters.as_slice() else {
            panic!("expected the borrowed array")
        };
        assert!(
            text.type_identity
                .canonical()
                .contains(&format!("const-parameter($T{count_binder})")),
            "array extent on {path} uses the wrong binder: {text:?}"
        );
        assert!(
            send.contracts
                .iter()
                .all(|contract| contract.kind == PackageReviewContractKind::Requires)
        );
        assert!(send.contracts.iter().any(|contract| matches!(
            &contract.fact, PackageReviewContractFact::Expression(Expression::Binary {
                operator: PackageReviewContractBinaryOperator::Greater, left, right, ..
            }) if **left == Expression::GenericBinder(count_binder) && **right == Expression::Integer("0".into())
        )));
        if path == "main.omg::Framed" {
            use review_evidence::record::PackageReviewContractOperatorMeaning::Builtin;
            let last_index = Expression::Binary {
                meaning: Builtin,
                operator: PackageReviewContractBinaryOperator::Subtract,
                left: Box::new(Expression::GenericBinder(count_binder)),
                right: Box::new(Expression::Integer("1".into())),
            };
            let final_byte = Expression::Indexed {
                meaning: Builtin,
                collection: Box::new(Expression::Parameter(0)),
                index: Box::new(last_index),
            };
            assert!(send.contracts.iter().any(|contract| matches!(
                &contract.fact, PackageReviewContractFact::Expression(Expression::Binary {
                    meaning: Builtin, operator: PackageReviewContractBinaryOperator::Equal, left, right,
                }) if **left == final_byte && **right == Expression::Integer("0".into())
            )));
        }
    }
}

#[test]
fn package_review_keeps_the_meaning_of_a_public_mathematical_definition() {
    use review_evidence::record::{PackagePolicyBaseline, PackagePolicyRowKind};
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-mathematical-definition",
        false,
    )
    .unwrap();
    let root = temporary.path();
    std::fs::write(root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "public_predicate" }; }"#).unwrap();
    let review = |parameter: &str, limit: u8| {
        std::fs::write(root.join("main.omg"), format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof;\npublic let small({parameter}: u64): |proof|::Strict<0> = embed({parameter}) <= {limit};\npublic let passes(x: u64): |proof|::Strict<0> = small(x);"
        )).unwrap();
        let target = TargetProfile::LinuxX64;
        let (returned, inputs) = run_project_build_with_sources(
            &root.join("build.omg"),
            &[target],
            &["build.omg", "main.omg"],
        );
        let policy = returned
            .settle_dependency(inputs.clone())
            .unwrap()
            .open_product(inputs)
            .unwrap()
            .product_stage(&[target])
            .unwrap()
            .review_policy(target)
            .unwrap()
            .policy;
        let mut older = policy.clone();
        older.schema_version = 78;
        assert!(older.canonical_bytes().is_err());
        assert!(
            older
                .canonical_rows_with_limits(Default::default())
                .is_err()
        );
        let bytes = policy.canonical_bytes().unwrap();
        let decoded = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
        assert_eq!(decoded.canonical_bytes().unwrap(), bytes);
        assert_eq!(
            decoded.public_api.mathematical_definitions,
            policy.public_api.mathematical_definitions
        );
        let [calls_small, definition] = decoded.public_api.mathematical_definitions.as_slice()
        else {
            panic!("expected the public predicate")
        };
        assert_eq!(definition.parameter_types.len(), 1);
        assert!(
            matches!(&calls_small.body, review_evidence::record::PackageReviewContractExpression::Call { target: review_evidence::record::PackageReviewContractCallTarget::Nominal(selected), .. } if *selected == definition.identity)
        );
        let (rows, _) = decoded
            .canonical_rows_with_limits(Default::default())
            .unwrap();
        rows.into_iter()
            .filter(|row| row.kind() == PackagePolicyRowKind::PublicMathematicalDefinition)
            .collect::<Vec<_>>()
    };
    let original = review("value", 100);
    let renamed = review("input", 100);
    let narrower = review("value", 99);
    assert_eq!(original.len(), 2);
    assert_eq!(original, renamed);
    assert_ne!(original, narrower);
}

#[test]
fn review_retains_public_alias_names_with_their_normalized_expansions() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-public-aliases",
        false,
    )
    .unwrap();
    let root = temporary.path();
    std::fs::write(
        root.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "public_aliases" }; }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
use other.omg;
public data KeyHash<K> = machine(key: @K) -> u64;
public data Renamed<T> = machine(key: @T) -> u64;
public data Word = u32;
public data SameWord = Word;
public data WordPair = [Word; 2];
data LocalAlias = i64;
"#,
    )
    .unwrap();
    std::fs::write(root.join("other.omg"), "public data Word = u32;").unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build_with_sources(
        &root.join("build.omg"),
        &[target],
        &["build.omg", "main.omg", "other.omg"],
    );
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs).unwrap();
    let policy = product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
        .unwrap()
        .policy;
    let aliases = policy.public_api.type_aliases.as_slice();
    let [hash, renamed, same, word, pair, sibling] = aliases else {
        panic!("expected all six public aliases")
    };
    assert_eq!(
        (
            &*same.identity.path,
            &*word.identity.path,
            &*pair.identity.path
        ),
        ("main.omg::SameWord", "main.omg::Word", "main.omg::WordPair")
    );
    assert_eq!(sibling.identity.path, "other.omg::Word");
    assert_eq!(sibling.expansion, word.expansion);
    assert_eq!(hash.identity.path, "main.omg::KeyHash");
    assert_eq!(renamed.identity.path, "main.omg::Renamed");
    assert_eq!(hash.type_parameters.len(), 1);
    assert_eq!(hash.expansion, renamed.expansion);
    assert_eq!(same.expansion, word.expansion);
    assert_ne!(pair.expansion, word.expansion);
    assert!(policy.public_data().is_empty());
}

#[test]
fn public_backing_invariant_keeps_mathematical_addition_and_both_fields() {
    use review_evidence::record::{
        PackageReviewContractBinaryOperator::{Add, LessOrEqual},
        PackageReviewContractCallTarget::BuiltinFunction,
        PackageReviewContractExpression as Expression, PackageReviewContractFact,
        PackageReviewContractOperatorMeaning::Builtin,
    };
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-buffer-bounds",
        false,
    )
    .unwrap();
    let build = directory.path().join("build.omg");
    std::fs::write(
        &build,
        r#"machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "buffer" };
    }"#,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("main.omg"),
        r#"
        public data Buffer requires embed(self.used) + embed(self.free) <= 18446744073709551615 {
            used: u64; free: u64;
        }
    "#,
    )
    .unwrap();

    let policy = reviewed_policy(&build, TargetProfile::LinuxX64).policy;
    let [data] = policy.public_api.data.as_slice() else {
        panic!("expected Buffer")
    };
    let [
        PackageReviewContractFact::Expression(Expression::Binary {
            meaning: Builtin,
            operator: LessOrEqual,
            left: sum,
            right: limit,
        }),
    ] = data.invariants.as_slice()
    else {
        panic!("expected the capacity bound")
    };
    assert_eq!(**limit, Expression::Integer(u64::MAX.to_string()));
    let Expression::Binary {
        meaning: Builtin,
        operator: Add,
        left,
        right,
    } = sum.as_ref()
    else {
        panic!("expected a sum of byte counts");
    };
    for (operand, field) in [
        (left, "main.omg::Buffer::used"),
        (right, "main.omg::Buffer::free"),
    ] {
        let Expression::Call {
            receiver: None,
            target: BuiltinFunction(symbols::BuiltinFunction::IntegerEmbed),
            arguments,
            ..
        } = operand.as_ref()
        else {
            panic!("expected embed of {field}")
        };
        assert!(
            matches!(arguments.as_slice(), [Expression::Member {receiver, member, case_variant: None}]
            if **receiver == Expression::DomainSubject && member.path == field)
        );
    }
}

#[test]
fn selected_provider_review_preserves_qualified_scalar_parameters() {
    for provider in ["Marked", "Other"] {
        check_qualified_parameter("i32", "self >= 0", "self <= 0", provider, false);
    }
}

#[test]
fn selected_provider_review_preserves_qualified_structural_parameters() {
    check_qualified_parameter(
        "[u8; 3]",
        "self[0] == 0u8",
        "self[0] != 0u8",
        "Marked",
        true,
    );
}

#[test]
fn selected_provider_review_preserves_borrowed_domains_and_authored_postconditions() {
    use review_evidence::record::{PackageReviewContractFact, PackageReviewContractKind};

    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-borrowed-path",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "reading" };
        Build::select_provider::<|app|::Reading, |app|::Provider>(builder, linux_x86_64);
    }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
use {omega}/language/core/collections/byte_observation.omg as bytes;
public domain [u8]::Path requires |bytes|::no_nul(@self[..]);
public boundary trait Reading {
    machine read(path: @[u8] in Path) -> i32 reaches none;
    machine one(path: @[u8] in Path) -> i32 ensures result == 1i32 reaches none;
}
Provider satisfies Reading {
    machine read(path: @[u8] in Path) -> i32 { 0i32 }
    machine one(path: @[u8] in Path) -> i32 { 1i32 }
}
public machine run<'view>(path: @'view [u8] in Path) -> i32 reaches Reading {
    Reading::read(path)
}
"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&build, &[target]);
    let product = returned
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let review = product
        .product_stage(&[target])
        .unwrap()
        .review_policy(target)
        .unwrap();
    let policy = review.policy;
    policy
        .validate_package_membership(|key| key == policy.package, Default::default())
        .unwrap();
    let [plan] = policy.selected_providers.plans.as_slice() else {
        panic!("expected Reading")
    };
    assert_eq!(plan.methods.len(), 2);
    for method in &plan.methods {
        let declaration = policy
            .public_api
            .traits
            .iter()
            .flat_map(|row| &row.requirements)
            .find(|row| row.identity == method.requirement)
            .unwrap();
        let callable = policy
            .callables
            .callables
            .iter()
            .find(|row| row.identity == method.requirement)
            .unwrap();
        assert_eq!(declaration.contracts, callable.contracts);
        assert_eq!(method.signature.parameters, declaration.parameters);
        assert_eq!(declaration.parameter_qualification_preconditions.len(), 1);
        assert!(declaration.returned_borrow_origins.is_empty());
        let mut clauses = declaration.contracts.iter();
        let entry = clauses
            .find(|clause| clause.kind == PackageReviewContractKind::Requires)
            .unwrap();
        let [path_domain] = policy.public_api.domains.as_slice() else {
            panic!("expected the Path declaration");
        };
        assert!(
            matches!(&entry.fact, PackageReviewContractFact::Membership { domain, .. }
            if domain == &path_domain.identity)
        );
        let authored = method.name == "one";
        assert_eq!(declaration.contracts.len(), 1 + usize::from(authored));
        if authored {
            assert!(
                declaration
                    .contracts
                    .iter()
                    .any(|clause| clause.kind == PackageReviewContractKind::Ensures
                        && matches!(clause.fact, PackageReviewContractFact::Expression(_)))
            );
        }
    }
}

fn check_qualified_parameter(
    carrier: &str,
    predicate: &str,
    other: &str,
    provider_domain: &str,
    structural: bool,
) {
    use project_build::build_evaluation_result::CompileFailure;
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-qualified-provider",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let build = root.join("build.omg");
    std::fs::write(
        &build,
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
            builder.product = BuildProduct::Package { name: "reading" };
            Build::select_provider::<|app|::Reading, |app|::Provider>(builder, linux_x86_64);
        }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        format!(
            r#"
public domain {carrier}::Marked requires {predicate};
public domain {carrier}::Other requires {other};
public boundary trait Reading {{
    machine read(plain: i32, value: {carrier} in Marked) -> i32 reaches none;
}}
public machine run(plain: i32, value: {carrier} in Marked) -> i32 reaches Reading {{
    Reading::read(plain, value)
}}
Provider satisfies Reading {{
    machine read(plain: i32, value: {carrier} in {provider_domain}) -> i32 {{ 1i32 }}
}}"#
        ),
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&build, &[target]);
    let product = returned
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let reviewed = stage.review_policy(target);
    if provider_domain == "Other" {
        let Err(
            CompileFailure::Diagnostics(diagnostics)
            | CompileFailure::SourceCompletion { diagnostics, .. },
        ) = reviewed
        else {
            panic!("the provider with a different domain must be refused");
        };
        assert!(
            diagnostics.iter().any(|error| error
                .message
                .contains("member signature differs from its requirement")),
            "{diagnostics:?}"
        );
        return;
    }
    let policy = reviewed.unwrap().policy;
    policy
        .validate_package_membership(|key| key == policy.package, Default::default())
        .unwrap();
    let [plan] = policy.selected_providers.plans.as_slice() else {
        panic!("expected the selected Reading provider");
    };
    let [method] = plan.methods.as_slice() else {
        panic!("expected Reading::read");
    };
    let declaration = policy
        .public_api
        .traits
        .iter()
        .flat_map(|item| &item.requirements)
        .find(|item| item.identity == method.requirement)
        .unwrap();
    assert_eq!(method.signature.parameters, declaration.parameters);
    let [plain, qualified] = method.signature.parameters.as_slice() else {
        panic!("expected two formals");
    };
    assert_ne!(plain.type_identity, qualified.type_identity);
    assert!(qualified.type_identity.canonical.contains("Marked"));
    let [contract] = declaration.contracts.as_slice() else {
        panic!("expected the input membership contract");
    };
    assert_eq!(
        contract.kind,
        review_evidence::record::PackageReviewContractKind::Requires
    );
    let review_evidence::record::PackageReviewContractFact::Membership {
        value: review_evidence::record::PackageReviewContractExpression::Parameter(1),
        domain,
        ..
    } = &contract.fact
    else {
        panic!("expected membership on the second parameter");
    };
    use review_evidence::record::{
        PackageReviewContractBinaryOperator, PackageReviewContractExpression as Expression,
        PackageReviewContractFact, PackageReviewContractOperatorMeaning,
    };
    let marked = policy
        .public_api
        .domains
        .iter()
        .find(|row| &row.identity == domain)
        .unwrap();
    if structural {
        assert_eq!(declaration.structural_parameter_positions.as_slice(), &[1]);
        let [qualification] = declaration.parameter_qualification_preconditions.as_slice() else {
            panic!("expected one structural qualification");
        };
        assert_eq!(qualification.structural_index(), 0);
        assert_eq!(qualification.domain(), domain);

        let [
            PackageReviewContractFact::Expression(Expression::Binary {
                operator: PackageReviewContractBinaryOperator::Equal,
                left,
                ..
            }),
        ] = marked.predicate_facts.as_slice()
        else {
            panic!("expected the Marked domain's equality predicate");
        };
        let Expression::Indexed {
            meaning,
            collection,
            index,
        } = left.as_ref()
        else {
            panic!("expected the domain predicate to retain self[0]");
        };
        assert_eq!(*meaning, PackageReviewContractOperatorMeaning::Builtin);
        assert_eq!(collection.as_ref(), &Expression::DomainSubject);
        assert_eq!(index.as_ref(), &Expression::Integer("0".to_owned()));
    } else {
        assert!(declaration.parameter_qualification_preconditions.is_empty());
        assert!(matches!(
            marked.predicate_facts.as_slice(),
            [PackageReviewContractFact::Expression(Expression::Binary {
                operator: PackageReviewContractBinaryOperator::GreaterOrEqual,
                ..
            })]
        ));
    }
}

#[test]
fn selected_provider_review_preserves_declared_crash_suspend_and_stack_contracts() {
    use review_evidence::record::{
        PackagePolicyCrashGuard, PackagePolicyCrashRoute, PackageReviewCrashCause,
    };
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-scalar-lending",
        false,
    )
    .unwrap();
    let source = fixture_repository::root().join("samples/spec/support/scalar_lending_producer");
    std::fs::copy(source.join("build.omg"), temporary.path().join("build.omg")).unwrap();
    let program = std::fs::read_to_string(source.join("main.omg")).unwrap();
    let observation = "machine seen(value: @Token) reaches none;";
    assert_eq!(program.matches(observation).count(), 1);
    std::fs::write(
        temporary.path().join("main.omg"),
        program.replace(
            observation,
            "machine seen(value: @Token) reaches none stack 128 bytes;",
        ),
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let reviewed = reviewed_policy(&temporary.path().join("build.omg"), target);
    let policy = &reviewed.policy;
    policy
        .validate_package_membership(|key| key == policy.package, Default::default())
        .expect("elided reference regions must belong to the reviewed requirement");
    for (service, causes, suspends) in [
        (
            "main.omg::Lending",
            vec![PackagePolicyCrashRoute {
                cause: PackageReviewCrashCause::Trap,
                alternative_guards: vec![PackagePolicyCrashGuard::Truth],
            }],
            true,
        ),
        ("main.omg::Observation", vec![], false),
    ] {
        let declared = policy
            .public_api
            .traits
            .iter()
            .find(|item| item.identity.path == service)
            .unwrap();
        let [requirement] = declared.requirements.as_slice() else {
            panic!("one requirement in {service}");
        };
        assert_eq!(
            requirement.published_crash.as_deref(),
            Some(causes.as_slice())
        );
        let callable = policy
            .callables
            .callables()
            .iter()
            .find(|item| item.identity() == &requirement.identity)
            .unwrap();
        assert_eq!(callable.checked_crash.published, causes);
        assert_eq!(callable.declared_may_suspend, Some(suspends));
        let selected = policy
            .selected_providers
            .plans
            .iter()
            .find(|plan| plan.schema_declaration == declared.identity)
            .unwrap();
        let [method] = selected.methods.as_slice() else {
            panic!("one selected method in {service}");
        };
        assert_eq!(method.requirement, requirement.identity);
        assert_eq!(method.may_suspend, suspends);
        let bound = if service == "main.omg::Observation" {
            128
        } else {
            0
        };
        assert_eq!(requirement.admitted_same_stack_bytes, bound);
        assert_eq!(method.admitted_same_stack_bytes, bound);
    }
    let mut narrowed = policy.clone();
    let lending = narrowed
        .public_api
        .traits
        .iter_mut()
        .find(|service| service.identity.path == "main.omg::Lending")
        .unwrap();
    lending.requirements[0].lifetime_parameter_count = 0;
    assert_eq!(
        narrowed
            .validate_package_membership(|key| key == policy.package, Default::default())
            .unwrap_err()
            .error(),
        review_evidence::encoding::PackagePolicyMembershipError::MalformedIdentity
    );
}

#[test]
fn a_supplier_exports_one_record_without_selecting_it_for_local_calls() {
    let tmp =
        platform_custody::temporary_directory::TemporaryDirectory::create("supplier-export", false)
            .unwrap();
    let path = tmp.path().join("build.omg");
    std::fs::write(
        &path,
        r#"use main.omg as app;
    machine build(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "numbers" };
        Build::select_provider::<|app|::Reading, |app|::Internal>(builder, linux_x86_64);
        Build::export_provider::<|app|::Reading, |app|::External>(builder);
    }"#,
    )
    .unwrap();
    std::fs::write(
        tmp.path().join("main.omg"),
        r#"
        use {omega}/language/core/memory/layout.omg as layout;
        use {omega}/language/core/types/reflect.omg as reflect;
        public data Ticket { number: u64; }
        public domain Ticket::Issued access |layout|::IssuedBy<|reflect|::callable(issue)>;
        public machine issue(ticket: Ticket) -> Ticket in Issued { ticket as +Issued }
        public boundary trait Reading {
            machine value(spare: Ticket, checked: Ticket) -> u64
            requires checked in Issued reaches none;
        }
        public Internal satisfies Reading {
            machine value(spare: Ticket, checked: Ticket) -> u64 { 11u64 }
        }
        public External satisfies Reading {
            machine value(spare: Ticket, checked: Ticket) -> u64 { checked.number }
        }
    "#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (stage, inputs) = run_project_build(&path, &[target]);
    let product = stage
        .settle_dependency(inputs.clone())
        .unwrap()
        .open_product(inputs)
        .unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let deployed = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let reopened =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&deployed.to_bytes()).unwrap();
    let module = reopened.semantic_module();
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("only the explicitly exported satisfaction belongs to the supplier API");
    };
    let inventory = component_description::inventory::derive_component_inventory(module).unwrap();
    assert_eq!(
        inventory
            .export_contracts
            .iter()
            .filter(|e| e.identity.starts_with("export:provider:"))
            .count(),
        1
    );
    let [member] = export.members.as_slice() else {
        panic!("one exported operation")
    };
    assert!(
        module
            .interfaces
            .provider_candidates
            .iter()
            .any(|candidate| candidate.boundary == member.boundary
                && candidate.candidate == member.machine
                && candidate.provider_identity == export.provider_identity)
    );
    let local = module
        .provider_selection(
            target.target_name(),
            export.schema_declaration,
            export.schema_application,
        )
        .unwrap();
    assert_ne!(local.provider_identity, export.provider_identity);
    let private = module
        .interfaces
        .provider_candidates
        .iter()
        .find(|row| {
            row.provider_identity == local.provider_identity && row.boundary == member.boundary
        })
        .unwrap();
    let schema = module
        .service_schema(export.schema_declaration, export.schema_application)
        .unwrap();
    let [method] = schema.surface.methods.as_slice() else {
        panic!("Reading publishes one method");
    };
    let [premise] = method.domain_memberships.as_slice() else {
        panic!("the saved supplier must publish the issued-ticket premise");
    };
    assert_eq!(
        premise.subject,
        service_surface::ServiceMembershipSubject::Input(1)
    );
    let boundary = module.boundary_machine(member.boundary).unwrap();
    terminal_semantics::validate_boundary_memberships(module, boundary, method).unwrap();
    let mut changed = module.clone();
    let exported_schema = changed
        .interfaces
        .service_schemas
        .iter_mut()
        .find(|row| {
            row.declaration == export.schema_declaration
                && row.application == export.schema_application
        })
        .unwrap();
    let changed_method = &mut std::sync::Arc::make_mut(&mut exported_schema.surface).methods[0];
    changed_method.domain_memberships[0].subject =
        service_surface::ServiceMembershipSubject::Input(0);
    let changed = terminal_codec::ClosedTerminalModule::new(changed).unwrap();
    assert!(matches!(
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(changed.semantic_bytes()),
        Err(terminal_codec::CodecError::MalformedStructuralFoundation(
            "exported method changes its requirement's domain membership"
        ))
    ));
    let mut forged = export.clone();
    forged.members[0].machine = private.candidate;
    assert_eq!(
        forged.check_members(module),
        Err("exported member is not this provider's checked candidate")
    );
    forged.members.clear();
    assert_eq!(
        forged.check_members(module),
        Err("export must provide one checked member per requirement")
    );
}

#[test]
fn review_and_deployment_publish_the_same_entryless_provider() {
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-entryless-provider",
        false,
    )
    .unwrap();
    let root = temporary.path();
    let path = root.join("build.omg");
    std::fs::write(
        &path,
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "numbers" }; }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("main.omg"),
        r#"
public boundary trait Reading {
    machine value(input: u64) -> u64 reaches none;
}
public ConstantReading satisfies Reading {
    machine value(input: u64) -> u64 { input }
}
"#,
    )
    .unwrap();
    let target = TargetProfile::LinuxX64;
    let (returned, inputs) = run_project_build(&path, &[target]);
    let settled = returned.settle_dependency(inputs.clone()).unwrap();
    let product = settled.open_product(inputs).unwrap();
    let stage = product.product_stage(&[target]).unwrap();
    let deployed = source_compiler::compile_for_target(stage.source(), target.target_name(), None)
        .unwrap()
        .into_parts()
        .0;
    let (declarations, reviewed) = source_compiler::review_package(
        stage.source(),
        target.target_name(),
        &mut Default::default(),
    )
    .unwrap();
    assert_eq!(declarations.published_program(), deployed.view().identity());
    let reviewed = reviewed.into_parts().0;
    assert_eq!(reviewed.view().identity(), deployed.view().identity());
    let candidates = &reviewed.semantic_module().interfaces.provider_candidates;
    assert_eq!(candidates.len(), 1);
    assert!(
        reviewed
            .semantic_module()
            .interfaces
            .provider_exports
            .is_empty()
    );
    let inventory =
        component_description::inventory::derive_component_inventory(reviewed.semantic_module())
            .unwrap();
    assert!(
        !inventory
            .export_contracts
            .iter()
            .any(|e| e.identity.starts_with("export:provider:"))
    );
}

/// A selected provider may publish a guarded crash route its requirement
/// publishes. Review keeps the guard over the requirement's formal positions.
/// The refused twin, a provider guard over other formals, is
/// `crash_route_tests` in `package_review/providers.rs`: the checked provider
/// here publishes its requirement's guard even when its own clause is
/// narrower, so this source cannot reach it.
#[test]
fn selected_provider_review_keeps_a_guarded_crash_route_over_formal_positions() {
    use review_evidence::record::{
        PackagePolicyCrashGuard, PackageReviewContractExpression as Expression,
        PackageReviewCrashCause,
    };
    let source =
        fixture_repository::root().join("samples/spec/language/indexed_crash_guard/target_body");
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-guarded-crash",
        false,
    )
    .unwrap();
    for file in ["build.omg", "main.omg"] {
        std::fs::copy(source.join(file), temporary.path().join(file)).unwrap();
    }
    let reviewed = reviewed_policy(&temporary.path().join("build.omg"), TargetProfile::LinuxX64);
    let policy = &reviewed.policy;
    let requirement = policy
        .callables
        .callables()
        .iter()
        .find(|item| item.identity().path == "main.omg::SelectedForward::forward")
        .unwrap();
    let [route] = requirement.checked_crash.published.as_slice() else {
        panic!("one published crash route");
    };
    assert_eq!(route.cause, PackageReviewCrashCause::Trap);
    // `items[index] == 0`, stated over the requirement's formal positions.
    let [PackagePolicyCrashGuard::Expression(Expression::Binary { left, right, .. })] =
        route.alternative_guards.as_slice()
    else {
        panic!("one guarded alternative: {route:?}");
    };
    assert!(matches!(
        left.as_ref(),
        Expression::Indexed { collection, index, .. }
            if matches!(collection.as_ref(), Expression::Parameter(0))
                && matches!(index.as_ref(), Expression::Parameter(1))
    ));
    assert_eq!(right.as_ref(), &Expression::Integer("0".to_owned()));
    let plan = policy
        .selected_providers
        .plans
        .iter()
        .find(|plan| {
            plan.methods
                .iter()
                .any(|method| &method.requirement == requirement.identity())
        })
        .unwrap();
    assert_eq!(plan.methods.len(), 1);
}

// The root program calls `Bytes::last` at `u8` with count 3 and at `u16` with
// count 2. Both checked instances realize one schema method through one
// provider body, so the plan keeps one row and the declared generic signature.
#[test]
fn selected_provider_review_keeps_one_method_for_two_generic_instances() {
    let source =
        fixture_repository::root().join("samples/spec/language/method_array_operand_inference");
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-two-generic-instances",
        false,
    )
    .unwrap();
    for file in ["build.omg", "main.omg"] {
        std::fs::copy(source.join(file), temporary.path().join(file)).unwrap();
    }
    let reviewed = reviewed_policy(&temporary.path().join("build.omg"), TargetProfile::LinuxX64);
    let plan = reviewed
        .policy
        .selected_providers
        .plans
        .iter()
        .find(|plan| plan.provider_type.ends_with("SelectedBytes"))
        .unwrap();
    let [method] = plan.methods.as_slice() else {
        panic!("one reviewed method: {:?}", plan.methods);
    };
    assert_eq!(method.name, "last");
    assert_eq!(plan.rows.len(), 1);
    // Neither instance's element type replaces the declared `T`.
    let [parameter] = method.signature.parameters.as_slice() else {
        panic!("one parameter: {:?}", method.signature.parameters);
    };
    assert!(
        !parameter.type_identity.canonical.contains("atom"),
        "{}",
        parameter.type_identity.canonical
    );
}

// `Provider satisfies Identity<Word>` and the root program calls its generic
// method `paired<Element>` at `Other` and at `Word`. The trait argument `Word`
// is fixed by the provider, so the one reviewed method keeps it; the method's
// own `Element` stays open instead of taking either instance's argument.
#[test]
fn applied_provider_review_keeps_one_method_for_two_generic_instances() {
    let source =
        fixture_repository::root().join("samples/spec/language/applied_requirement_indices");
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-applied-generic-instances",
        false,
    )
    .unwrap();
    for file in ["build.omg", "main.omg"] {
        std::fs::copy(source.join(file), temporary.path().join(file)).unwrap();
    }
    let reviewed = reviewed_policy(&temporary.path().join("build.omg"), TargetProfile::LinuxX64);
    let plan = reviewed
        .policy
        .selected_providers
        .plans
        .iter()
        .find(|plan| plan.provider_type.ends_with("Provider"))
        .unwrap();
    let paired = plan
        .methods
        .iter()
        .find(|method| method.name == "paired")
        .unwrap();
    let [parameter] = paired.signature.parameters.as_slice() else {
        panic!("one parameter: {:?}", paired.signature.parameters);
    };
    let canonical = &parameter.type_identity.canonical;
    assert!(canonical.contains("main.omg::Word"), "{canonical}");
    assert!(!canonical.contains("main.omg::Other"), "{canonical}");
    assert_eq!(
        canonical.matches("main.omg::Word").count(),
        1,
        "{canonical}"
    );
}

/// `Forwarding::forward<Value, Alt>` declares `reaches Identity<Value>` over
/// its own parameter. The selected provider is checked at
/// `forward::<Word, Other>`, which reaches `Identity<Word>`; review compares
/// that instance with the declared row at the instance's arguments.
#[test]
fn generic_provider_method_review_reads_its_reach_at_the_instance_arguments() {
    let source = fixture_repository::root()
        .join("samples/spec/language/applied_requirement_indices/target_body");
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "review-generic-method-reach",
        false,
    )
    .unwrap();
    std::fs::copy(source.join("main.omg"), temporary.path().join("main.omg")).unwrap();
    // Grant only the provider this target selects.
    let build = std::fs::read_to_string(source.join("build.omg"))
        .unwrap()
        .lines()
        .filter(|line| {
            !line.contains("accept_boundary::<|app|::")
                || !line.contains("Forwarding>")
                || line.contains("LinuxX86Forwarding")
        })
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(temporary.path().join("build.omg"), build).unwrap();
    let reviewed = reviewed_policy(&temporary.path().join("build.omg"), TargetProfile::LinuxX64);
    let plan = reviewed
        .policy
        .selected_providers
        .plans
        .iter()
        .find(|plan| plan.provider_type.ends_with("LinuxX86Forwarding"))
        .unwrap();
    let forward = plan
        .methods
        .iter()
        .find(|method| method.name == "forward")
        .unwrap();
    let reach = format!("{:?}", forward.authority.service_reach);
    assert!(reach.contains("main.omg::Word"), "{reach}");
    assert!(!reach.contains("forward::Value"), "{reach}");
}

#[test]
fn selected_applied_provider_review_preserves_provider_static_arguments() {
    use review_evidence::record::PackagePolicyBaseline;

    let source = fixture_repository::root().join("samples/spec/support/reading_provider");
    let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
        "reading-provider",
        false,
    )
    .unwrap();
    std::fs::create_dir_all(temporary.path().join("main")).unwrap();
    for relative_path in ["build.omg", "main.omg", "main/provider.omg"] {
        std::fs::copy(
            source.join(relative_path),
            temporary.path().join(relative_path),
        )
        .unwrap();
    }
    let build = temporary.path().join("build.omg");
    for (target, expected_provider, expected_element) in [
        (
            TargetProfile::WindowsX64,
            "main/provider.omg::FirstReading",
            "u64",
        ),
        (
            TargetProfile::LinuxArm64,
            "main/provider.omg::SecondReading",
            "u32",
        ),
    ] {
        let (returned, inputs) = run_project_build_with_sources(
            &build,
            &[target],
            &["build.omg", "main.omg", "main/provider.omg"],
        );
        let reviewed = returned
            .settle_dependency(inputs.clone())
            .unwrap()
            .open_product(inputs)
            .unwrap()
            .product_stage(&[target])
            .unwrap()
            .review_policy(target)
            .unwrap();
        let policy = &reviewed.policy;
        policy
            .validate_package_membership(|key| key == policy.package, Default::default())
            .expect("applied provider static arguments must belong to the package");
        let bytes = policy.canonical_bytes().unwrap();
        let reopened =
            PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
        assert_eq!(reopened.canonical_bytes().unwrap(), bytes);
        let [plan] = reopened.selected_providers.plans.as_slice() else {
            panic!("expected one selected Reading provider plan for {target:?}");
        };
        assert_eq!(plan.schema_declaration.path, "main/provider.omg::Reading");
        let schema_app = plan
            .schema_application
            .as_ref()
            .expect("Reading<17u64> must retain its applied service identity");
        assert!(
            schema_app.canonical().contains("integer(17)"),
            "{schema_app:?}"
        );
        assert_eq!(
            plan.provider_type_declaration()
                .map(|decl| decl.path.as_str()),
            Some(expected_provider)
        );
        let provider_app = plan
            .provider_application()
            .expect("generic provider must retain its exact static arguments");
        assert!(
            provider_app
                .canonical()
                .contains("main/provider.omg::Holder")
                && provider_app.canonical().contains(expected_element)
                && provider_app.canonical().contains("integer(17)"),
            "provider application lost static arguments: {provider_app:?}"
        );
        assert_eq!(
            plan.rows[0].realization.as_ref().map(|r| r.path.as_str()),
            Some(format!("{expected_provider}::total").as_str())
        );
    }
}

#[test]
fn match_contract_expression_retains_destructuring_and_saved_subject_in_review() {
    use review_evidence::record::{
        PackagePolicyBaseline, PackageReviewContractExpression as Expression,
        PackageReviewContractFact, PackageReviewContractKind, PackageReviewMatchFieldAction,
        PackageReviewMatchPattern,
    };

    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "match-contract-review",
        false,
    )
    .unwrap();
    let build = directory.path().join("build.omg");
    std::fs::write(
        &build,
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "match_contract_review" }; }"#,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("main.omg"),
        r#"
            public data Outcome {
                case Ok(value: u64);
                case Err(code: u64);
            }

            public machine step(input: u64) -> Outcome
            reaches none
            requires input < 100
            ensures (match result {
                Outcome::Ok { value as out } -> embed(out) == embed(input) + 1,
                Outcome::Err { code as _ } -> input == 0,
            })
            { Outcome::Ok { value: input + 1 } }
        "#,
    )
    .unwrap();

    let target = TargetProfile::LinuxX64;
    let reviewed = reviewed_policy(&build, target);
    let bytes = reviewed.policy.canonical_bytes().unwrap();
    let policy = PackagePolicyBaseline::recover_canonical(&bytes, Default::default()).unwrap();
    assert_eq!(policy.canonical_bytes().unwrap(), bytes);
    policy
        .validate_package_membership(|owner| owner == policy.package, Default::default())
        .unwrap();

    let step = policy
        .callables
        .callables
        .iter()
        .find(|row| row.identity.path == "main.omg::step")
        .expect("main.omg::step must be reviewed");
    let ensures = step
        .contracts
        .iter()
        .find(|contract| contract.kind == PackageReviewContractKind::Ensures)
        .expect("main.omg::step must retain its ensures contract");
    let PackageReviewContractFact::Expression(Expression::Match { subjects, arms }) = &ensures.fact
    else {
        panic!("expected retained Match expression, got {:?}", ensures.fact);
    };
    assert_eq!(subjects, &[Expression::Result]);
    assert_eq!(arms.len(), 2);

    let [
        PackageReviewMatchPattern::Destructure {
            head: Some(ok_head),
            fields: ok_fields,
            ..
        },
    ] = arms[0].patterns.as_slice()
    else {
        panic!(
            "expected Outcome::Ok destructure pattern, got {:?}",
            arms[0].patterns
        );
    };
    assert_eq!(ok_head.path, "main.omg::Outcome::Ok");
    assert_eq!(ok_fields.len(), 1);
    assert_eq!(ok_fields[0].field.path, "main.omg::Outcome::Ok::value");
    assert_eq!(ok_fields[0].action, PackageReviewMatchFieldAction::Bind);
    let Expression::Binary { left, .. } = &arms[0].value else {
        panic!(
            "expected binary comparison in Ok arm, got {:?}",
            arms[0].value
        );
    };
    let Expression::Call { arguments, .. } = left.as_ref() else {
        panic!("expected embed(out) call in Ok arm, got {:?}", left);
    };
    let [
        Expression::Member {
            receiver,
            member,
            case_variant,
        },
    ] = arguments.as_slice()
    else {
        panic!(
            "expected member projection on saved subject, got {:?}",
            arguments
        );
    };
    assert_eq!(member.path, "main.omg::Outcome::Ok::value");
    assert_eq!(
        case_variant.as_ref().map(|v| v.path.as_str()),
        Some("main.omg::Outcome::Ok")
    );
    assert_eq!(
        receiver.as_ref(),
        &Expression::SavedSubject {
            depth: 0,
            case_component: false,
            pattern_head: Some(ok_head.clone()),
        }
    );

    let [
        PackageReviewMatchPattern::Destructure {
            head: Some(err_head),
            fields: err_fields,
            ..
        },
    ] = arms[1].patterns.as_slice()
    else {
        panic!(
            "expected Outcome::Err destructure pattern, got {:?}",
            arms[1].patterns
        );
    };
    assert_eq!(err_head.path, "main.omg::Outcome::Err");
    assert_eq!(err_fields.len(), 1);
    assert_eq!(err_fields[0].field.path, "main.omg::Outcome::Err::code");
    assert_eq!(err_fields[0].action, PackageReviewMatchFieldAction::Waive);
}
