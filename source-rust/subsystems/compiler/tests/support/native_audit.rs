//! Project planning and machine lookup shared by compiler integration tests.
use diagnostics::Diagnostic;
use package_compilation::BuildExecutionInputs;
use package_manager::operations::begin_local_project_preparation;
use package_manager::resolution::source::ExecutedSourceResolution;
use project_build::{PlanningRequest, PlanningSources};

use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use target::TargetProfile;

/// Locates the repository root from `CARGO_MANIFEST_DIR` (`source-rust/subsystems/compiler`).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("resolve repository root")
}

/// Checks whether a `TerminalMachine` matches an expected source declaration name
/// (exact, `::suffix`, or `nominal(...,path(...::name))`) using the module's identity table.
pub fn machine_has_name(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    expected_name: &str,
) -> bool {
    let Some(declaration) = machine.declaration.as_ref() else {
        return false;
    };
    let Some(text) = module.identities.text(declaration.machine.identity()) else {
        return false;
    };
    let trimmed = text.trim_end_matches(')');
    let after_path = trimmed.rsplit("path(").next().unwrap_or(trimmed);
    let leaf = after_path.rsplit("::").next().unwrap_or(after_path);
    leaf == expected_name
}

/// Ensures bundled `source/library` is configured once for project builds.
pub fn configure_toolchain_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        package_compilation::toolchain_library::configure(&repo_root().join("source/library"))
            .expect("configure bundled toolchain library");
    });
}

struct ProjectBuildServices<'a> {
    root: &'a package_manager::resolution::source::AcquiredBuildSource,
}

impl project_build::PlanningServices for ProjectBuildServices<'_> {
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
            .map_err(|reason| vec![Diagnostic::error(reason)].into())
    }
}

pub fn plan_project_product(
    build_manifest_path: &Path,
    targets: &[TargetProfile],
) -> project_build::PlannedProduct {
    configure_toolchain_library();
    let project = begin_local_project_preparation(build_manifest_path, targets, true)
        .unwrap_or_else(|error| {
            panic!(
                "begin_local_project_preparation failed for {}: {error:?}",
                build_manifest_path.display()
            )
        });
    let acquired = project.acquire_root().expect("acquire project root");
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
    .expect("prepare project build");
    let mut services = ProjectBuildServices { root: &acquired };
    let mut returned =
        project_build::interpret(prepared, &mut services).expect("interpret project build");

    let mut acquisitions = project
        .source_acquisitions()
        .expect("open source acquisitions");
    let acquired = acquisitions
        .retain_root(acquired)
        .expect("retain project root");
    let declaration = acquired
        .declare_build(returned.returned())
        .expect("declare build");
    let subject = declaration.identity();
    let mut next_step = declaration.resolve().expect("resolve build graph");
    let mut dependency_ordinal = 0usize;
    let resolved_graph = loop {
        match next_step {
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
                        .expect("acquire issued dependency")
                else {
                    panic!("unexpected workspace dependency in test build");
                };
                dependency_ordinal += 1;
                match pending.select(source).expect("select dependency") {
                    package_manager::resolution::source::BuildSourceAcquisition::Reused(
                        _,
                        resolved,
                    ) => {
                        next_step = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Execute(
                        dependency,
                    ) => {
                        let dependency_entry = dependency.entry_path();
                        let dependency_prepared = project_build::prepare(
                            PlanningRequest {
                                root: &dependency_entry,
                                sources: PlanningSources::Captured(dependency.source_capture()),
                                execution: BuildExecutionInputs::default(),
                                artifact_only: false,
                            },
                            Default::default(),
                            Default::default(),
                        )
                        .expect("prepare dependency build");
                        let dependency_stage = project_build::interpret(
                            dependency_prepared,
                            &mut ProjectBuildServices {
                                root: dependency.acquired_source(),
                            },
                        )
                        .expect("interpret dependency build");
                        let dependency_declaration = dependency
                            .acquired_source()
                            .declare_build(dependency_stage.returned())
                            .expect("declare dependency build");
                        let (_, resolved) = dependency
                            .complete_declared(&dependency_declaration)
                            .expect("complete dependency");
                        next_step = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Workspace {
                        ..
                    } => panic!("unexpected workspace dependency"),
                }
            }
        }
    };

    let package_inputs = resolved_graph
        .join_source_result(
            subject,
            &mut returned.source_result().expect("source result"),
        )
        .expect("join source result");
    returned
        .open_product(Some(&package_inputs))
        .expect("open planned product")
}
