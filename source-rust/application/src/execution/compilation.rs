// Support submodule for `execution`: prepares one target-bound runtime product or registered test plan from Omega source or an admitted saved `.psi` artifact.
use crate::saved_program::{ExecutionProduct, SavedProgramError};
use diagnostics::Diagnostic;
use package_compilation::build_execution::BuildSnapshotRequest;
use product_publication::{CompletedProduct, RetainedNativeArtifact, TerminalRuntimeProvisions};
use std::path::PathBuf;

pub(super) struct RunProduct {
    product: CompletedProduct,
    pub(super) receiver_lock: Option<[u8; 32]>, // Approved host `omega.lock` BLAKE3 digest when running a saved `.psi` artifact.
    pub(super) target: target::TargetProfile,
}

pub(super) struct RunArtifact<'product> {
    pub artifact: &'product terminal_codec::CanonicalTerminalArtifact,
    pub image: Option<&'product RetainedNativeArtifact>, // Present only when a retained native image accompanied the product.
}

impl RunProduct {
    pub(super) fn artifact(&self) -> Option<RunArtifact<'_>> {
        let native = self.product.retained_native_program();
        let portable = self.product.artifact();
        let image = self.product.retained_native_artifact();
        Some(RunArtifact {
            artifact: native
                .as_ref()
                .map(|program| program.psi_artifact())
                .or(portable)?,
            image,
        })
    }

    pub(super) fn runtime(&self) -> Option<&TerminalRuntimeProvisions> {
        self.product.runtime_provisions()
    }

    /// The contained admission of saved Psi the host does not trust.
    pub(super) fn contained(&self) -> Option<&psi_authorization::ContainedTerminalArtifact> {
        self.product.contained_artifact()
    }
}

pub(super) struct ProjectInput<'a> {
    pub root_path: PathBuf,
    pub build_directory: PathBuf,
    pub target_name: Option<String>,
    pub build_snapshot: Option<BuildSnapshotRequest>,
    pub test_selection: Option<&'a compiler::TestSelection>,
}

pub(super) enum CompiledRun {
    Program(RunProduct),
    Tests(Box<project_build::RegisteredTestPlan>),
}

pub(super) fn compile(
    artifact: Option<psi_authorization::AdmittedTerminalArtifact>,
    input: ProjectInput<'_>,
) -> Result<CompiledRun, Vec<Diagnostic>> {
    let ProjectInput {
        root_path,
        build_directory,
        target_name,
        build_snapshot,
        test_selection,
    } = input;
    if let Some(artifact) = artifact {
        if build_snapshot.is_some() {
            return Err(vec![
                Diagnostic::error("a saved Psi program cannot accept source build inputs")
                    .with_refusal_kind(diagnostics::CliRefusalKind::ExecutionCompilationFailed),
            ]);
        }
        let profile = target::TargetProfile::from_omega_target_name(target_name.as_deref())
            .map_err(|error| vec![error])?;
        let host = crate::saved_program::configured_host_packages()?;
        let product = crate::saved_program::prepare(
            artifact,
            profile,
            host.as_ref(),
            ExecutionProduct::Runtime,
        )
        .map_err(|error| match error {
            SavedProgramError::Diagnostics(diagnostics) => diagnostics,
            other @ SavedProgramError::Output(_) | other @ SavedProgramError::Internal(_) => vec![
                Diagnostic::error(other.to_string())
                    .with_refusal_kind(diagnostics::CliRefusalKind::ExecutionCompilationFailed),
            ],
        })?;
        return Ok(CompiledRun::Program(RunProduct {
            product,
            receiver_lock: host.as_ref().map(|packages| packages.approved_digest()),
            target: profile,
        }));
    }
    if root_path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
    {
        return Err(vec![
            Diagnostic::error("execution of a saved Psi program requires producer trust")
                .with_refusal_kind(diagnostics::CliRefusalKind::ExecutionCompilationFailed),
        ]);
    }
    let profile = target::TargetProfile::from_omega_target_name(target_name.as_deref())
        .map_err(|error| vec![error])?;
    let planned = package_manager::project::open_product(
        &root_path,
        profile,
        false,
        &build_directory,
        build_snapshot,
    )?;
    let stage = planned.product_stage(&[profile])?;
    let mut declaration_usage = project_build::DeclarationUsageAdvisories::default();
    planned.collect_declaration_usage(&mut declaration_usage);
    let compiled = if let Some(selection) = test_selection {
        let tests = stage.plan_registered_tests(
            profile,
            &[],
            project_build::TestExecution::Interpret,
            selection,
            &mut Default::default(),
        )?;
        // The registered roots supply the executable entries. Check the
        // enclosing product just as build does for a source package.
        let mut advisories = stage
            .check_targets(
                &[profile],
                Some(&mut declaration_usage),
                &mut Default::default(),
            )
            .and_then(|checked| {
                let mut rows = checked.shared_advisories();
                rows.extend(checked.for_target(profile)?);
                Ok(rows)
            })
            .map_err(|mut rows| {
                planned.attribute_diagnostics(&mut rows);
                rows
            })?;
        if !advisories.is_empty() {
            planned.attribute_diagnostics(&mut advisories);
            let mut text = String::new();
            diagnostics::write_diagnostics(&mut text, &advisories)
                .expect("writing to a String succeeds");
            eprintln!("{text}");
        }
        CompiledRun::Tests(Box::new(tests))
    } else {
        let program = stage.program(profile, Vec::new())?;
        let request = compiler::CompileRequest::Runtime {
            program,
            entry_memory: &[],
        };
        let product = match compiler::compile(
            request,
            compiler::CompileOptions {
                declaration_usage: Some(&mut declaration_usage),
                ..Default::default()
            },
        )
        .map_err(|failure| {
            let mut rows = failure.into_diagnostics();
            planned.attribute_diagnostics(&mut rows);
            rows
        })?
        .artifact
        {
            compiler::Artifact::Runtime(product) => product,
            compiler::Artifact::Psi(_) | compiler::Artifact::Native(_) => {
                return Err(vec![
                    Diagnostic::error("run request did not produce a runtime product")
                        .with_refusal_kind(diagnostics::CliRefusalKind::ExecutionCompilationFailed),
                ]);
            }
        };
        CompiledRun::Program(RunProduct {
            product,
            receiver_lock: None,
            target: profile,
        })
    };
    let mut file_imports = project_build::FileImportAdvisories::default();
    planned.collect_file_imports(&mut file_imports);
    crate::commands::report_unused_imports(&file_imports);
    crate::commands::report_unused_declarations(&declaration_usage);
    Ok(compiled)
}
