// Support module for `host::programs` that admits `ProgramLaunch` reach
// ceilings, validates launcher result shapes, pins bindings, and probes host
// confinement before Build entry.

use super::{ProgramInstallation, ResultShape};
use diagnostics::Diagnostic;
use package_compilation::build_execution::{BuildProgramInvocation, ProgramLaunchTable};
use source_compiler::publication::{ProducedTerminalProgram, TerminalBuildRequestOperation};
use std::sync::{Arc, Mutex};

impl ProgramInstallation {
    pub(crate) fn admit(
        artifact: &ProducedTerminalProgram,
        invocation: &BuildProgramInvocation,
        entry: &str,
        filesystem: &package_compilation::BuildMachineFilesystemScope,
        imports: &[semantic_vocabulary::BoundaryMachineId],
    ) -> Result<Arc<Self>, Vec<Diagnostic>> {
        let refused = |why: String| {
            vec![
                Diagnostic::error(format!("Build `{entry}` ProgramLaunch: {why}"))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid),
            ]
        };
        let view = artifact.view();
        let calls = artifact
            .build_requests()
            .calls_for(view)
            .ok_or_else(|| refused("lost the program demand source".into()))?;
        let mut reaches_launch = false;
        let mut delegates_programs = false;
        let mut result = None;
        if !imports.is_empty() {
            for call in calls
                .iter()
                .filter(|call| imports.contains(&call.site.boundary))
            {
                match call.action {
                    TerminalBuildRequestOperation::LaunchProgram => {
                        reaches_launch = true;
                        if !invocation.allow {
                            let caller = view
                                .module()
                                .machine(call.site.machine)
                                .and_then(|body| body.declaration.as_ref())
                                .and_then(|declaration| {
                                    view.module()
                                        .identities
                                        .text(declaration.machine.identity())
                                })
                                .unwrap_or(entry);
                            return Err(vec![Diagnostic::error(format!(
                                "Build entry `{entry}`: `{caller}` uses `ProgramLaunch` without permission"
                            )).with_refusal_kind(diagnostics::BuildRefusalKind::BuildAdmissionInvalid)]);
                        }
                        let boundary = view
                            .module()
                            .boundary_machine(call.site.boundary)
                            .ok_or_else(|| refused("missing launcher signature".into()))?;
                        let terminal_psi::BoundaryMachineResult::Structural(result_type) =
                            &boundary.result
                        else {
                            return Err(refused("invalid launcher result".into()));
                        };
                        let candidate =
                            ResultShape::new(view.module(), result_type.structural_type)
                                .map_err(refused)?;
                        if let Some(previous) = result.as_ref()
                            && previous != &candidate
                        {
                            return Err(refused(
                                "inconsistent launcher result declarations".into(),
                            ));
                        }
                        result = Some(candidate);
                    }
                    TerminalBuildRequestOperation::DelegateProgram => {
                        delegates_programs = true;
                    }
                    TerminalBuildRequestOperation::SendDatagram
                    | TerminalBuildRequestOperation::ReceiveDatagram
                    | TerminalBuildRequestOperation::ArtifactOnly
                    | TerminalBuildRequestOperation::InheritNetwork
                    | TerminalBuildRequestOperation::RemapDirectory
                    | TerminalBuildRequestOperation::PathDependency
                    | TerminalBuildRequestOperation::BundledDependency
                    | TerminalBuildRequestOperation::GitDependency
                    | TerminalBuildRequestOperation::InputBinding
                    | TerminalBuildRequestOperation::AddBinding
                    | TerminalBuildRequestOperation::ExtendReach
                    | TerminalBuildRequestOperation::ExtendWorkspace
                    | TerminalBuildRequestOperation::CopyBytes
                    | TerminalBuildRequestOperation::PrepareDependency
                    | TerminalBuildRequestOperation::ValidateDependency
                    | TerminalBuildRequestOperation::ValidateBinding
                    | TerminalBuildRequestOperation::LogLine
                    | TerminalBuildRequestOperation::ConfigureTestFixture
                    | TerminalBuildRequestOperation::ConfigureTestEngine
                    | TerminalBuildRequestOperation::ConfigureTestTag
                    | TerminalBuildRequestOperation::SandboxWrite => continue,
                }
            }
        }

        if (!invocation.bindings.is_empty() || !invocation.table.is_empty()) && !invocation.allow {
            return Err(refused(
                "an executable binding needs the ProgramLaunch ceiling".into(),
            ));
        }
        let table = if invocation.bindings.is_empty() {
            if invocation.table.is_empty() {
                ProgramLaunchTable::new()
            } else {
                invocation.table.clone()
            }
        } else {
            let mut pinned = invocation.clone();
            pinned.pin_bindings().map_err(refused)?;
            pinned.table
        };

        for grant in table.values() {
            // Delegated grants already carry forwarded input snapshots and a live
            // output sink from the parent activation; only check liveness here.
            if let Some(files) = &grant.files {
                if let Some(output) = &files.output {
                    output.require_live().map_err(refused)?;
                }
                continue;
            }
            filesystem
                .admit_program_files(&grant.meaning.readable, &grant.meaning.writable)
                .map_err(|why| refused(format!("program `{}`: {why}", grant.logical_path())))?;
        }
        if !table.is_empty() {
            let worker = invocation
                .worker
                .as_deref()
                .ok_or_else(|| refused("no program supervisor was installed".into()))?;
            build_program_launch::require_host(worker).map_err(|e| refused(e.to_string()))?;
        }
        Ok(Arc::new(Self {
            entry_name: entry.to_owned(),
            worker: invocation.worker.clone(),
            table,
            runtime_cases: result,
            launched: Mutex::new(ProgramLaunchTable::new()),
            reaches_launch,
            delegates_programs,
        }))
    }
}
