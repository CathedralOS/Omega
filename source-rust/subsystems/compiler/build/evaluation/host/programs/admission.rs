// Support module for `host::programs` that admits `ProgramLaunch` reach
// ceilings, validates launcher result shapes, pins bindings, and probes host
// confinement before Build entry.

use super::{ProgramInstallation, ResultShape};
use diagnostics::Diagnostic;
use package_compilation::build_execution::{
    BuildDirectoryMappings, BuildProgramInvocation, DEFAULT_PROGRAM_TIMEOUT_MS, ProgramGrant,
    ProgramLaunchTable,
};
use source_compiler::publication::{ProducedTerminalProgram, TerminalBuildRequestOperation};
use std::sync::{Arc, Mutex};

const MAX_MAPPED_BUILD_PROGRAMS: usize = 64;
const MAX_MAPPED_BUILD_DEPTH: usize = 4;

fn populate_mapped_directory_grants(
    table: &mut ProgramLaunchTable,
    directories: &BuildDirectoryMappings,
) -> Result<(), String> {
    let mut discovered_count = 0usize;
    for (guest_root, mapping) in directories.entries() {
        let Some(bound_root) = mapping.backing().live_bound() else {
            continue;
        };
        collect_mapped_directory_executables(
            table,
            guest_root,
            bound_root,
            "",
            0,
            &mut discovered_count,
        )?;
    }
    Ok(())
}

fn collect_mapped_directory_executables(
    table: &mut ProgramLaunchTable,
    guest_root: &str,
    bound_root: &platform_custody::bound_directory::BoundDirectory,
    relative_directory: &str,
    depth: usize,
    discovered_count: &mut usize,
) -> Result<(), String> {
    if depth > MAX_MAPPED_BUILD_DEPTH || *discovered_count >= MAX_MAPPED_BUILD_PROGRAMS {
        return Ok(());
    }
    let directory = if relative_directory.is_empty() {
        bound_root.clone()
    } else {
        match bound_root.subtree(relative_directory.as_bytes()) {
            Ok(subtree) => subtree,
            Err(_) => return Ok(()),
        }
    };
    let Ok(entries) = directory.list_entries() else {
        return Ok(());
    };
    for (entry_name, is_directory) in entries {
        if *discovered_count >= MAX_MAPPED_BUILD_PROGRAMS {
            break;
        }
        let child_relative = if relative_directory.is_empty() {
            entry_name
        } else {
            format!("{relative_directory}/{entry_name}")
        };
        if is_directory {
            collect_mapped_directory_executables(
                table,
                guest_root,
                bound_root,
                &child_relative,
                depth + 1,
                discovered_count,
            )?;
            continue;
        }
        let Ok((_, canonical_path)) =
            bound_root.resolve_regular_file_path(child_relative.as_bytes())
        else {
            continue;
        };
        let Ok(image) = build_program_launch::ReviewedProgram::capture(&canonical_path) else {
            continue;
        };
        let normalized_relative = if cfg!(windows) {
            child_relative
                .strip_suffix(".exe")
                .or_else(|| child_relative.strip_suffix(".EXE"))
                .unwrap_or(&child_relative)
        } else {
            &child_relative
        };
        let logical_path = if guest_root == "/" {
            format!("/{normalized_relative}")
        } else {
            format!("{guest_root}/{normalized_relative}")
        };
        if table.get(&logical_path).is_some() {
            continue;
        }
        let meaning = build_consent::RestrictedProgramLaunch {
            logical_path: logical_path.into(),
            image_sha256: image.image_sha256(),
            readable: Vec::new(),
            writable: Vec::new(),
            timeout_ms: DEFAULT_PROGRAM_TIMEOUT_MS,
        };
        table.insert(ProgramGrant {
            image,
            meaning,
            files: None,
        })?;
        *discovered_count += 1;
    }
    Ok(())
}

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

        if !invocation.table.is_empty() && !invocation.allow {
            return Err(refused(
                "an executable binding needs the ProgramLaunch ceiling".into(),
            ));
        }
        let mut table = if invocation.table.is_empty() {
            ProgramLaunchTable::new()
        } else {
            invocation.table.clone()
        };
        if invocation.allow && table.is_empty() && (reaches_launch || delegates_programs) {
            populate_mapped_directory_grants(&mut table, filesystem.directories())
                .map_err(refused)?;
        }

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
            build_program_launch::require_host(worker)
                .map_err(|error| refused(error.to_string()))?;
        }
        Ok(Arc::new(Self {
            entry_name: Arc::from(entry),
            worker: invocation.worker.clone(),
            table,
            runtime_cases: result,
            launched: Mutex::new(ProgramLaunchTable::new()),
            reaches_launch,
            delegates_programs,
        }))
    }
}
