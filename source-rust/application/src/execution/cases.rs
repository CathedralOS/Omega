//! Compile a batch once, then interpret each named input.
use super::{
    DEFAULT_PSI_WORK_ALLOWANCE, PsiTermination, RunError, TerminalOutcome, compilation,
    format_work_tsv, psi, retained_artifacts,
};
use package_compilation::build_execution::BuildSnapshotRequest;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write;
use std::path::{Path, PathBuf};

pub struct CaseRunRequest {
    pub run_directories: platform_custody::directory_mappings::DirectoryMappings,
    pub program_launch: terminal_runtime::TerminalProgramLaunchDelegation,
    pub guest_arguments: Vec<String>,
    pub build_snapshot: Option<BuildSnapshotRequest>,
    pub root_path: PathBuf,
    pub target_name: Option<String>,
    pub psi_work_budget: Option<std::num::NonZeroU64>,
    pub inputs: Vec<PathBuf>, // Run in order; each case is named by its file stem.
    pub output_directory: PathBuf,
    pub keep_artifacts: bool,
}

pub struct CaseOutcome {
    pub name: String,
    pub termination: PsiTermination,
}

pub struct CaseRunOutcome {
    pub build_dir: PathBuf,
    pub cases: Vec<CaseOutcome>,
}

struct InputCase {
    path: PathBuf,
    name: String,
}

impl InputCase {
    fn open(&self) -> Result<std::fs::File, RunError> {
        std::fs::File::open(&self.path).map_err(RunError::StandardInput)
    }

    fn output_path(&self, directory: &Path, suffix: &str) -> PathBuf {
        directory.join(format!("{}.{suffix}", self.name))
    }

    fn write_observation(
        &self,
        directory: &Path,
        suffix: &str,
        bytes: &[u8],
    ) -> Result<(), RunError> {
        use std::io::Write;
        let path = self.output_path(directory, suffix);
        // Distinct stems can refer to the same file on a case-insensitive volume.
        // Preserve the first case's evidence and withhold the batch result if so.
        std::fs::File::create_new(&path)
            .and_then(|mut file| file.write_all(bytes))
            .map_err(|error| {
                RunError::ReferenceOutput(std::io::Error::new(
                    error.kind(),
                    format!("{}: {error}", path.display()),
                ))
            })
    }
}

pub fn run_project_cases(
    artifact: Option<psi_authorization::AdmittedTerminalArtifact>,
    request: CaseRunRequest,
    present_test: impl FnMut(&str),
) -> Result<CaseRunOutcome, RunError> {
    let budget = request
        .psi_work_budget
        .map_or(DEFAULT_PSI_WORK_ALLOWANCE, std::num::NonZeroU64::get);
    let scratch = TemporaryDirectory::create("probe", request.keep_artifacts)
        .map_err(RunError::TemporaryStorage)?;
    let build_dir = scratch.path().to_path_buf();
    let directory = &request.output_directory;
    let mut seen_names: Vec<usize> = Vec::with_capacity(request.inputs.len());
    let mut inputs: Vec<InputCase> = Vec::with_capacity(request.inputs.len());
    for path in request.inputs {
        let name = path
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let insert_at = if name.is_empty() || name.contains(['\t', '\r', '\n']) {
            None
        } else {
            search_seen_case_name(&seen_names, &inputs, name.as_str()).err()
        };
        let Some(insert_at) = insert_at else {
            return Err(RunError::StandardInput(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!(
                    "case {} needs a distinct output name that fits one results.tsv field",
                    path.display()
                ),
            )));
        };
        seen_names.insert(insert_at, inputs.len());
        inputs.push(InputCase { path, name });
    }
    let report = super::prepare_program(
        artifact,
        compilation::ProjectInput {
            root_path: request.root_path,
            build_directory: build_dir.clone(),
            build_snapshot: request.build_snapshot,
            target_name: request.target_name,
            test_selection: None,
        },
        present_test,
    )?;
    if request.keep_artifacts {
        retained_artifacts::retain(&report, &build_dir)?;
    }
    std::fs::create_dir(directory).map_err(RunError::ReferenceOutput)?;
    let (cases, table) = psi_cases(
        &inputs,
        directory,
        &report,
        budget,
        &request.run_directories,
        &request.program_launch,
        &request.guest_arguments,
    )?;
    std::fs::write(directory.join("results.tsv"), table).map_err(RunError::ReferenceOutput)?;
    Ok(CaseRunOutcome { build_dir, cases })
}

fn psi_cases(
    inputs: &[InputCase],
    directory: &Path,
    report: &compilation::RunProduct,
    budget: u64,
    directories: &platform_custody::directory_mappings::DirectoryMappings,
    program_launch: &terminal_runtime::TerminalProgramLaunchDelegation,
    guest_arguments: &[String],
) -> Result<(Vec<CaseOutcome>, String), RunError> {
    let mut cases = Vec::with_capacity(inputs.len());
    let mut table = String::from("case\ttermination\tdetail\n");
    let mut branches = Vec::new();
    let fingerprint = report.artifact().map(|program| {
        for machine in &program.artifact.semantic_module().machines {
            for block in &machine.blocks {
                if block.terminator.edges().take(2).count() > 1 {
                    branches.extend(
                        block
                            .terminator
                            .edges()
                            .map(|edge| (machine.id, block.id, edge)),
                    );
                }
            }
        }
        program.artifact.view().identity().program_fingerprint
    });
    for input in inputs {
        let outcome = TerminalOutcome::from(psi::execute(
            report,
            Some(Box::new(input.open()?)),
            budget,
            directories.clone(),
            program_launch.clone(),
            guest_arguments.to_vec(),
            false,
        ));
        if let TerminalOutcome::Completed(observation) = &outcome {
            input.write_observation(directory, "stdout", &observation.stdout)?;
            input.write_observation(directory, "stderr", &observation.stderr)?;
            let mut usage = format_work_tsv(observation, budget);
            if let Some(id) = fingerprint {
                let _ = writeln!(usage, "program_fingerprint\t{id}");
            }
            for &(machine, block, edge) in &branches {
                if let Some(charge) = observation
                    .work_usage
                    .at(terminal_work::WorkChargeSite::Edge(edge))
                {
                    let _ = writeln!(
                        usage,
                        "branch\tm{}\tb{}\te{}\t{}",
                        machine.get(),
                        block.get(),
                        edge.get(),
                        charge.executions()
                    );
                }
            }
            input.write_observation(directory, "psi.work.tsv", usage.as_bytes())?;
            for (position, contents) in &observation.private_entry_ram {
                input.write_observation(
                    directory,
                    &format!("entry-ram.{position}.bin"),
                    contents,
                )?;
            }
        }
        let termination = PsiTermination::of(&outcome);
        let (kind, detail) = termination.columns();
        write!(table, "{}\t{kind}\t", input.name).unwrap();
        if detail
            .bytes()
            .any(|byte| matches!(byte, b'\t' | b'\r' | b'\n'))
        {
            for ch in detail.chars() {
                table.push(match ch {
                    '\t' | '\r' | '\n' => ' ',
                    other => other,
                });
            }
            table.push('\n');
        } else {
            writeln!(table, "{detail}").unwrap();
        }
        cases.push(CaseOutcome {
            name: input.name.clone(),
            termination,
        });
    }
    Ok((cases, table))
}

fn search_seen_case_name(
    seen_names: &[usize],
    inputs: &[InputCase],
    name: &str,
) -> Result<usize, usize> {
    let Some((&first, rest)) = seen_names.split_first() else {
        return Err(0);
    };
    match inputs[first].name.as_str().cmp(name) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    let Some((&last, middle)) = rest.split_last() else {
        return Err(1);
    };
    match inputs[last].name.as_str().cmp(name) {
        std::cmp::Ordering::Less => return Err(seen_names.len()),
        std::cmp::Ordering::Equal => return Ok(seen_names.len() - 1),
        std::cmp::Ordering::Greater => {}
    }
    match middle.binary_search_by(|&existing| inputs[existing].name.as_str().cmp(name)) {
        Ok(offset) => Ok(1 + offset),
        Err(offset) => Err(1 + offset),
    }
}
