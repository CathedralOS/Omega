// Support submodule for `execution`: compiles a project once and interprets a batch of named stdin cases into an output directory and `results.tsv`.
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
    pub psi_work_budget: Option<std::num::NonZeroU64>, // Defaults to `DEFAULT_PSI_WORK_ALLOWANCE` per case when omitted.
    pub inputs: Vec<PathBuf>, // Run in order; each case is named by its file stem.
    pub output_directory: PathBuf, // Must not already exist; created fresh via `create_dir`.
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
        let insert_at = validate_case_name(&path).and_then(|name| {
            search_seen_case_name(&seen_names, &inputs, name.as_str())
                .err()
                .map(|index| (index, name))
        });
        let Some((insert_at, name)) = insert_at else {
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
        None,
        present_test,
    )?
    .expect("case execution requests a program without selecting tests");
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
    if request.keep_artifacts
        && !cases.is_empty()
        && cases.iter().all(|case| {
            !matches!(
                case.termination,
                PsiTermination::Unavailable(_) | PsiTermination::Failed(_)
            )
        })
    {
        retained_artifacts::retain(&report, &build_dir)?;
    }
    {
        use std::io::Write as _;
        std::fs::File::create_new(directory.join("results.tsv"))
            .and_then(|mut file| file.write_all(table.as_bytes()))
            .map_err(RunError::ReferenceOutput)?;
    }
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
    let fingerprint = report
        .artifact()
        .map(|product| product.artifact.view().identity().program_fingerprint);
    for input in inputs {
        let outcome = TerminalOutcome::from(psi::execute(
            report,
            Some(terminal_runtime::TerminalStandardInput::File(input.open()?)),
            budget,
            directories.clone(),
            program_launch.clone(),
            guest_arguments.to_vec(),
            psi::Output::Profile,
        ));
        if let TerminalOutcome::Completed(observation) = &outcome {
            input.write_observation(directory, "stdout", &observation.stdout)?;
            input.write_observation(directory, "stderr", &observation.stderr)?;
            let mut usage = format_work_tsv(observation, budget);
            if let Some(id) = fingerprint {
                let _ = writeln!(usage, "program_fingerprint\t{id}");
            }
            for row in &observation.branches {
                if row.executions != 0 {
                    let _ = writeln!(
                        usage,
                        "branch\tm{}\tb{}\te{}\t{}",
                        row.machine.get(),
                        row.block.get(),
                        row.edge.get(),
                        row.executions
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
            for character in detail.chars() {
                table.push(match character {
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

// Maintain a sorted index of seen case names in a flat `Vec<usize>` (avoiding
// `HashSet`/`BTreeSet`) to reject duplicate stems before compiling or running.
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

fn validate_case_name(path: &Path) -> Option<String> {
    let stem = path.file_stem()?.to_str()?;
    if stem.is_empty()
        || stem == "."
        || stem == ".."
        || stem
            .chars()
            .any(|character| character.is_ascii_control() || matches!(character, '/' | '\\'))
    {
        return None;
    }
    Some(stem.to_owned())
}

#[cfg(test)]
mod tests {
    use super::validate_case_name;
    use std::path::Path;

    #[test]
    fn validate_case_name_accepts_portable_stems_and_rejects_unsafe_ones() {
        assert_eq!(
            validate_case_name(Path::new("/inputs/case_01.stdin")).as_deref(),
            Some("case_01")
        );
        assert_eq!(
            validate_case_name(Path::new("nested/a.b.stdin")).as_deref(),
            Some("a.b")
        );
        for rejected in [
            "",
            "..stdin",
            "...stdin",
            "bad\tname.stdin",
            "bad\nname.stdin",
            "bad\rname.stdin",
            "bad\x07name.stdin",
        ] {
            assert_eq!(
                validate_case_name(Path::new(rejected)),
                None,
                "expected rejection for {rejected:?}"
            );
        }

        #[cfg(unix)]
        {
            use std::ffi::OsStr;
            use std::os::unix::ffi::OsStrExt;

            assert_eq!(validate_case_name(Path::new("bad\\name.stdin")), None);
            let non_utf8 = Path::new(OsStr::from_bytes(b"case_\xff.stdin"));
            assert_eq!(validate_case_name(non_utf8), None);
        }
    }
}
