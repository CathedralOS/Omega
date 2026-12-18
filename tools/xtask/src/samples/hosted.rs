/*
Support module for `samples`: builds the Omega-written hosted compiler from the
same checkout (`source/application/build.omg`) and compares both compilers'
per-sample verdicts, check streams, and Psi observations.
*/
use super::{SampleCompiler, application, host_target};
use crate::{execution, producer::Producer};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Output, Stdio},
    time::Duration,
};

pub(super) fn build(
    producer: &mut Producer,
    root: &Path,
    evidence: &Path,
    workers: usize,
) -> Result<PathBuf, String> {
    let directory = evidence.join("hosted-compiler");
    fs::create_dir(&directory).map_err(|e| e.to_string())?;
    let build = directory.join("build");
    let report = directory.join("build.txt");
    let compiler = SampleCompiler {
        path: &producer.cli,
        library: &root.join("source/library"),
        workers: Some(workers),
        fixture: None,
        peer: None,
    };
    let mut command = compiler.command();
    command
        .current_dir(root)
        .args([
            "build",
            "--no-opt",
            "--target",
            host_target(),
            "--build-dir",
        ])
        .arg(&build)
        .arg("--report-file")
        .arg(&report)
        .arg(root.join("source/application/build.omg"))
        .stdin(Stdio::null());
    let status = execution::run_with_timeout(
        &mut command,
        &directory,
        "build-hosted",
        Duration::from_secs(7200),
    )?;
    if !status.success() {
        return Err(format!(
            "hosted compiler build {status}, see {}",
            directory.display()
        ));
    }
    let report = fs::read_to_string(report).map_err(|e| e.to_string())?;
    let (path, _) = application::publication(root, &build, &report)?;
    let record = serde_json::json!({"path": path, "sha256": execution::digest(&path)?, "host": host_target(), "source": producer.source});
    execution::write_json(&directory.join("compiler.json"), &record)?;
    producer.executables.push(record);
    producer.verify()?;
    Ok(path)
}

pub(super) struct Verdict {
    pub(super) status: String,
    observation: Observation,
}

enum Observation {
    StatusOnly,
    Check(Output),
    Psi(application::Observation),
}

impl Verdict {
    pub(super) fn status(status: impl Into<String>) -> Self {
        Self {
            status: status.into(),
            observation: Observation::StatusOnly,
        }
    }

    pub(super) fn check(status: &str, output: Output) -> Self {
        Self {
            status: status.into(),
            observation: Observation::Check(output),
        }
    }

    pub(super) fn program(status: String, psi: application::Observation) -> Self {
        Self {
            status,
            observation: Observation::Psi(psi),
        }
    }
}

pub(super) fn compare(
    rust: Result<Verdict, String>,
    hosted: Result<Verdict, String>,
) -> Result<String, String> {
    match (rust, hosted) {
        (Ok(left), Ok(right)) => {
            if left.status != right.status {
                return Err(format!("Rust {} vs hosted {}", left.status, right.status));
            }
            match (&left.observation, &right.observation) {
                (Observation::Psi(a), Observation::Psi(b)) => {
                    application::same_psi(a, b).map_err(|e| format!("Rust vs hosted Psi: {e}"))?
                }
                (Observation::Check(a), Observation::Check(b)) => {
                    if a.status != b.status {
                        return Err(format!(
                            "check exit differs: Rust {} vs hosted {}",
                            a.status, b.status
                        ));
                    }
                    application::equal_bytes("check stdout", &a.stdout, &b.stdout)?;
                    application::equal_bytes("check stderr", &a.stderr, &b.stderr)?;
                }
                (Observation::StatusOnly, Observation::StatusOnly) => {}
                _ => {
                    return Err(format!(
                        "Rust and hosted recorded different observations for {}",
                        left.status
                    ));
                }
            }
            Ok(left.status)
        }
        (Err(a), Err(b)) => Err(format!("both failed: Rust {a}; hosted {b}")),
        (Err(e), Ok(_)) => Err(format!("Rust failed: {e}")),
        (Ok(_), Err(e)) => Err(format!("hosted failed: {e}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_compilers_must_meet_the_same_expectation() {
        let checked = || Ok(Verdict::status("checked"));
        assert_eq!(compare(checked(), checked()).unwrap(), "checked");
        assert!(compare(checked(), Ok(Verdict::status("rejected"))).is_err());
        assert!(
            compare(Err("error".into()), checked())
                .unwrap_err()
                .starts_with("Rust failed")
        );
        assert!(
            compare(checked(), Err("error".into()))
                .unwrap_err()
                .starts_with("hosted failed")
        );
        let error = compare(Err("first".into()), Err("second".into())).unwrap_err();
        assert!(error.contains("first") && error.contains("second"));
    }

    #[test]
    fn a_build_report_must_name_one_file_inside_its_build_directory() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let build = root.join("build");
        fs::create_dir(&build).unwrap();
        let file = build.join("cli");
        fs::write(&file, b"binary").unwrap();
        fs::write(root.join("outside"), b"other").unwrap();
        let lines = "published native output to build/cli\nprocess-exit-excluded\ntrap-presentation: signal 4\n";
        let json = r#"{"status":"ok","native":{"executable":"build/cli","process_exit":"excluded","trap":"signal 4"}}"#;
        let parse =
            |text: &str| application::publication(&root, &build, text).map(|(path, _)| path);
        for report in [lines, json] {
            assert_eq!(parse(report).unwrap(), file.canonicalize().unwrap());
            assert!(parse(&report.repeat(2)).is_err());
            assert!(parse(&report.replace("build/cli", "build/../outside")).is_err());
            assert!(parse(&report.replace("build/cli", "build")).is_err());
        }
        assert!(parse("compiled without publishing\n").is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
