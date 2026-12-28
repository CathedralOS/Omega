// Support submodule for `arguments`: parses `omega build`, `omega --check`, `omega --emit-psi`, and saved `.psi` compilation flags.

use super::{option_value, parse_build_input};
use compiler::stage_validators::StageValidatorRequest;
use package_compilation::BuildSourceCaptureRequest;
use package_compilation::optimization_requests::{OptimizationRollback, RollbackScope};
use std::path::PathBuf;

#[derive(Clone)]
pub(crate) struct CompileArguments {
    pub(crate) staged_build: bool, // True for `omega build`; required for native source publication and `--profile`/`--build-args`.
    pub(crate) profile_name: Option<String>,
    pub(crate) build_arguments: Vec<String>, // Forwarded verbatim after `--build-args` or `--`.
    pub(crate) build_dir: Option<PathBuf>,
    pub(crate) programs: package_compilation::build_execution::BuildProgramInvocation,
    pub(crate) network: package_compilation::build_execution::BuildNetworkInvocation,
    pub(crate) build_directories: platform_custody::directory_mappings::DirectoryMappings,
    pub(crate) build_inputs: Option<BuildSourceCaptureRequest>,
    pub(crate) check_only: bool,
    pub(crate) floor_only: bool, // Only valid with `check_only`; restricts proof discharge to the required automatic floor.
    pub(crate) verify: bool, // Only valid with `check_only`; requires every bound target row to have accepted lockfile consent.
    pub(crate) compare_tests: bool,
    pub(crate) psi_work_budget: Option<std::num::NonZeroU64>,
    pub(crate) test_selection: Option<compiler::TestSelection>, // `Some` iff `--tests` or `--compare-tests` was requested.
    pub(crate) emit_psi: Option<PathBuf>, // Must end in `.psi`; mutually exclusive with `check_only` and `build_dir`.
    pub(crate) omit_proof_certificates: bool,
    pub(crate) trusted_artifact: Option<String>, // 64 lowercase hex digits; only valid when `root_path` is a `.psi` file.
    pub(crate) max_psi_input_bytes: Option<u64>,
    pub(crate) max_psi_output_bytes: Option<u64>,
    pub(crate) offline: bool,
    pub(crate) timings: bool,
    pub(crate) report_file: Option<PathBuf>,
    pub(crate) root_path: PathBuf,
    pub(crate) target_names: Vec<String>, // Every --target named, in first-seen order, repeats removed; empty means host default.
    pub(crate) optimization_rollback: OptimizationRollback,
    pub(crate) stage_validators: StageValidatorRequest, // Empty unless --validator or --every-validator.
}

pub(super) const USAGE: &str = concat!(
    "usage: omega --check [--floor-only] [--verify] [<root.omg>]\n       omega build [--offline] [--timings] [--report-file <path>] [--build-dir <dir>] [--build-input <path>]... [--optional-build-input <path>]... [--target <name>]... [--disable-optimization <ExactName>]... [--validator <ExactName>]... [--every-validator] <root.omg>\n       ",
    "omega build --list-profiles <root.omg>\n       omega build [--profile <name>] [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]... [--allow Network] [--allow ProgramLaunch] [--tests | --compare-tests] [--psi-work-budget <positive-u64>] [--group <ExactGroup>]... [--tag <ExactTag>]... [--exclude-tag <ExactTag>]... <root.omg> [(--build-args | --) <build-arg>...]\n       omega --emit-psi <program.psi> [--omit-proof-certificates] [--max-psi-output-bytes <bytes>] [--target <name>]... <root.omg>\n       omega --trusted-artifact <manifest-id> [--max-psi-input-bytes <bytes>] [--target <name>] [--build-dir <dir>] <program.psi>\n       ",
    super::run::run_help!(synopsis),
    "\n       omega psi inspect --machine <qualified> [--target <name>] [--output <file>] <root.omg>\n       omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <new-file> | --verify-observation-profile <file>]\n       omega source parse [--] <file>\n       omega source format [--check] (--stdin | [--] <path>...)\n       omega source analyze (<root.omg> | --artifact <file>) [--target <name>] [--summary | --details | --finding <number>] [--timings] [--wire <new-file>] ...\n       omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>\n       omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>\n       omega packages audit --kind <local|git> <locator> [--rev <rev>]\n       omega packages audit [--project <dir>] [--target <name>]... [--details] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages update [package-or-alias...] [--to <revision>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages <install|update> --resume [--project <dir>] [--offline]\n       omega packages <install|update> --discard-review [--project <dir>] [--offline]\n       omega --version\n--tests runs registered test groups. --compare-tests also compares interpreted tests with their compiled executables.\n--group, --tag, and --exclude-tag select exact names and may be repeated in test mode.\nomega build <root.omg> evaluates the staged Build with the invocation's grants.\nNative source compilation requires omega build <root.omg>.\n--floor-only requires --check. It restricts automatic proof discharge to the required automatic floor.\n--verify requires --check. Source checking re-verifies the captured package sources under their locked pins.\n--offline disables package source network acquisition for this invocation.\nrun and psi inspect do not support --offline.\nFor omega run, --target selects the target environment for interpretation.\n",
    super::run::run_help!(work_budget),
    "\n",
    super::run::run_help!(host_packages),
    "\n--omit-proof-certificates requires --emit-psi. The saved program cannot supply certificates for verification or reuse.\n--build-input and --optional-build-input select the exact root source inventory shared by Build and Product, relative to the source root.\nDirectories include their subtrees; required source files must be included explicitly.\n--report-file writes the produced compile report as a plain-text observation file at the named path.\n--validator runs one named stage-output check inside this compilation; repeat it for more. --every-validator runs every applicable registered validator and reports the rest as inapplicable. Default compilation runs none.\n--verbose lists every diagnostic in full. By default, long messages are shortened and each cause prints once with the number of other errors that share it.",
);

pub(super) fn parse_arguments(
    arguments: &mut super::Arguments,
) -> Result<Option<CompileArguments>, String> {
    parse_source(arguments, false)
}

pub(super) fn parse_source(
    arguments: &mut super::Arguments,
    staged_build: bool,
) -> Result<Option<CompileArguments>, String> {
    let mut profile_name = None;
    let mut build_arguments = Vec::new();
    let mut build_directory = None;
    let mut build_inputs = Vec::new();
    let mut build_directories = Default::default();
    let mut grants = super::build_grants::Arguments::default();
    let mut check_only = false;
    let mut floor_only = false;
    let mut compare_tests = false;
    let mut run_tests = false;
    let mut psi_work_budget = None;
    let mut test_selection = compiler::TestSelection::default();
    let mut emit_psi = None;
    let mut omit_proof_certificates = false;
    let mut trusted_artifact = None;
    let mut max_psi_input_bytes = None;
    let mut max_psi_output_bytes = None;
    let mut disabled_optimizations = Vec::new();
    let mut help = false;
    let mut offline = false;
    let mut timings = false;
    let mut verify = false;
    let mut report_file = None;
    let mut root_path = None;
    let mut target_names: Vec<String> = Vec::new();
    let mut validator_names: Vec<String> = Vec::new();
    let mut every_validator = false;

    while let Some(argument) = arguments.next_argument() {
        if grants.take(&argument, arguments)? {
            continue;
        }

        match argument.to_str() {
            Some("--profile") if staged_build => super::take_profile(arguments, &mut profile_name)?,
            Some(separator @ ("--build-args" | "--")) if staged_build => {
                if root_path.is_none() {
                    return Err(format!("{separator} must follow the Build source path"));
                }
                build_arguments = arguments.take_section("Build", separator, false)?;
                break;
            }
            Some(flag @ "--help") => super::set_flag(&mut help, flag)?,
            Some("--offline") => super::set_flag(&mut offline, "--offline")?,
            Some("--psi-work-budget") => {
                super::parse_psi_work_budget(arguments, &mut psi_work_budget)?
            }
            Some("--compare-tests") => super::set_flag(&mut compare_tests, "--compare-tests")?,
            Some("--tests") => super::set_flag(&mut run_tests, "--tests")?,
            Some(flag @ ("--group" | "--tag" | "--exclude-tag")) => {
                super::test_selection::push(&mut test_selection, flag, arguments)?;
            }
            Some("--check") => super::set_flag(&mut check_only, "--check")?,
            Some("--floor-only") => super::set_flag(&mut floor_only, "--floor-only")?,
            Some("--verify") => super::set_flag(&mut verify, "--verify")?,
            Some("--timings") => super::set_flag(&mut timings, "--timings")?,
            Some("--emit-psi") => {
                super::set_once(&mut emit_psi, "--emit-psi", || {
                    let path = PathBuf::from(super::take_value(arguments, "--emit-psi")?);
                    if !path
                        .extension()
                        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
                    {
                        return Err("--emit-psi requires a .psi output file".into());
                    }
                    Ok(path)
                })?;
            }
            Some(flag @ "--omit-proof-certificates") => {
                super::set_flag(&mut omit_proof_certificates, flag)?;
            }
            Some("--max-psi-output-bytes") => {
                super::parse_byte_limit(
                    arguments,
                    "--max-psi-output-bytes",
                    &mut max_psi_output_bytes,
                )?;
            }
            Some("--max-psi-input-bytes") => {
                super::parse_byte_limit(
                    arguments,
                    "--max-psi-input-bytes",
                    &mut max_psi_input_bytes,
                )?;
            }
            Some("--trusted-artifact") => {
                super::parse_trusted_artifact(arguments, &mut trusted_artifact)?;
            }
            Some("--report-file") => {
                super::set_once(&mut report_file, "--report-file", || {
                    option_value(arguments)
                        .map(PathBuf::from)
                        .ok_or_else(|| "--report-file requires a path".into())
                })?;
            }
            Some("--build-dir") => {
                super::set_once(&mut build_directory, "--build-dir", || {
                    option_value(arguments)
                        .map(PathBuf::from)
                        .ok_or_else(|| "--build-dir requires a directory".into())
                })?;
            }
            Some("--target") => {
                let target_name = super::take_text(arguments, "--target")?;
                if !target_names.contains(&target_name) {
                    target_names.push(target_name);
                }
            }
            Some(flag @ ("--build-directories-readonly" | "--build-directories-readwrite")) => {
                super::parse_directory(arguments, flag, &mut build_directories)?;
            }
            Some(flag @ ("--build-input" | "--optional-build-input")) => {
                build_inputs.push(parse_build_input(arguments, flag)?);
            }
            Some("--validator") => {
                validator_names.push(super::take_text(arguments, "--validator")?);
            }
            Some("--every-validator") => {
                super::set_flag(&mut every_validator, "--every-validator")?;
            }
            Some("--disable-optimization") => {
                disabled_optimizations.push(super::take_text(arguments, "--disable-optimization")?);
            }
            _ => super::positional(argument, &mut root_path, |path| Ok(PathBuf::from(path)))?,
        }
    }

    if help {
        return Ok(None);
    }
    let optimization_rollback =
        OptimizationRollback::from_exact_names(disabled_optimizations.iter().map(String::as_str))
            .map_err(|error| error.to_string())?;
    if check_only {
        RollbackScope::Check.validate(&optimization_rollback)?;
    } else if emit_psi.is_some() {
        RollbackScope::Psi.validate(&optimization_rollback)?;
    }
    let build_inputs = if build_inputs.is_empty() {
        None
    } else {
        Some(BuildSourceCaptureRequest::new(build_inputs)?)
    };
    let stage_validators = StageValidatorRequest::from_exact_names(
        validator_names.iter().map(String::as_str),
        every_validator,
    )?;
    if floor_only && !check_only {
        return Err("--floor-only requires --check".into());
    }
    if verify && !check_only {
        return Err("--verify requires --check".into());
    }
    let root_path = match root_path {
        Some(path) => path,
        None if check_only => {
            let directory = std::env::current_dir()
                .map_err(|error| format!("cannot find the current directory: {error}"))?;
            package_manager::project::discover_check_root(&directory)?
        }
        None => return Err("missing root Omega source or Psi path".into()),
    };
    let saved = root_path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"));
    if (run_tests || compare_tests) && (check_only || emit_psi.is_some() || saved) {
        let flag = if compare_tests {
            "--compare-tests"
        } else {
            "--tests"
        };
        return Err(format!(
            "{flag} requires a source build that runs its registered tests"
        ));
    }
    let test_selection = super::test_selection::finish(
        test_selection,
        run_tests || compare_tests,
        "--tests or --compare-tests",
    )?;
    if psi_work_budget.is_some() && test_selection.is_none() {
        return Err("--psi-work-budget requires --tests or --compare-tests on a build".into());
    }
    if omit_proof_certificates && emit_psi.is_none() {
        return Err("--omit-proof-certificates requires --emit-psi".into());
    }
    if max_psi_output_bytes.is_some() && emit_psi.is_none() {
        return Err("--max-psi-output-bytes requires --emit-psi".into());
    }
    if max_psi_input_bytes.is_some() && !saved {
        return Err("--max-psi-input-bytes applies to a saved .psi program".into());
    }
    if trusted_artifact.is_some() && !saved {
        return Err("--trusted-artifact applies to a saved .psi program".into());
    }
    let (programs, network) = grants.finish()?;
    // Saved `.psi` compilation bypasses source-to-Psi entirely, so refuse any
    // source-stage, dump, timing, or Build-grant flags rather than silently
    // ignoring them.
    if saved
        && (emit_psi.is_some()
            || check_only
            || floor_only
            || verify
            || offline
            || timings
            || report_file.is_some()
            || build_inputs.is_some()
            || !build_directories.is_empty()
            || !stage_validators.is_empty()
            || !optimization_rollback.is_empty()
            || programs.allow
            || network.is_granted())
    {
        return Err(
            "saved Psi compilation accepts --trusted-artifact, --max-psi-input-bytes, --target and --build-dir".into(),
        );
    }
    if emit_psi.is_some() && check_only {
        return Err("--emit-psi requests a portable product and cannot take --check".into());
    }
    if emit_psi.is_some() && build_directory.is_some() {
        return Err(
            "--emit-psi saves one file for one source compilation; supply the output path directly"
                .into(),
        );
    }
    if !staged_build && !check_only && emit_psi.is_none() && !saved {
        return Err("native source compilation requires `omega build <root.omg>`".into());
    }
    Ok(Some(CompileArguments {
        staged_build,
        profile_name,
        build_arguments,
        programs,
        network,
        emit_psi,
        omit_proof_certificates,
        trusted_artifact,
        max_psi_input_bytes,
        max_psi_output_bytes,
        build_dir: build_directory,
        build_inputs,
        build_directories,
        check_only,
        floor_only,
        verify,
        compare_tests,
        psi_work_budget,
        test_selection,
        offline,
        timings,
        report_file,
        root_path,
        target_names,
        optimization_rollback,
        stage_validators,
    }))
}

#[cfg(test)]
mod tests {
    use super::{parse_arguments, parse_source};
    use crate::arguments::Arguments;
    use std::ffi::OsString;

    #[test]
    fn rollback_and_directory_mappings_are_independent_in_both_orders() {
        let mapping = ["--build-directories-readonly", ".::/grammar"];
        let rollback = ["--disable-optimization", "ControlFlowCleanup"];
        for flags in [[mapping, rollback], [rollback, mapping]] {
            let mut arguments = Arguments::new(
                flags
                    .into_iter()
                    .flatten()
                    .chain(["main.omg"])
                    .map(OsString::from),
            );
            let parsed = parse_source(&mut arguments, true).unwrap().unwrap();
            assert!(!parsed.optimization_rollback.is_empty());
            assert!(!parsed.build_directories.is_empty());
        }
    }

    #[test]
    fn repeating_build_dir_is_a_usage_error_even_for_the_same_directory() {
        for second in ["first", "second"] {
            let mut arguments = Arguments::new(
                ["--build-dir", "first", "--build-dir", second, "main.omg"]
                    .into_iter()
                    .map(OsString::from),
            );
            assert_eq!(
                parse_arguments(&mut arguments).err().as_deref(),
                Some("duplicate --build-dir")
            );
        }
    }

    #[test]
    fn floor_only_requires_check_and_rejects_duplicates() {
        let mut without_check =
            Arguments::new(["--floor-only", "main.omg"].into_iter().map(OsString::from));
        assert_eq!(
            parse_arguments(&mut without_check).err().as_deref(),
            Some("--floor-only requires --check")
        );

        let mut duplicate = Arguments::new(
            ["--check", "--floor-only", "--floor-only", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut duplicate).err().as_deref(),
            Some("duplicate --floor-only")
        );

        let mut valid = Arguments::new(
            ["--check", "--floor-only", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        let parsed = parse_arguments(&mut valid).unwrap().unwrap();
        assert!(parsed.check_only);
        assert!(parsed.floor_only);
    }

    #[test]
    fn saved_psi_compilation_rejects_build_grants() {
        let manifest = "a".repeat(64);
        for invocation in [
            vec![
                "--trusted-artifact",
                manifest.as_str(),
                "--allow",
                "Network",
                "product.psi",
            ],
            vec![
                "--trusted-artifact",
                manifest.as_str(),
                "--allow",
                "ProgramLaunch",
                "product.psi",
            ],
        ] {
            let mut arguments = Arguments::new(invocation.iter().map(OsString::from));
            let error = parse_arguments(&mut arguments).err().unwrap();
            assert!(
                error.contains("saved Psi compilation accepts"),
                "{invocation:?}: {error}"
            );
        }
    }

    #[test]
    fn removed_unspecced_compile_flags_are_rejected_as_unknown_options() {
        for flag in [
            "--no-opt",
            "--dump-psi",
            "--dump-checked",
            "--dump-psi-opt",
            "--dump-published",
            "--stats",
            "--timings-tsv",
            "--bootstrap-assumptions",
            "--interrupt-delivery-assumptions",
        ] {
            let mut arguments = Arguments::new([flag, "main.omg"].into_iter().map(OsString::from));
            let error = parse_source(&mut arguments, true)
                .err()
                .unwrap_or_else(|| panic!("expected removed flag {flag} to be rejected"));
            assert!(
                error.contains(flag),
                "expected error for {flag} to name the flag, got: {error}"
            );
        }
    }
}
