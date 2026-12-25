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
    pub(crate) compare_tests: bool,
    pub(crate) psi_work_budget: Option<std::num::NonZeroU64>,
    pub(crate) test_selection: Option<compiler::TestSelection>, // `Some` iff `--tests` or `--compare-tests` was requested.
    pub(crate) emit_psi: Option<PathBuf>, // Must end in `.psi`; mutually exclusive with `check_only` and `build_dir`.
    pub(crate) trusted_artifact: Option<String>, // 64 lowercase hex digits; only valid when `root_path` is a `.psi` file.
    pub(crate) max_psi_input_bytes: Option<u64>,
    pub(crate) max_psi_output_bytes: Option<u64>,
    pub(crate) offline: bool,
    pub(crate) timings: bool,
    pub(crate) timings_tsv: bool,
    pub(crate) stats: bool,
    pub(crate) dump_psi: bool,
    pub(crate) dump_checked: bool,
    pub(crate) dump_psi_opt: bool,
    pub(crate) dump_published: bool,
    pub(crate) report_file: Option<PathBuf>,
    pub(crate) installation_assumptions:
        Vec<installation_conditions::InstallationEnvironmentAssumption>, // Combined bootstrap and interrupt-delivery records; native builds only.
    pub(crate) root_path: PathBuf,
    pub(crate) target_names: Vec<String>, // Every --target named, in first-seen order, repeats removed; empty means host default.
    pub(crate) optimization_rollback: OptimizationRollback,
    pub(crate) stage_validators: StageValidatorRequest, // Empty unless --validator or --every-validator.
}

pub(super) const USAGE: &str = concat!(
    "usage: omega --check [--floor-only] [--verify] [<root.omg>]\n       omega build [--offline] [--timings] [--timings-tsv] [--stats] [--no-opt] [--dump-psi] [--dump-checked] [--dump-psi-opt] [--dump-published] [--report-file <path>] [--bootstrap-assumptions <review-record>] [--interrupt-delivery-assumptions <review-record>] [--build-dir <dir>] [--build-input <path>]... [--optional-build-input <path>]... [--target <name>]... [--disable-optimization <ExactName>]... [--validator <ExactName>]... [--every-validator] <root.omg>\n       ",
    "omega build --list-profiles <root.omg>\n       omega build [--profile <name>] [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]... [--allow Network] [--allow ProgramLaunch] [--tests | --compare-tests] [--psi-work-budget <positive-u64>] [--group <ExactGroup>]... [--tag <ExactTag>]... [--exclude-tag <ExactTag>]... <root.omg> [(--build-args | --) <build-arg>...]\n       omega --emit-psi <program.psi> [--max-psi-output-bytes <bytes>] [--target <name>]... <root.omg>\n       omega --trusted-artifact <manifest-id> [--max-psi-input-bytes <bytes>] [--target <name>] [--build-dir <dir>] <program.psi>\n       ",
    super::run::run_help!(synopsis),
    "\n       omega psi inspect --machine <qualified> [--target <name>] [--output <file>] <root.omg>\n       omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <new-file> | --verify-observation-profile <file>]\n       omega source parse [--] <file>\n       omega source format [--check] (--stdin | [--] <path>...)\n       omega source analyze (<root.omg> | --artifact <file>) [--target <name>] [--summary | --details | --finding <number>] [--timings] [--wire <new-file>] ...\n       omega source complexity [--compare <baseline.omg> [--measurements <file.tsv> [--baseline-binary <file> --candidate-binary <file>]]] [--helper <qualified>] [--machine <qualified>] [--target <name>] [--budget <units>] [--analysis-limit <steps>] <root.omg>\n       omega source rewrite <ExactRule>... [--target <name>] [--check] <root.omg>\n       omega packages audit --kind <local|git> <locator> [--rev <rev>]\n       omega packages audit [--project <dir>] [--target <name>]... [--details] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages update [package-or-alias...] [--to <revision>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]...\n       omega packages <install|update> --resume [--project <dir>] [--offline]\n       omega packages <install|update> --discard-review [--project <dir>] [--offline]\n       omega --version\n--tests runs registered test groups. --compare-tests also compares interpreted tests with their compiled executables.\n--group, --tag, and --exclude-tag select exact names and may be repeated in test mode.\nomega build <root.omg> evaluates the staged Build with the invocation's grants.\nNative source compilation requires omega build <root.omg>.\n--floor-only requires --check. It restricts automatic proof discharge to the required automatic floor.\n--verify requires --check. Source checking re-verifies the captured package sources under their locked pins.\n--offline disables package source network acquisition for this invocation.\nrun and psi inspect do not support --offline.\nFor omega run, --target selects the target environment for interpretation.\n",
    super::run::run_help!(work_budget),
    "\n",
    super::run::run_help!(host_packages),
    "\n--build-input and --optional-build-input select the exact root source inventory shared by Build and Product, relative to the source root.\nDirectories include their subtrees; required source files must be included explicitly.\n--bootstrap-assumptions and --interrupt-delivery-assumptions supply distinct exact-entry platform assumptions; neither proves physical truth.\n--report-file writes the produced compile report as a plain-text observation file at the named path.\n--validator runs one named stage-output check inside this compilation; repeat it for more. --every-validator runs every applicable registered validator and reports the rest as inapplicable. Default compilation runs none.\n--verbose lists every diagnostic in full. By default, long messages are shortened and each cause prints once with the number of other errors that share it.",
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
    let mut build_dir = None;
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
    let mut trusted_artifact = None;
    let mut max_psi_input_bytes = None;
    let mut max_psi_output_bytes = None;
    let mut disabled_optimizations = Vec::new();
    let mut no_opt = false;
    let mut help = false;
    let mut offline = false;
    let mut timings = false;
    let mut timings_tsv = false;
    let mut stats = false;
    let mut dump_psi = false;
    let mut dump_checked = false;
    let mut dump_psi_opt = false;
    let mut dump_published = false;
    let mut verify = false;
    let mut report_file = None;
    let mut bootstrap_assumptions = None;
    let mut delivery_assumptions = None;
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
            Some("--timings-tsv") => super::set_flag(&mut timings_tsv, "--timings-tsv")?,
            Some("--stats") => super::set_flag(&mut stats, "--stats")?,
            Some("--no-opt") => super::set_flag(&mut no_opt, "--no-opt")?,
            Some("--dump-psi") => super::set_flag(&mut dump_psi, "--dump-psi")?,
            Some("--dump-checked") => super::set_flag(&mut dump_checked, "--dump-checked")?,
            Some("--dump-psi-opt") => super::set_flag(&mut dump_psi_opt, "--dump-psi-opt")?,
            Some("--dump-published") => super::set_flag(&mut dump_published, "--dump-published")?,
            Some(
                option_name @ ("--bootstrap-assumptions" | "--interrupt-delivery-assumptions"),
            ) => {
                let delivery = option_name == "--interrupt-delivery-assumptions";
                let destination = if delivery {
                    &mut delivery_assumptions
                } else {
                    &mut bootstrap_assumptions
                };
                if destination.is_some() {
                    return Err(format!("duplicate {option_name}"));
                }
                let path = option_value(arguments)
                    .map(PathBuf::from)
                    .ok_or("installation assumption option requires a review record path")?;
                let metadata = std::fs::metadata(&path).map_err(|error| {
                    format!(
                        "cannot inspect installation assumption record {}: {error}",
                        path.display()
                    )
                })?;
                // Bound the review record read to 1 MiB before allocating so a
                // mispointed large file fails fast during CLI parsing.
                if metadata.len() > 1024 * 1024 {
                    return Err("installation assumption record exceeds 1 MiB".into());
                }
                let bytes = std::fs::read(&path).map_err(|error| {
                    format!(
                        "cannot read installation assumption record {}: {error}",
                        path.display()
                    )
                })?;
                let rows = installation_conditions::decode_installation_assumptions(&bytes)?;
                if rows
                    .iter()
                    .any(|row| row.interrupt_delivery().is_some() != delivery)
                {
                    return Err(format!(
                        "{option_name} contains another kind of environment condition"
                    ));
                }
                *destination = Some(rows);
            }
            Some("--emit-psi") => {
                super::set_once(&mut emit_psi, "--emit-psi", || {
                    let path = PathBuf::from(super::take_value(arguments, "--emit-psi")?);
                    if !path
                        .extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"))
                    {
                        return Err("--emit-psi requires a .psi output file".into());
                    }
                    Ok(path)
                })?;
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
                super::set_once(&mut build_dir, "--build-dir", || {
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
    if no_opt && !disabled_optimizations.is_empty() {
        return Err("--no-opt cannot be combined with --disable-optimization".into());
    }
    let optimization_rollback = if no_opt && emit_psi.is_some() {
        OptimizationRollback::disable_all_psi()
    } else if no_opt {
        OptimizationRollback::disable_all()
    } else {
        OptimizationRollback::from_exact_names(disabled_optimizations.iter().map(String::as_str))
            .map_err(|error| error.to_string())?
    };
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
    if check_only && (bootstrap_assumptions.is_some() || delivery_assumptions.is_some()) {
        return Err("installation assumptions apply only to native compilation".into());
    }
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
        .is_some_and(|ext| ext.eq_ignore_ascii_case("psi"));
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
            || timings_tsv
            || stats
            || dump_psi
            || dump_checked
            || dump_psi_opt
            || dump_published
            || report_file.is_some()
            || build_inputs.is_some()
            || !build_directories.is_empty()
            || !stage_validators.is_empty()
            || !optimization_rollback.is_empty()
            || bootstrap_assumptions.is_some()
            || delivery_assumptions.is_some()
            || programs.allow
            || network.is_granted())
    {
        return Err(
            "saved Psi compilation accepts --trusted-artifact, --max-psi-input-bytes, --target and --build-dir".into(),
        );
    }
    if emit_psi.is_some()
        && (check_only || bootstrap_assumptions.is_some() || delivery_assumptions.is_some())
    {
        return Err("--emit-psi requests a portable product and cannot take native installation assumptions or --check".into());
    }
    if emit_psi.is_some() && build_dir.is_some() {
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
        trusted_artifact,
        max_psi_input_bytes,
        max_psi_output_bytes,
        build_dir,
        build_inputs,
        build_directories,
        check_only,
        floor_only,
        compare_tests,
        psi_work_budget,
        test_selection,
        offline,
        timings,
        timings_tsv,
        stats,
        dump_psi,
        dump_checked,
        dump_psi_opt,
        dump_published,
        report_file,
        installation_assumptions: bootstrap_assumptions
            .unwrap_or_default()
            .into_iter()
            .chain(delivery_assumptions.unwrap_or_default())
            .collect(),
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
    fn timings_tsv_parses_rejects_duplicates_and_rejects_saved_psi() {
        let mut valid = Arguments::new(
            ["--check", "--timings-tsv", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        let parsed = parse_arguments(&mut valid).unwrap().unwrap();
        assert!(parsed.timings_tsv);
        assert!(!parsed.timings);

        let mut duplicate = Arguments::new(
            ["--timings-tsv", "--timings-tsv", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut duplicate).err().as_deref(),
            Some("duplicate --timings-tsv")
        );

        let manifest = "a".repeat(64);
        let mut saved = Arguments::new(
            [
                "--trusted-artifact",
                manifest.as_str(),
                "--timings-tsv",
                "product.psi",
            ]
            .into_iter()
            .map(OsString::from),
        );
        assert!(
            parse_arguments(&mut saved)
                .err()
                .unwrap()
                .contains("saved Psi compilation accepts")
        );
    }

    #[test]
    fn stats_and_no_opt_parse_reject_duplicates_conflicts_and_saved_psi() {
        let mut valid = Arguments::new(
            ["--stats", "--no-opt", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        let parsed = parse_source(&mut valid, true).unwrap().unwrap();
        assert!(parsed.stats);
        assert!(!parsed.timings);
        assert!(!parsed.optimization_rollback.is_empty());

        let mut check = Arguments::new(
            ["--check", "--stats", "--no-opt", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut check).err().as_deref(),
            Some("--check does not accept optimization rollback")
        );

        let mut dup_stats = Arguments::new(
            ["--stats", "--stats", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut dup_stats).err().as_deref(),
            Some("duplicate --stats")
        );

        let mut dup_no_opt = Arguments::new(
            ["--no-opt", "--no-opt", "main.omg"]
                .into_iter()
                .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut dup_no_opt).err().as_deref(),
            Some("duplicate --no-opt")
        );

        let mut conflict = Arguments::new(
            [
                "--no-opt",
                "--disable-optimization",
                "ControlFlowCleanup",
                "main.omg",
            ]
            .into_iter()
            .map(OsString::from),
        );
        assert_eq!(
            parse_arguments(&mut conflict).err().as_deref(),
            Some("--no-opt cannot be combined with --disable-optimization")
        );

        let manifest = "a".repeat(64);
        for flag in ["--stats", "--no-opt"] {
            let mut saved = Arguments::new(
                ["--trusted-artifact", manifest.as_str(), flag, "product.psi"]
                    .into_iter()
                    .map(OsString::from),
            );
            assert!(
                parse_arguments(&mut saved)
                    .err()
                    .unwrap()
                    .contains("saved Psi compilation accepts"),
                "expected saved .psi rejection for {flag}"
            );
        }
    }

    #[test]
    fn dump_flags_parse_reject_duplicates_and_saved_psi() {
        let mut valid = Arguments::new(
            [
                "--check",
                "--dump-psi",
                "--dump-checked",
                "--dump-psi-opt",
                "--dump-published",
                "main.omg",
            ]
            .into_iter()
            .map(OsString::from),
        );
        let parsed = parse_arguments(&mut valid).unwrap().unwrap();
        assert!(parsed.dump_psi);
        assert!(parsed.dump_checked);
        assert!(parsed.dump_psi_opt);
        assert!(parsed.dump_published);

        for flag in [
            "--dump-psi",
            "--dump-checked",
            "--dump-psi-opt",
            "--dump-published",
        ] {
            let mut duplicate =
                Arguments::new([flag, flag, "main.omg"].into_iter().map(OsString::from));
            assert_eq!(
                parse_arguments(&mut duplicate).err().as_deref(),
                Some(format!("duplicate {flag}").as_str())
            );

            let manifest = "a".repeat(64);
            let mut saved = Arguments::new(
                ["--trusted-artifact", manifest.as_str(), flag, "product.psi"]
                    .into_iter()
                    .map(OsString::from),
            );
            assert!(
                parse_arguments(&mut saved)
                    .err()
                    .unwrap()
                    .contains("saved Psi compilation accepts"),
                "expected saved .psi rejection for {flag}"
            );
        }
    }
}
