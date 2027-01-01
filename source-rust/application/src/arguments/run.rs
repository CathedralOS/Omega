// Support submodule for `arguments`: parses `omega run` inputs, runtime directory/program grants, and observation output options.

pub(crate) struct RunArguments {
    pub(crate) build_directories: platform_custody::directory_mappings::DirectoryMappings, // Mapped only into root Build evaluation; refused for saved `.psi`.
    pub(crate) run_directories: platform_custody::directory_mappings::DirectoryMappings, // Mapped into runtime Product execution; empty falls back to cwd at `/`.
    pub(crate) run_allow_program_launch: bool, // Runtime-only `ProgramLaunch` ceiling, never exposed to `build.omg`.
    pub(crate) run_allow_compiler_invocation: bool, // Runtime-only `CompilerInvocation` ceiling, never exposed to `build.omg`.
    pub(crate) run_allow_provider_loader: bool, // Runtime-only `ProviderLoader` ceiling, never exposed to `build.omg`.
    pub(crate) profile_name: Option<String>,
    pub(crate) build_arguments: Vec<String>, // Forwarded to root Build between `--build-args` and `--`.
    pub(crate) guest_arguments: Vec<String>, // Forwarded verbatim to the guest program after `--`.
    pub(crate) build_inputs: Option<package_compilation::BuildSourceCaptureRequest>,
    pub(crate) psi_work_budget: Option<std::num::NonZeroU64>,
    pub(crate) test_selection: Option<compiler::TestSelection>, // `Some` iff `--tests` was passed.
    pub(crate) target_name: Option<String>,
    pub(crate) trusted_artifact: Option<String>, // 64-hex-digit digest; only valid for saved `.psi`.
    pub(crate) max_psi_input_bytes: Option<u64>, // Pre-decode byte cap; only valid for saved `.psi`.
    pub(crate) main_path: std::path::PathBuf,
}

macro_rules! run_help {
    (synopsis) => {
        "omega run [--profile <name>] [--tests [--group <ExactGroup>]... [--tag <ExactTag>]... [--exclude-tag <ExactTag>]...] [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]... [--run-directories-readonly <host::/guest>]... [--run-directories-readwrite <host::/guest>]... [--run-allow ProgramLaunch|CompilerInvocation|ProviderLoader]... [--psi-work-budget <positive-u64>] [--build-input <path>]... [--optional-build-input <path>]... [--target <name>] [--trusted-artifact <manifest-id>] [--max-psi-input-bytes <bytes>] <root.omg|program.psi> [--build-args <build-arg>...] [-- <guest-arg>...]"
    };
    (host_packages) => {
        "For saved Psi, OMEGA_HOST_PACKAGE_LOCK selects an absolute path to the host's reviewed omega.lock. Set OMEGA_HOST_PACKAGE_LOCK_BLAKE3 to its approved BLAKE3 digest."
    };
    (work_budget) => {
        "--psi-work-budget sets the work limit for interpreted execution. In test mode the limit applies to each Psi test."
    };
}
pub(super) use run_help;

pub(super) const USAGE: &str = concat!(
    "usage: ",
    run_help!(synopsis),
    "\n",
    run_help!(work_budget),
    "\n",
    run_help!(host_packages),
    "\nomega run lowers Omega source to Psi and interprets it, or interprets a saved Psi program. Both forms mount the working directory read/write at / unless --run-directories-* mappings replace it, with no host filesystem fallback or native provider. Without --trusted-artifact, saved Psi also runs under contained resource, output and wait limits.\n--run-allow ProgramLaunch grants program launch from mapped Product directories exclusively to the runtime Product, never to build.omg.\n--run-allow CompilerInvocation grants explicit offline `{omega}/compiler/compiler.omg` invocation exclusively to the runtime Product, never to build.omg.\n--run-allow ProviderLoader grants verified `{omega}/language/core/types/provider.omg` runtime provider loading exclusively to the runtime Product, never to build.omg.\nOn source runs, --build-args forwards arguments to the root Build up to `--`. Arguments after `--` are passed to the guest program's command line.\n--target selects the target environment for interpretation.",
);

pub(super) fn parse_arguments(
    arguments: &mut super::Arguments,
) -> Result<Option<RunArguments>, String> {
    let mut build_inputs = Vec::new();
    let mut build_directories = Default::default();
    let mut run_directories = Default::default();
    let mut run_programs = super::build_grants::RunProgramGrantArguments::default();
    let mut profile_name = None;
    let mut build_arguments = None;
    let mut guest_arguments = Vec::new();
    let mut psi_work_budget = None;
    let mut help = false;
    let mut run_tests = false;
    let mut test_selection = compiler::TestSelection::default();
    let mut target_name = None;
    let mut main_path = None;
    let mut trusted_artifact = None;
    let mut max_psi_input_bytes = None;
    while let Some(argument) = arguments.next_argument() {
        // `--build-args` forwards literal tokens to the Build up to `--` (which
        // is pushed back so the next iteration enters the guest-argument branch).
        if argument == "--build-args" {
            if main_path.is_none() {
                return Err("--build-args must follow the Build source path".into());
            }
            build_arguments = Some(arguments.take_section("Build", "--build-args", true)?);
            continue;
        }
        if argument == "--" {
            guest_arguments = arguments.take_section("guest", "--", false)?;
            break;
        }
        if run_programs.take(&argument, arguments)? {
            continue;
        }
        match argument.to_str() {
            Some("--profile") => super::take_profile(arguments, &mut profile_name)?,
            Some(flag @ ("--build-directories-readonly" | "--build-directories-readwrite")) => {
                super::parse_directory(arguments, flag, &mut build_directories)?;
            }
            Some(flag @ ("--run-directories-readonly" | "--run-directories-readwrite")) => {
                super::parse_directory(arguments, flag, &mut run_directories)?;
            }
            Some(flag @ ("--build-input" | "--optional-build-input")) => {
                build_inputs.push(super::parse_build_input(arguments, flag)?);
            }
            Some(flag @ "--help") => super::set_flag(&mut help, flag)?,
            Some("--offline") => return Err("omega run does not support --offline".into()),
            Some("--tests") => super::set_flag(&mut run_tests, "--tests")?,
            Some(flag @ ("--group" | "--tag" | "--exclude-tag")) => {
                super::test_selection::push(&mut test_selection, flag, arguments)?;
            }
            Some("--psi-work-budget") => {
                super::parse_psi_work_budget(arguments, &mut psi_work_budget)?
            }
            Some("--max-psi-input-bytes") => super::parse_byte_limit(
                arguments,
                "--max-psi-input-bytes",
                &mut max_psi_input_bytes,
            )?,
            Some("--trusted-artifact") => {
                super::parse_trusted_artifact(arguments, &mut trusted_artifact)?
            }
            Some("--target") => super::set_once(&mut target_name, "--target", || {
                let name = arguments.next_value().ok_or("--target requires a name")?;
                if name == "--offline" {
                    return Err("omega run does not support --offline".into());
                }
                let name = name
                    .into_string()
                    .map_err(|_| "--target requires a UTF-8 target name")?;
                if name.is_empty() || name.starts_with('-') {
                    return Err("--target requires a name, not an option or empty argument".into());
                }
                Ok(name)
            })?,
            _ => super::positional(argument, &mut main_path, |path| {
                Ok(std::path::PathBuf::from(path))
            })?,
        }
    }
    if help {
        return Ok(None);
    }
    let (run_allow_program_launch, run_allow_compiler_invocation, run_allow_provider_loader) =
        run_programs.finish();
    let main_path = main_path.ok_or_else(|| "missing root Omega source path".to_owned())?;
    let build_inputs = if build_inputs.is_empty() {
        None
    } else {
        Some(package_compilation::BuildSourceCaptureRequest::new(
            build_inputs,
        )?)
    };
    let saved = main_path
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"));
    if saved && profile_name.is_some() {
        return Err("--profile requires a source Build".into());
    }
    if saved && build_arguments.is_some() {
        return Err("--build-args requires a source Build".into());
    }
    if run_tests && saved {
        return Err("--tests requires Omega source".into());
    }
    let test_selection = super::test_selection::finish(test_selection, run_tests, "--tests")?;
    if !build_directories.is_empty() && saved {
        return Err("Build directory mappings require a source Build".into());
    }
    if build_inputs.is_some() && saved {
        return Err("Build source inputs require a source Build".into());
    }
    if trusted_artifact.is_some() && !saved {
        return Err("--trusted-artifact applies to a saved .psi program".into());
    }
    if max_psi_input_bytes.is_some() && !saved {
        return Err("--max-psi-input-bytes applies to a saved .psi program".into());
    }
    Ok(Some(RunArguments {
        trusted_artifact,
        max_psi_input_bytes,
        build_inputs,
        build_directories,
        run_directories,
        run_allow_program_launch,
        run_allow_compiler_invocation,
        run_allow_provider_loader,
        profile_name,
        build_arguments: build_arguments.unwrap_or_default(),
        guest_arguments,
        psi_work_budget,
        test_selection,
        target_name,
        main_path,
    }))
}

#[cfg(test)]
mod tests {
    use super::parse_arguments;
    use crate::arguments::Arguments;

    fn parse(arguments: &[&str]) -> Result<super::RunArguments, String> {
        parse_arguments(&mut Arguments::new(
            arguments.iter().map(std::ffi::OsString::from),
        ))?
        .ok_or_else(|| "unexpected --help".to_owned())
    }

    #[test]
    fn guest_arguments_preserve_spaces_empty_strings_and_unicode() {
        for root in ["editor.omg", "editor.psi"] {
            let parsed = parse(&[root, "--", "notes draft.txt", "", "😀"]).unwrap();
            assert_eq!(parsed.guest_arguments, ["notes draft.txt", "", "😀"]);
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn invalid_guest_encoding_reports_the_forwarded_index() {
        use std::ffi::OsString;
        #[cfg(unix)]
        let invalid = <OsString as std::os::unix::ffi::OsStringExt>::from_vec(vec![0xff]);
        #[cfg(windows)]
        let invalid = <OsString as std::os::windows::ffi::OsStringExt>::from_wide(&[0xd800]);
        let tokens = ["editor.omg", "--", ""].map(OsString::from);
        let mut arguments = Arguments::new(tokens.into_iter().chain([invalid]));
        assert_eq!(
            parse_arguments(&mut arguments).err().as_deref(),
            Some("guest argument 1 after `--` must be UTF-8")
        );
    }

    #[test]
    fn every_execution_route_retains_the_same_caller_source_inventory() {
        use package_compilation::BuildSourceCaptureObligation::{Optional, Required};
        let arguments = [
            "--build-input",
            "main.omg",
            "--build-input",
            "build.omg",
            "--optional-build-input",
            "settings.txt",
            "main.omg",
        ];
        let parsed = parse(&arguments).unwrap();
        let captured = parsed.build_inputs.unwrap();
        assert_eq!(
            captured.entries().collect::<Vec<_>>(),
            [
                (b"build.omg".as_slice(), Required),
                (b"main.omg".as_slice(), Required),
                (b"settings.txt".as_slice(), Optional),
            ]
        );
    }

    #[test]
    fn run_source_inventory_refuses_missing_duplicate_or_noncanonical_entries() {
        for arguments in [
            vec!["main.omg", "--build-input"],
            vec!["--build-input", "../private.omg", "main.omg"],
            vec![
                "--build-input",
                "main.omg",
                "--build-input",
                "main.omg",
                "main.omg",
            ],
            vec![
                "--build-input",
                "src",
                "--build-input",
                "src/main.omg",
                "main.omg",
            ],
        ] {
            assert!(parse(&arguments).is_err(), "{arguments:?}");
        }
    }

    #[test]
    fn removed_run_flags_are_rejected_as_unknown_options() {
        for flag in ["--keep", "--input", "--inputs", "--outputs"] {
            let error = parse(&[flag, "main.omg"])
                .err()
                .unwrap_or_else(|| panic!("expected removed flag {flag} to reject"));
            assert!(
                error.contains(flag),
                "expected error for {flag} to name the flag, got: {error}"
            );
        }
    }

    #[test]
    fn psi_work_budget_is_optional() {
        let arguments = parse(&["--psi-work-budget", "100000000", "main.omg"])
            .expect("positive host reference allowance parses");
        assert_eq!(
            arguments.psi_work_budget.map(std::num::NonZeroU64::get),
            Some(100_000_000)
        );
        assert!(
            parse(&["main.omg"])
                .expect("default allowance parses")
                .psi_work_budget
                .is_none()
        );
    }

    #[test]
    fn psi_work_budget_rejects_invalid_or_repeated_values() {
        for value in ["0", "-1", "many", "18446744073709551616"] {
            assert!(parse(&["--psi-work-budget", value, "main.omg"]).is_err());
        }
        assert!(
            parse(&[
                "--psi-work-budget",
                "1",
                "--psi-work-budget",
                "2",
                "main.omg"
            ])
            .is_err()
        );
    }

    #[test]
    fn saved_psi_run_rejects_build_source_inputs() {
        for flag in ["--build-input", "--optional-build-input"] {
            let error = parse(&[flag, "main.omg", "product.psi"]).err().unwrap();
            assert_eq!(error, "Build source inputs require a source Build");
        }
    }

    #[test]
    fn runtime_program_launch_flags_accept_ceiling_and_reject_removed_micro_flags() {
        for (flags, diagnostic) in [
            (
                &["--run-allow", "Network", "main.omg"][..],
                "unsupported runtime Product service",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-allow",
                    "ProgramLaunch",
                    "main.omg",
                ],
                "duplicate",
            ),
            (
                &["--run-program", "/tools/probe", "./probe", "main.omg"],
                "unrecognized option",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program",
                    "/tools/probe",
                    "./probe",
                    "main.omg",
                ],
                "unrecognized option",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program-read",
                    "in.txt",
                    "main.omg",
                ],
                "unrecognized option",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program-write",
                    "out.txt",
                    "main.omg",
                ],
                "unrecognized option",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program-timeout",
                    "5000",
                    "main.omg",
                ],
                "unrecognized option",
            ),
            (
                &[
                    "--run-allow",
                    "ProgramLaunch",
                    "--run-program-artifact-store",
                    "/tmp/store",
                    "main.omg",
                ],
                "unrecognized option",
            ),
        ] {
            let error = parse(flags).err().expect("invalid flags must reject");
            assert!(
                error.contains(diagnostic),
                "{flags:?}: expected `{diagnostic}` in `{error}`"
            );
        }

        let parsed = parse(&[
            "--run-allow",
            "ProgramLaunch",
            "main.omg",
            "--",
            "run",
            "--only",
            "fib",
            "--verbose",
            "-h",
        ])
        .unwrap();
        assert!(parsed.run_allow_program_launch);
        assert_eq!(
            parsed.guest_arguments,
            vec!["run", "--only", "fib", "--verbose", "-h"]
        );

        let saved = parse(&["--run-allow", "ProgramLaunch", "app.psi", "--", "diff"]).unwrap();
        assert!(saved.run_allow_program_launch);
        assert_eq!(saved.guest_arguments, vec!["diff"]);
    }
}
