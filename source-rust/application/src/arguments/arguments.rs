// Command-line parser for the `omega` binary.
//
// We parse the entire invocation into an `Invocation` value before any compiler
// or package work starts. After any global flags, the first argument selects
// the command surface (`packages`, `psi`, `source`, `build`, `run`, `--help`, or
// `--version`). Any other first token goes back on the argument list for
// `compile::parse_arguments`, which accepts explicit check, Psi emission, and
// saved artifact requests. Source publication requires the `build` command.
//
// Every subcommand parser in `compile`, `run`, `inspect`, `packages`, and
// `audit` returns `Result<Option<T>, String>`:
// - `Ok(Some(request))` for a complete, validated request.
// - `Ok(None)` when the parser recognizes `--help` as an option.
// - `Err(reason)` with the specific problem; `finish_subcommand` appends that
//   subcommand's `USAGE` string so the caller gets both the exact mistake and
//   the synopsis.
//
// A path read by `option_value` can start with a single dash. `take_value` and
// its UTF-8 adapter `take_text` reject any leading dash. All three reject a
// long option in the value position, so `--target --help` reports the missing
// path.

// Why `USAGE_ERROR_EXIT` is 64:
//
// Exit codes 0 through 3 are reserved by the compiler request contract
// (`wiki/spec/build/compiler_request.md`), where 0 is `Complete`, 1 is
// `Reject`, 2 is `Incomplete` (a proof search that hit a resource bound
// without refuting the program), and 3 is `InternalFailure` (the compiler
// caught a defect in itself). If argument errors exited with 1 through 3, a
// mistyped flag in a test harness or build script would be indistinguishable
// from a compiler verdict. We use BSD `EX_USAGE` (64) so CLI usage mistakes
// stay disjoint from compiler verdicts.

pub(crate) mod analyze;
pub(crate) mod audit;
mod build_grants;
pub(crate) mod chi;
pub(crate) mod compile;
pub(crate) mod inspect;
pub(crate) mod packages;
#[cfg(test)]
mod profile_tests;
pub(crate) mod run;
pub(crate) mod source;
mod test_selection;

pub(crate) use audit::SourceArguments;
pub(crate) use compile::CompileArguments;
pub(crate) use inspect::InspectTerminalArguments;
pub(crate) use run::RunArguments;

use crate::diagnostic_output::DiagnosticOutput;
use package_compilation::BuildSourceCaptureObligation;
use package_manager::operations::PackageInspectionOptions;
use package_manager::{PackageCommand, PackageCommandKind, PackageCommandOptions};
use std::collections::VecDeque;
use std::ffi::OsString;

pub(crate) const USAGE_ERROR_EXIT: u8 = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RewriteSourceArguments {
    pub query: compiler::SourceRewriteQuery,
    pub root_path: std::path::PathBuf,
    pub target_name: Option<String>,
    pub check: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum FormatInput {
    Paths(Vec<std::path::PathBuf>),
    StandardInput,
}

pub(crate) enum Invocation {
    ListProfiles(std::path::PathBuf),
    Compile(CompileArguments),
    Chi(chi::ChiArguments),
    Run(RunArguments),
    ParseSource(std::path::PathBuf),
    FormatSource {
        input: FormatInput,
        check: bool,
    },
    Analyze(analyze::Request),
    Complexity(source::ComplexityArguments),
    RewriteSource(RewriteSourceArguments),
    InspectTerminal(InspectTerminalArguments),
    Package {
        command: PackageCommand,
        options: PackageCommandOptions,
        accept_all: bool,
    },
    AuditSource(SourceArguments),
    AuditPackages(PackageInspectionOptions),
    Help(&'static str),
    RewriteHelp,
    Version,
}

#[derive(Debug)]
pub(crate) struct UsageError {
    pub message: String,
    pub exit: u8, // Normally USAGE_ERROR_EXIT (64); some `source` subcommands use 2.
}

impl From<String> for UsageError {
    fn from(message: String) -> Self {
        Self {
            message,
            exit: USAGE_ERROR_EXIT,
        }
    }
}

struct Arguments {
    remaining: VecDeque<OsString>, // Unconsumed CLI tokens; front is pushed back on fallback dispatch or `--`.
    verbose: bool, // Captured globally whenever `--verbose` appears outside option values or forwarded sections.
}

impl Arguments {
    fn new(tokens: impl Iterator<Item = OsString>) -> Self {
        Self {
            remaining: tokens.collect(),
            verbose: false,
        }
    }

    // The command owns the next token when it asks for an option's value.
    // Only recognize global flags while looking for another argument.
    fn next_argument(&mut self) -> Option<OsString> {
        while let Some(argument) = self.next_value() {
            if argument != "--verbose" {
                return Some(argument);
            }
            self.verbose = true;
        }
        None
    }

    // Once inside a forwarded section even global flags are literal data.
    fn take_section(
        &mut self,
        recipient: &str,
        separator: &str,
        stop_at_guest: bool,
    ) -> Result<Vec<String>, String> {
        let mut section_arguments = Vec::new();
        while let Some(argument) = self.next_value() {
            if stop_at_guest && argument == "--" {
                self.remaining.push_front(argument);
                break;
            }
            let index = section_arguments.len();
            let invalid =
                |reason| format!("{recipient} argument {index} after `{separator}` {reason}");
            let argument_text = argument
                .into_string()
                .map_err(|_| invalid("must be UTF-8"))?;
            if argument_text.contains('\0') {
                return Err(invalid("cannot contain NUL"));
            }
            section_arguments.push(argument_text);
        }
        Ok(section_arguments)
    }

    fn next_value(&mut self) -> Option<OsString> {
        self.remaining.pop_front()
    }
}

pub(crate) fn parse(
    tokens: impl Iterator<Item = OsString>,
) -> Result<(Invocation, DiagnosticOutput), UsageError> {
    let mut arguments = Arguments::new(tokens);
    let command = parse_command(&mut arguments)?;
    Ok((
        command,
        DiagnosticOutput {
            verbose: arguments.verbose,
        },
    ))
}

fn parse_command(arguments: &mut Arguments) -> Result<Invocation, UsageError> {
    let first_argument = arguments.next_argument();
    match first_argument.as_deref().and_then(std::ffi::OsStr::to_str) {
        Some("packages") => parse_packages_subsystem(arguments),
        Some("psi") => parse_psi_subsystem(arguments),
        Some("chi") => finish_subcommand(chi::parse_arguments(arguments), chi::USAGE, Invocation::Chi),
        Some("source") => return source::parse(arguments),
        Some("build") => {
            let build_argument = arguments.next_argument();
            if build_argument.as_deref().is_some_and(|flag| flag == "--list-profiles") {
                let path = take_value(arguments, "--list-profiles")?;
                if arguments.next_argument().is_some() {
                    return Err("usage: omega build --list-profiles <root.omg>".to_owned().into());
                }
                return Ok(Invocation::ListProfiles(path.into()));
            }
            if let Some(token) = build_argument {
                arguments.remaining.push_front(token);
            }
            finish_subcommand(
                compile::parse_source(arguments, true).and_then(|request| {
                    if let Some(arguments) = request.as_ref() {
                        if arguments.check_only {
                            return Err(
                                "use omega --check to check source without building an artifact"
                                    .into(),
                            );
                        }
                        if arguments
                            .root_path
                            .extension()
                            .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
                        {
                            return Err(
                                "omega build requires an Omega source Build; compile a saved .psi program with omega --trusted-artifact <manifest-id> <program.psi>".into(),
                            );
                        }
                    }
                    Ok(request)
                }),
                compile::USAGE,
                Invocation::Compile,
            )
        }
        Some("run") => {
            finish_subcommand(run::parse_arguments(arguments), run::USAGE, Invocation::Run)
        }
        Some("--help") => Ok(Invocation::Help(compile::USAGE)),
        Some("--version") => {
            if arguments.next_argument().is_some() {
                return Err("omega --version takes no arguments".to_owned().into());
            }
            Ok(Invocation::Version)
        }
        _ => {
            if let Some(first_argument) = first_argument {
                arguments.remaining.push_front(first_argument);
            }
            finish_subcommand(
                compile::parse_arguments(arguments),
                compile::USAGE,
                Invocation::Compile,
            )
        }
    }
    .map_err(UsageError::from)
}

fn parse_psi_work_budget(
    arguments: &mut Arguments,
    slot: &mut Option<std::num::NonZeroU64>,
) -> Result<(), String> {
    set_once(slot, "--psi-work-budget", || {
        option_value(arguments)
            .and_then(|value| value.to_str()?.parse().ok())
            .ok_or_else(|| "--psi-work-budget requires a positive u64".into())
    })
}

fn parse_byte_limit(
    arguments: &mut Arguments,
    flag: &str,
    slot: &mut Option<u64>,
) -> Result<(), String> {
    set_once(slot, flag, || {
        let value = take_text(arguments, flag)?;
        value
            .parse::<u64>()
            .map_err(|_| format!("{flag} requires a nonnegative integer byte count"))
    })
}

fn parse_trusted_artifact(
    arguments: &mut Arguments,
    slot: &mut Option<String>,
) -> Result<(), String> {
    set_once(slot, "--trusted-artifact", || {
        let mut digest = take_text(arguments, "--trusted-artifact")?;
        if digest.len() != 64 || !digest.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(
                "--trusted-artifact requires the 64 hexadecimal digits issued by the trusted producer"
                    .into(),
            );
        }
        digest.make_ascii_lowercase();
        Ok(digest)
    })
}

fn finish_subcommand<T>(
    parsed: Result<Option<T>, String>,
    usage: &'static str,
    build: impl FnOnce(T) -> Invocation,
) -> Result<Invocation, String> {
    match parsed {
        Ok(Some(arguments)) => Ok(build(arguments)),
        Ok(None) => Ok(Invocation::Help(usage)),
        Err(error) => Err(format!("{error}\n{usage}")),
    }
}

fn parse_package(
    kind: PackageCommandKind,
    arguments: &mut Arguments,
) -> Result<Invocation, String> {
    let usage = packages::usage(&kind);
    finish_subcommand(
        packages::parse_arguments(kind, arguments),
        usage,
        |(command, options, accept_all)| Invocation::Package {
            command,
            options,
            accept_all,
        },
    )
}

fn parse_packages_subsystem(arguments: &mut Arguments) -> Result<Invocation, String> {
    let Some(action) = arguments.next_argument() else {
        return Ok(Invocation::Help(packages::GUIDE));
    };
    match action.to_str() {
        Some("help") => packages::guide(arguments).map(Invocation::Help),
        Some("install") => parse_package(PackageCommandKind::Install, arguments),
        Some("update") => parse_package(PackageCommandKind::Update, arguments),
        Some("audit") => {
            finish_subcommand(
                audit::parse(arguments),
                audit::USAGE,
                |request| match request {
                    audit::ParsedAudit::Locator(arguments) => Invocation::AuditSource(arguments),
                    audit::ParsedAudit::Project(options) => Invocation::AuditPackages(options),
                },
            )
        }
        Some("--help") => Ok(Invocation::Help(packages::USAGE)),
        _ => {
            let name = action.to_string_lossy();
            Err(format!(
                "unknown packages command `{name}`\n{}",
                packages::USAGE
            ))
        }
    }
}

fn parse_psi_subsystem(arguments: &mut Arguments) -> Result<Invocation, String> {
    let action = arguments.next_argument();
    match action.as_deref().and_then(std::ffi::OsStr::to_str) {
        Some("inspect") => finish_subcommand(
            inspect::parse_arguments(arguments),
            inspect::USAGE,
            Invocation::InspectTerminal,
        ),
        Some("--help") => Ok(Invocation::Help(inspect::USAGE)),
        _ => match action {
            None => Err(format!("missing psi command\n{}", inspect::USAGE)),
            Some(action) => Err(format!(
                "unknown psi command `{}`\n{}",
                action.to_string_lossy(),
                inspect::USAGE
            )),
        },
    }
}

/// Stores the value of an option that may appear once. A repeat is refused
/// before its value is read.
fn set_once<T>(
    slot: &mut Option<T>,
    flag: &str,
    value: impl FnOnce() -> Result<T, String>,
) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("duplicate {flag}"));
    }
    *slot = Some(value()?);
    Ok(())
}

fn unrecognized_option(argument: &str) -> String {
    format!("unrecognized option `{argument}`")
}

/// Stores a command's one positional argument, refusing an unrecognized
/// option or a second positional argument.
fn positional<T>(
    argument: OsString,
    slot: &mut Option<T>,
    value: impl FnOnce(OsString) -> Result<T, String>,
) -> Result<(), String> {
    if argument.as_encoded_bytes().starts_with(b"-") {
        return Err(unrecognized_option(&argument.to_string_lossy()));
    }
    if slot.is_some() {
        return Err(format!(
            "unexpected extra argument `{}`",
            argument.to_string_lossy()
        ));
    }
    *slot = Some(value(argument)?);
    Ok(())
}

fn set_flag(value: &mut bool, flag: &str) -> Result<(), String> {
    if *value {
        return Err(format!("duplicate {flag}"));
    }
    *value = true;
    Ok(())
}

// Every `--target` list is one exact target request: a set the spec normalizes
// to canonical order with repeats removed
// (`wiki/spec/build/configuration.md#exact-target-requests`). `ExplicitTargetSet`
// owns that rule; no list means the command's default selection.
fn explicit_targets(names: &[String]) -> Result<Vec<target::TargetProfile>, String> {
    if names.is_empty() {
        return Ok(Vec::new());
    }
    target::ExplicitTargetSet::from_caller_names(names)
        .map(|targets| targets.profiles().to_vec())
        .map_err(|diagnostics| {
            use std::fmt::Write as _;
            let mut text = String::new();
            for (index, diagnostic) in diagnostics.iter().enumerate() {
                if index > 0 {
                    text.push('\n');
                }
                let _ = write!(text, "{diagnostic}");
            }
            text
        })
}

fn option_value(arguments: &mut Arguments) -> Option<OsString> {
    arguments
        .next_value()
        .filter(|value| !value.is_empty() && !value.as_encoded_bytes().starts_with(b"--"))
}

fn take_value(arguments: &mut Arguments, flag: &str) -> Result<OsString, String> {
    let value = arguments
        .next_value()
        .ok_or_else(|| format!("{flag} requires a value"))?;
    if value.is_empty() || value.as_encoded_bytes().starts_with(b"-") {
        return Err(format!("{flag} requires a nonempty value, not an option"));
    }
    Ok(value)
}

fn take_text(arguments: &mut Arguments, flag: &str) -> Result<String, String> {
    take_value(arguments, flag)?
        .into_string()
        .map_err(|_| format!("{flag} requires a UTF-8 value"))
}

fn parse_directory(
    arguments: &mut Arguments,
    flag: &str,
    directories: &mut platform_custody::directory_mappings::DirectoryMappings,
) -> Result<(), String> {
    use platform_custody::directory_mappings::DirectoryAccess;
    let access = match flag {
        "--build-directories-readonly" | "--run-directories-readonly" => DirectoryAccess::ReadOnly,
        "--build-directories-readwrite" | "--run-directories-readwrite" => {
            DirectoryAccess::ReadWrite
        }
        _ => return Err(format!("unknown directory mapping {flag}")),
    };
    let mapping = option_value(arguments)
        .ok_or_else(|| format!("{flag} needs host-directory::/guest-directory"))?;
    // Search from the right so Windows drive prefixes like `C:\dir::/guest`
    // split at the mapping separator rather than an earlier colon in the host path.
    let separator = mapping
        .as_encoded_bytes()
        .windows(3)
        .rposition(|part| part == b"::/")
        .filter(|index| *index > 0)
        .ok_or_else(|| format!("{flag} needs host-directory::/guest-directory"))?;
    // The prefix comes from this OsStr and ends immediately before an ASCII colon,
    // an encoding boundary on every supported host. Preserve native filename bytes.
    let prefix = unsafe {
        std::ffi::OsStr::from_encoded_bytes_unchecked(&mapping.as_encoded_bytes()[..separator])
    };
    let host = std::path::Path::new(prefix);
    let guest = std::str::from_utf8(&mapping.as_encoded_bytes()[separator + 2..])
        .map_err(|_| format!("{flag} guest directory is not UTF-8"))?;
    directories
        .grant(host, guest, access)
        .map_err(|error| format!("{flag} {}::{guest}: {error}", host.display()))
}

fn take_profile(arguments: &mut Arguments, profile: &mut Option<String>) -> Result<(), String> {
    if profile.is_some() {
        return Err("duplicate --profile".to_owned());
    }
    *profile = Some(take_text(arguments, "--profile")?);
    Ok(())
}

pub(crate) fn build_snapshot(
    profile: Option<String>,
    arguments: Vec<String>,
    capture: Option<package_compilation::BuildSourceCaptureRequest>,
    directories: platform_custody::directory_mappings::DirectoryMappings,
) -> Option<package_compilation::BuildSnapshotRequest> {
    omega::build::build_snapshot_with_invocation(capture, directories, profile, arguments)
}

fn parse_build_input(
    arguments: &mut Arguments,
    flag: &str,
) -> Result<(Vec<u8>, BuildSourceCaptureObligation), String> {
    let path = option_value(arguments)
        .ok_or_else(|| format!("{flag} requires a normalized relative path"))?
        .into_string()
        .map_err(|_| format!("{flag} requires a UTF-8 canonical relative path"))?;
    let obligation = if flag == "--build-input" {
        BuildSourceCaptureObligation::Required
    } else {
        BuildSourceCaptureObligation::Optional
    };
    Ok((path.into_bytes(), obligation))
}

#[cfg(test)]
mod tests {
    use super::{FormatInput, InspectTerminalArguments, Invocation, parse};
    use std::ffi::OsString;

    fn parse_slice(arguments: &[&str]) -> Result<Invocation, String> {
        parse(arguments.iter().map(OsString::from))
            .map(|(command, _)| command)
            .map_err(|error| error.message)
    }

    #[test]
    fn psi_byte_limits_require_the_matching_saved_file_operation() {
        for (command, reason) in [
            (
                "--max-psi-input-bytes 1 main.omg",
                "applies to a saved .psi program",
            ),
            (
                "run --max-psi-input-bytes 1 main.omg",
                "applies to a saved .psi program",
            ),
            (
                "psi inspect --machine main --max-psi-input-bytes 1 main.omg",
                "requires --artifact",
            ),
            ("--max-psi-output-bytes 1 main.omg", "requires --emit-psi"),
            ("--max-psi-input-bytes 1k program.psi", "integer byte count"),
            (
                "--max-psi-input-bytes 1 --max-psi-input-bytes 2 program.psi",
                "duplicate --max-psi-input-bytes",
            ),
        ] {
            let arguments: Vec<_> = command.split_ascii_whitespace().collect();
            let parse_error = parse_slice(&arguments)
                .err()
                .expect("inapplicable or malformed byte limit");
            assert!(parse_error.contains(reason), "{command}: {parse_error}");
        }
        let Invocation::InspectTerminal(InspectTerminalArguments::Artifact {
            max_psi_input_bytes,
            ..
        }) = parse_slice(&[
            "psi",
            "inspect",
            "--max-psi-input-bytes",
            "0",
            "--artifact",
            "x.psi",
        ])
        .unwrap()
        else {
            panic!("expected saved artifact inspection");
        };
        assert_eq!(max_psi_input_bytes, Some(0));
    }

    #[test]
    fn verbose_is_global_between_arguments() {
        for command in [
            &["--verbose", "--check", "main.omg"][..],
            &["run", "--target", "linux_x86_64", "--verbose", "main.omg"],
            &[
                "packages",
                "--verbose",
                "audit",
                "--project",
                ".",
                "--verbose",
            ],
            &["psi", "--verbose", "inspect", "--help"],
            &["--version", "--verbose"],
        ] {
            let (_, output) = parse(command.iter().map(OsString::from)).unwrap();
            assert!(output.verbose, "{command:?}");
        }
        let (_, output) = parse(["--version"].into_iter().map(OsString::from)).unwrap();
        assert!(!output.verbose);
    }

    #[test]
    fn option_values_see_the_token_immediately_after_the_option() {
        for (command, expected) in [
            (
                &["--report-file", "--verbose", "report.txt", "main.omg"][..],
                "--report-file requires a path",
            ),
            (
                &["run", "--target", "--verbose", "linux_x86_64", "main.omg"],
                "--target requires",
            ),
            (
                &["packages", "audit", "--project", "--verbose", "."],
                "--project requires",
            ),
        ] {
            let error = parse_slice(command).err().expect("missing option value");
            assert!(error.starts_with(expected), "{command:?}: {error}");
        }
    }

    #[test]
    fn help_succeeds_across_every_command_surface() {
        for invocation in [
            &["--help"][..],
            &["--check", "--help"],
            &["build", "--help"],
            &["run", "--help"],
            &["psi", "--help"],
            &["psi", "inspect", "--help"],
            &["packages"],
            &["packages", "help", "add"],
            &["packages", "help", "update"],
            &["packages", "--help"],
            &["packages", "install", "--help"],
            &["packages", "update", "--help"],
            &["packages", "audit", "--help"],
            &["source", "--help"],
            &["source", "parse", "--help"],
            &["source", "format", "--help"],
            &["source", "analyze", "--help"],
            &["source", "complexity", "--help"],
            &["source", "rewrite", "--help"],
        ] {
            let help = match parse_slice(invocation) {
                Ok(Invocation::Help(text)) => text.to_owned(),
                Ok(Invocation::RewriteHelp) => super::source::RewriteUsage.to_string(),
                _ => panic!("{invocation:?} should return help"),
            };
            assert!(
                !help.to_ascii_lowercase().contains("terminal psi"),
                "{help}"
            );
        }
    }

    #[test]
    fn source_complexity_skips_global_flags_only_between_arguments() {
        let (Invocation::Complexity(request), output) = parse(
            [
                "source",
                "complexity",
                "--budget",
                "0",
                "--verbose",
                "--verbose",
                "root.omg",
            ]
            .into_iter()
            .map(OsString::from),
        )
        .unwrap() else {
            panic!("expected a complexity request");
        };
        assert!(output.verbose);
        assert_eq!(request.root_path, std::path::Path::new("root.omg"));
        assert_eq!(request.budget, Some(0));

        for option in ["--compare", "--helper", "--budget"] {
            for value in ["", "--verbose", "-h"] {
                let error = parse_slice(&["source", "complexity", option, value, "root.omg"])
                    .err()
                    .expect("invalid option value");
                assert_eq!(
                    error.lines().next(),
                    Some(format!("{option} requires a nonempty value, not an option").as_str())
                );
            }
        }
    }

    #[test]
    fn source_complexity_parses_flags_and_enforces_measurement_and_binary_pairs() {
        let Invocation::Complexity(parsed) = parse_slice(&[
            "source",
            "complexity",
            "--compare",
            "before/build.omg",
            "--measurements",
            "cases.tsv",
            "--baseline-binary",
            "before/app",
            "--candidate-binary",
            "after/app",
            "--helper",
            "app::pairs",
            "--machine",
            "app::main",
            "--target",
            "linux_x86_64",
            "--budget",
            "5000",
            "--analysis-limit",
            "120000",
            "after/build.omg",
        ])
        .unwrap() else {
            panic!("expected Invocation::Complexity");
        };
        assert_eq!(
            parsed.compare,
            Some(std::path::PathBuf::from("before/build.omg"))
        );
        assert_eq!(
            parsed.measurements,
            Some(std::path::PathBuf::from("cases.tsv"))
        );
        assert_eq!(
            parsed.baseline_binary,
            Some(std::path::PathBuf::from("before/app"))
        );
        assert_eq!(
            parsed.candidate_binary,
            Some(std::path::PathBuf::from("after/app"))
        );
        assert_eq!(parsed.helper.as_deref(), Some("app::pairs"));
        assert_eq!(parsed.machine.as_deref(), Some("app::main"));
        assert_eq!(parsed.target_name.as_deref(), Some("linux_x86_64"));
        assert_eq!(parsed.budget, Some(5000));
        assert_eq!(parsed.analysis_limit, Some(120_000));
        assert_eq!(
            parsed.root_path,
            std::path::PathBuf::from("after/build.omg")
        );

        for (invocation, expected_message) in [
            (
                &[
                    "source",
                    "complexity",
                    "--measurements",
                    "cases.tsv",
                    "build.omg",
                ][..],
                "--measurements requires --compare",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "before.omg",
                    "--measurements",
                    "cases.tsv",
                    "--baseline-binary",
                    "before.bin",
                    "after.omg",
                ],
                "--baseline-binary and --candidate-binary must be supplied together",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "before.omg",
                    "--measurements",
                    "cases.tsv",
                    "--candidate-binary",
                    "after.bin",
                    "after.omg",
                ],
                "--baseline-binary and --candidate-binary must be supplied together",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "before.omg",
                    "--baseline-binary",
                    "before.bin",
                    "--candidate-binary",
                    "after.bin",
                    "after.omg",
                ],
                "--baseline-binary and --candidate-binary require --measurements",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "a.omg",
                    "--compare",
                    "b.omg",
                    "c.omg",
                ],
                "duplicate --compare",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "a.omg",
                    "--measurements",
                    "one.tsv",
                    "--measurements",
                    "two.tsv",
                    "c.omg",
                ],
                "duplicate --measurements",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "a.omg",
                    "--measurements",
                    "cases.tsv",
                    "--baseline-binary",
                    "a.bin",
                    "--baseline-binary",
                    "b.bin",
                    "--candidate-binary",
                    "c.bin",
                    "c.omg",
                ],
                "duplicate --baseline-binary",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--compare",
                    "a.omg",
                    "--measurements",
                    "cases.tsv",
                    "--baseline-binary",
                    "a.bin",
                    "--candidate-binary",
                    "b.bin",
                    "--candidate-binary",
                    "c.bin",
                    "c.omg",
                ],
                "duplicate --candidate-binary",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--helper",
                    "a",
                    "--helper",
                    "b",
                    "c.omg",
                ],
                "duplicate --helper",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--machine",
                    "a",
                    "--machine",
                    "b",
                    "c.omg",
                ],
                "duplicate --machine",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--target",
                    "linux_x86_64",
                    "--target",
                    "linux_arm64",
                    "c.omg",
                ],
                "duplicate --target",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--budget",
                    "1",
                    "--budget",
                    "2",
                    "c.omg",
                ],
                "duplicate --budget",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--analysis-limit",
                    "1",
                    "--analysis-limit",
                    "2",
                    "c.omg",
                ],
                "duplicate --analysis-limit",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--budget",
                    "not-a-number",
                    "build.omg",
                ],
                "--budget expects a nonnegative integer",
            ),
            (
                &[
                    "source",
                    "complexity",
                    "--analysis-limit",
                    "18446744073709551616",
                    "build.omg",
                ],
                "--analysis-limit expects a nonnegative integer",
            ),
            (&["source", "complexity"], "missing <root.omg>"),
            (
                &["source", "complexity", "--unknown", "build.omg"],
                "unrecognized option `--unknown`",
            ),
        ] {
            let error = parse(invocation.iter().map(OsString::from))
                .err()
                .unwrap_or_else(|| panic!("{invocation:?} should fail"));
            assert_eq!(error.exit, super::USAGE_ERROR_EXIT, "{invocation:?}");
            assert!(
                error.message.contains(expected_message),
                "{invocation:?}: expected `{expected_message}` in `{}`",
                error.message
            );
        }
    }

    #[test]
    fn spec_spellings_parse() {
        let Invocation::Package {
            command: package_manager::PackageCommand::Install { source, alias, .. },
            ..
        } = parse_slice(&["packages", "install", "lib", "--as", "leaf"]).unwrap()
        else {
            panic!("install did not parse as a package install");
        };
        assert_eq!(source, "lib");
        assert_eq!(alias.as_deref(), Some("leaf"));
        let Invocation::Package {
            command: package_manager::PackageCommand::Update { packages, revision },
            ..
        } = parse_slice(&["packages", "update", "leaf", "--to", "abc"]).unwrap()
        else {
            panic!("update did not parse as a package update");
        };
        assert_eq!(packages, ["leaf"]);
        assert_eq!(revision.as_deref(), Some("abc"));
        let Invocation::Package { command, .. } =
            parse_slice(&["packages", "update", "--resume"]).unwrap()
        else {
            panic!("resume did not parse as a package command");
        };
        assert!(matches!(
            command,
            package_manager::PackageCommand::Resume {
                kind: package_manager::PackageCommandKind::Update,
            }
        ));
        let Invocation::AuditPackages(options) =
            parse_slice(&["packages", "audit", "--project", "demo", "--details"]).unwrap()
        else {
            panic!("project audit did not parse");
        };
        assert_eq!(options.project_root, std::path::PathBuf::from("demo"));
        assert!(options.details);
        let Invocation::AuditSource(arguments) =
            parse_slice(&["packages", "audit", "--kind", "git", "src", "--rev", "main"]).unwrap()
        else {
            panic!("locator audit did not parse");
        };
        assert_eq!(arguments.source_kind, "git");
        assert_eq!(arguments.locator, "src");
        assert_eq!(arguments.rev.as_deref(), Some("main"));
        let Invocation::InspectTerminal(InspectTerminalArguments::Source {
            machine,
            root_path,
            ..
        }) = parse_slice(&["psi", "inspect", "--machine", "main", "root.omg"]).unwrap()
        else {
            panic!("source inspection did not parse");
        };
        assert_eq!(machine, "main");
        assert_eq!(root_path, std::path::PathBuf::from("root.omg"));
        let Invocation::InspectTerminal(InspectTerminalArguments::Artifact { path, .. }) =
            parse_slice(&["psi", "inspect", "--artifact", "program.psi"]).unwrap()
        else {
            panic!("artifact inspection did not parse");
        };
        assert_eq!(path, std::path::PathBuf::from("program.psi"));
        assert!(matches!(
            parse_slice(&["run", "main.omg"]).unwrap(),
            Invocation::Run(_)
        ));
    }

    #[test]
    fn retired_spellings_are_rejected() {
        for invocation in [
            &["-h"][..],
            &["-V"],
            &["help"],
            &["build", "-h"],
            &["run", "-h"],
            &["psi", "-h"],
            &["psi", "inspect", "-h"],
            &["packages", "-h"],
            &["packages", "install", "-h"],
            &["packages", "update", "-h"],
            &["packages", "audit", "-h"],
            &["source", "-h"],
            &["source", "parse", "-h"],
            &["source", "format", "-h"],
            &["source", "analyze", "-h"],
            &["source", "complexity", "-h"],
            &["source", "rewrite", "-h"],
        ] {
            let Err(error) = parse(invocation.iter().map(OsString::from)) else {
                panic!("{invocation:?} should reject");
            };
            let expected_exit = match invocation {
                ["source", "parse" | "format" | "rewrite", "-h"] => 2,
                _ => super::USAGE_ERROR_EXIT,
            };
            assert_eq!(error.exit, expected_exit, "{invocation:?}");
        }

        for invocation in [
            &["run", "--both", "main.omg"][..],
            &["run", "--engine", "native", "main.omg"],
            &["run", "--engine", "psi", "main.omg"],
            &["psi", "inspect-terminal", "--artifact", "program.psi"],
        ] {
            let Err(error) = parse_slice(invocation) else {
                panic!("{invocation:?} should reject");
            };
            assert!(
                error.contains("unrecognized option `--engine`")
                    || error.contains("unrecognized option `--both`")
                    || error.contains("unknown psi command"),
                "{invocation:?} rejected with {error}"
            );
        }

        for flat_name in ["install", "update", "audit", "inspect-terminal"] {
            assert!(parse_slice(&[flat_name]).is_err());
        }
    }

    #[test]
    fn package_audit_rejects_mixed_forms_and_unknown_kinds() {
        for invocation in [
            &["packages", "audit", "--kind", "local", "src", "--details"][..],
            &[
                "packages",
                "audit",
                "--kind",
                "local",
                "src",
                "--project",
                "demo",
            ],
            &["packages", "audit", "--rev", "main"],
            &["packages", "audit", "--kind", "ftp", "src"],
            &["packages", "audit", "src"],
        ] {
            assert!(
                parse_slice(invocation).is_err(),
                "{invocation:?} should reject"
            );
        }
        let error = parse_slice(&["packages", "audit", "--kind", "local"])
            .err()
            .unwrap();
        assert!(error.contains("missing source locator"), "{error}");
    }

    // `omega` and `omega packages` read a `--target` list the same way: the
    // spec's exact target request is a set, so a repeat is dropped and the
    // profiles come back in catalog order, while `all` is still refused.
    #[test]
    fn package_commands_read_target_lists_as_one_exact_target_set() {
        use target::TargetProfile::{LinuxArm64, LinuxX64};
        let targets = [
            "--target",
            "linux_x86_64",
            "--target",
            "linux_arm64",
            "--target",
            "linux_x86_64",
        ];
        let with_targets = |prefix: &[&'static str]| [prefix, &targets[..]].concat();
        for command in [&["packages", "install", "lib"][..], &["packages", "update"]] {
            match parse_slice(&with_targets(command)) {
                Ok(Invocation::Package { options, .. }) => {
                    assert_eq!(options.targets, [LinuxArm64, LinuxX64], "{command:?}");
                }
                _ => panic!("{command:?} with a repeated --target did not parse"),
            }
        }
        match parse_slice(&with_targets(&["packages", "audit"])) {
            Ok(Invocation::AuditPackages(options)) => {
                assert_eq!(options.targets, [LinuxArm64, LinuxX64]);
            }
            _ => panic!("audit with a repeated --target did not parse"),
        }
        match parse_slice(&with_targets(&["build", "main.omg"])) {
            Ok(Invocation::Compile(arguments)) => {
                assert_eq!(arguments.target_names, ["linux_x86_64", "linux_arm64"]);
            }
            _ => panic!("compile with a repeated --target did not parse"),
        }

        for command in [
            &["packages", "install", "lib", "--target", "all"][..],
            &["packages", "update", "--target", "all"],
            &["packages", "audit", "--target", "all"],
        ] {
            let Err(error) = parse_slice(command) else {
                panic!("{command:?} accepted the `all` wildcard");
            };
            assert!(error.contains("not an exact target profile"), "{error}");
        }
    }

    #[test]
    fn source_rewrite_accepts_exact_rules_check_and_target_and_rejects_unknown_rules() {
        let Invocation::RewriteSource(rewrite_arguments) =
            parse_slice(&["source", "rewrite", "redundant-call-markers", "main.omg"]).unwrap()
        else {
            panic!("expected RewriteSource");
        };
        assert_eq!(
            rewrite_arguments.query,
            compiler::SourceRewriteQuery {
                redundant_call_markers: true,
                ..Default::default()
            }
        );
        assert_eq!(
            rewrite_arguments.root_path,
            std::path::PathBuf::from("main.omg")
        );
        assert_eq!(rewrite_arguments.target_name, None);
        assert!(!rewrite_arguments.check);
        let Invocation::RewriteSource(rewrite_arguments) = parse_slice(&[
            "source",
            "rewrite",
            "redundant-terminates",
            "redundant-effect-clauses",
            "--target",
            "linux_x86_64",
            "--check",
            "build.omg",
        ])
        .unwrap() else {
            panic!("expected RewriteSource with multiple rules");
        };
        assert_eq!(
            rewrite_arguments.query,
            compiler::SourceRewriteQuery {
                redundant_terminates: true,
                redundant_effect_clauses: true,
                ..Default::default()
            }
        );
        assert_eq!(
            rewrite_arguments.root_path,
            std::path::PathBuf::from("build.omg")
        );
        assert_eq!(
            rewrite_arguments.target_name.as_deref(),
            Some("linux_x86_64")
        );
        assert!(rewrite_arguments.check);
        let error = parse_slice(&["source", "rewrite", "unknown-rule", "main.omg"])
            .err()
            .unwrap();
        assert!(error.contains("unknown rewrite rule"), "{error}");
        let error = parse_slice(&["source", "rewrite", "redundant-terminates"])
            .err()
            .unwrap();
        assert!(error.contains("usage: omega source rewrite"), "{error}");
        let error = parse_slice(&["source", "unknown", "main.omg"])
            .err()
            .unwrap();
        assert!(error.contains("unknown source command"), "{error}");
    }

    #[test]
    fn source_rewrite_keeps_the_last_positional_and_skips_global_flags() {
        let Invocation::RewriteSource(request) = parse_slice(&[
            "source",
            "rewrite",
            "--verbose",
            "redundant-invokes",
            "--check",
            "redundant-call-markers",
            "redundant-terminates",
            "redundant-effect-clauses",
            "--verbose",
            "redundant-invokes",
        ])
        .unwrap() else {
            panic!("expected a rewrite request")
        };
        assert_eq!(request.root_path, std::path::Path::new("redundant-invokes"));
        assert_eq!(
            request.query,
            compiler::SourceRewriteQuery {
                redundant_call_markers: true,
                redundant_terminates: true,
                redundant_effect_clauses: true,
                redundant_invokes: true,
            }
        );
        assert!(request.check);

        let Invocation::RewriteSource(literal) =
            parse_slice(&["source", "rewrite", "redundant-invokes", "--", "--verbose"]).unwrap()
        else {
            panic!("expected a literal source path")
        };
        assert_eq!(literal.root_path, std::path::Path::new("--verbose"));
    }

    #[test]
    fn source_rewrite_reports_the_first_bad_rule_after_options() {
        let duplicate = parse_slice(&[
            "source",
            "rewrite",
            "redundant-invokes",
            "redundant-invokes",
            "all",
            "main.omg",
        ])
        .err()
        .unwrap();
        assert!(
            duplicate.starts_with("duplicate rewrite rule `redundant-invokes`"),
            "{duplicate}"
        );
        let unknown = parse_slice(&["source", "rewrite", "all", "main.omg"])
            .err()
            .unwrap();
        assert!(
            unknown.starts_with("unknown rewrite rule `all`"),
            "{unknown}"
        );
        assert!(matches!(
            parse_slice(&["source", "rewrite", "all", "main.omg", "--help"]),
            Ok(Invocation::RewriteHelp)
        ));
    }

    #[test]
    fn source_format_accepts_paths_check_stdin_and_double_dash() {
        let request = |flags: &[&str]| {
            let Invocation::FormatSource { input, check } = parse_slice(flags).unwrap() else {
                panic!("expected FormatSource for {flags:?}");
            };
            (input, check)
        };
        assert_eq!(
            request(&["source", "format", "main.omg"]),
            (FormatInput::Paths(vec!["main.omg".into()]), false)
        );
        assert_eq!(
            request(&["source", "format", "--check", "a.omg", "dir"]),
            (FormatInput::Paths(vec!["a.omg".into(), "dir".into()]), true)
        );
        assert_eq!(
            request(&["source", "format", "--stdin"]),
            (FormatInput::StandardInput, false)
        );
        assert_eq!(
            request(&["source", "format", "--check", "--stdin"]),
            (FormatInput::StandardInput, true)
        );
        assert_eq!(
            request(&["source", "format", "--", "-dash.omg", "--stdin"]),
            (
                FormatInput::Paths(vec!["-dash.omg".into(), "--stdin".into()]),
                false
            )
        );
        assert!(matches!(
            parse_slice(&["source", "format", "--help"]).unwrap(),
            Invocation::Help(_)
        ));
        assert!(parse_slice(&["source", "format"]).is_err());
        assert!(parse_slice(&["source", "format", "--check"]).is_err());
        assert!(parse_slice(&["source", "format", "--stdin", "a.omg"]).is_err());
        assert!(parse_slice(&["source", "format", "--stdin", "--stdin"]).is_err());
        assert!(parse_slice(&["source", "format", "--check", "--check", "a.omg"]).is_err());
        assert!(parse_slice(&["source", "format", "--bogus", "a.omg"]).is_err());
    }

    #[test]
    fn unknown_options_keep_their_spelling_before_the_usage_line() {
        for command in [
            &["psi", "inspect"][..],
            &["source", "analyze"],
            &["source", "complexity"],
            &["packages", "install"],
            &["packages", "update"],
            &["packages", "audit"],
            &["run"],
            &["build"],
        ] {
            let request =
                |flag: &str| parse(command.iter().copied().chain([flag]).map(OsString::from));
            let Ok((Invocation::Help(usage), _)) = request("--help") else {
                panic!("missing help for {command:?}");
            };
            let Err(error) = request("--unknown") else {
                panic!("accepted an unknown option for {command:?}");
            };
            assert_eq!(
                error.message,
                format!("unrecognized option `--unknown`\n{usage}"),
                "{command:?}"
            );
        }
    }

    #[test]
    fn native_source_publication_requires_build() {
        for arguments in [
            &["main.omg"][..],
            &["path/to/build.omg"],
            &["--target", "linux_x86_64", "main.omg"],
            &["main.omg", "--timings"],
        ] {
            let error = parse_slice(arguments).err().expect("missing build command");
            assert!(
                error.starts_with("native source compilation requires `omega build"),
                "{error}"
            );
        }
        for arguments in [
            &["build", "main.omg"][..],
            &["--check", "main.omg"],
            &["--emit-psi", "main.psi", "main.omg"],
        ] {
            assert!(matches!(parse_slice(arguments), Ok(Invocation::Compile(_))));
        }
    }

    #[test]
    fn build_subcommand_rejects_saved_psi_inputs() {
        let manifest = "a".repeat(64);
        for invocation in [
            vec!["build", "product.psi"],
            vec!["build", "--trusted-artifact", &manifest, "product.psi"],
        ] {
            let error = parse_slice(&invocation).err().unwrap();
            assert!(
                error.contains("omega build requires an Omega source Build"),
                "{invocation:?}: {error}"
            );
        }
        assert!(matches!(
            parse_slice(&["--trusted-artifact", &manifest, "product.psi"]).unwrap(),
            Invocation::Compile(_)
        ));
    }

    #[test]
    fn compile_rejects_single_dash_options_and_duplicate_check() {
        for (invocation, expected) in [
            (&["-x"][..], "unrecognized option `-x`"),
            (&["-x", "main.omg"][..], "unrecognized option `-x`"),
            (&["--check", "-x"][..], "unrecognized option `-x`"),
            (&["--check", "--check", "main.omg"][..], "duplicate --check"),
        ] {
            let error = parse(invocation.iter().map(OsString::from))
                .err()
                .expect("invalid compile option should fail");
            assert_eq!(error.exit, super::USAGE_ERROR_EXIT, "{invocation:?}");
            assert!(
                error.message.contains(expected),
                "{invocation:?}: {}",
                error.message
            );
        }
    }

    #[test]
    fn help_succeeds_alongside_partial_or_conflicting_subcommand_flags() {
        for invocation in [
            &["--floor-only", "--help"][..],
            &["--verify", "--help"][..],
            &["run", "--target", "linux_x86_64", "--help"][..],
            &[
                "packages",
                "install",
                "--discard-review",
                "--allow",
                "Network",
                "--help",
            ][..],
        ] {
            assert!(
                matches!(parse_slice(invocation), Ok(Invocation::Help(_))),
                "{invocation:?} should return Help"
            );
        }
    }

    #[test]
    fn source_psi_inspect_rejects_saved_psi_files() {
        let error = parse(
            ["psi", "inspect", "--machine", "main", "product.psi"]
                .into_iter()
                .map(OsString::from),
        )
        .err()
        .expect("source-mode psi inspect should reject .psi inputs");
        assert_eq!(error.exit, super::USAGE_ERROR_EXIT);
        assert!(
            error.message.contains("omega psi inspect --artifact"),
            "{}",
            error.message
        );
    }

    #[test]
    fn package_audit_rejects_local_rev_and_empty_locator() {
        for (invocation, expected) in [
            (
                &[
                    "packages", "audit", "--kind", "local", "src", "--rev", "main",
                ][..],
                "--rev applies only to --kind git",
            ),
            (
                &["packages", "audit", "--kind", "local", ""][..],
                "source locator must not be empty",
            ),
            (
                &["packages", "audit", "--kind", "git", "   "][..],
                "source locator must not be empty",
            ),
        ] {
            let error = parse(invocation.iter().map(OsString::from))
                .err()
                .expect("invalid package audit locator should fail");
            assert_eq!(error.exit, super::USAGE_ERROR_EXIT, "{invocation:?}");
            assert!(
                error.message.contains(expected),
                "{invocation:?}: {}",
                error.message
            );
        }
    }

    #[test]
    fn compile_rejects_single_dash_values_for_identifier_options() {
        for invocation in [
            &["--target", "-x", "main.omg"][..],
            &["--validator", "-x", "main.omg"][..],
        ] {
            let error = parse(invocation.iter().map(OsString::from))
                .err()
                .expect("single-dash flag in option value position should fail");
            assert_eq!(error.exit, super::USAGE_ERROR_EXIT, "{invocation:?}");
            assert!(
                error.message.contains("not an option"),
                "{invocation:?}: {}",
                error.message
            );
        }
    }
}
