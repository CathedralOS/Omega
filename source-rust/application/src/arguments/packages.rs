// Support submodule for `arguments`: parses `omega packages install`, `update`, and `help`, including `--resume`, `--discard-review`, and `--dangerously-accept-all`.

use super::{explicit_targets, parse_build_input, take_text, take_value};
use package_compilation::BuildSourceCaptureRequest;
use package_manager::{PackageCommand, PackageCommandKind, PackageCommandOptions};
use std::path::PathBuf;
use target::{TargetPlatformFamily, TargetProfile};

pub(super) const GRAPH_USAGE: &str = "usage: omega packages graph <entry>... [--root <dir>] [--target <name>] [--all-hosted] [--profile <name>] [-- <build-arg>...]";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct GraphArguments {
    pub entries: Vec<PathBuf>,
    pub root: Option<PathBuf>,
    pub targets: Vec<TargetProfile>,
    pub profile: Option<String>,
    pub arguments: Vec<String>,
}

pub(super) const USAGE: &str = "usage: omega packages help <add|update>\n       omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>] ...\n       omega packages update [package-or-alias...] [--to <revision>] ...\n       omega packages audit --kind <local|git> <locator> [--rev <rev>]\n       omega packages audit [--project <dir>] [--target <name>]... [--details] ...\n       omega packages graph <entry>... [--root <dir>] [--target <name>] [--all-hosted] [--profile <name>] [-- <build-arg>...]\n       omega packages <install|update> --resume [--project <dir>] [--offline]\n       omega packages <install|update> --discard-review [--project <dir>] [--offline]\nRun `omega packages <install|update|audit|graph> --help` for that command's options.";

pub(super) const GUIDE: &str = "Declare each direct dependency in the Build that consumes it.
Run `omega packages help add` to add a dependency in source.
Run `omega packages help update` to check a candidate and edit its revision.
Run `omega packages --help` for audit and lock-based commands.";

pub(super) fn guide(arguments: &mut super::Arguments) -> Result<&'static str, String> {
    let Some(topic) = arguments.next_argument() else {
        return Ok(GUIDE);
    };
    if arguments.next_argument().is_some() {
        return Err("usage: omega packages help <add|update>".into());
    }
    match topic.to_str() {
        Some("add") => Ok(r#"Choose the Build that supplies the dependency to its immediate product.
For a helper used by a successor Build, register it in the plan returning InterpretedBuild. For application code, register it in the plan returning Application.

use {omega}/build/dependencies/providers/git.omg as git;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "board" };
    let layout: DependencyDescription = |git|::dependency(
        "layout", "https://example.org/layout.git", "refs/heads/stable",
        "8e76d2a18f2ecb674b75670ab380aa1cf32f9d44");
    _ = Build::dependency(plan, layout);
}

Replace the example repository and commit with the verified upstream revision. Import the library in that product with `use {layout}/api.omg;`. This example uses a service-free library."#),
        Some("update") => Ok("Find the executed Git declaration in the consuming Build. Resolve its tracking reference with Git and verify the candidate commit. Replace the revision argument in that call, keeping the alias and reach ceiling intact.
If several calls or branches match, show their filenames, locations and proposed edits so the author can choose the occurrence.
Run `omega build build.omg` on the candidate. Use `omega packages audit` to inspect the selected project and target. A historical comparison requires the old inputs or a comparable recorded result."),
        _ => Err("usage: omega packages help <add|update>".into()),
    }
}

pub(super) fn usage(kind: &PackageCommandKind) -> &'static str {
    match kind {
        PackageCommandKind::Install => {
            "usage: omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]... [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]... [--dangerously-accept-all]\n       omega packages install --resume [--project <dir>] [--offline]\n       omega packages install --discard-review [--project <dir>] [--offline]\n       omega packages install --help\n--allow Network raises the root Build network ceiling.\n--allow ProgramLaunch raises the root Build program-launch ceiling for mapped Build directories, including --resume.\n--offline disables package source network acquisition for this invocation.\n--package selects a Git workspace member by its declared name.\n--discard-review abandons pending review; it does not discard publication recovery.\n--dangerously-accept-all accepts every pending review decision unread and publishes; omega.lock records each acceptance as if edited by hand."
        }
        PackageCommandKind::Update => {
            "usage: omega packages update [package-or-alias...] [--to <revision>] [--target <name>]... [--project <dir>] [--offline] [--build-input <path>]... [--optional-build-input <path>]... [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]... [--dangerously-accept-all]\n       omega packages update --resume [--project <dir>] [--offline]\n       omega packages update --discard-review [--project <dir>] [--offline]\n       omega packages update --help\n--allow Network raises the root Build network ceiling.\n--allow ProgramLaunch raises the root Build program-launch ceiling for mapped Build directories, including --resume.\n--offline disables package source network acquisition for this invocation.\n--discard-review abandons pending review; it does not discard publication recovery.\n--dangerously-accept-all accepts every pending review decision unread and publishes; omega.lock records each acceptance as if edited by hand."
        }
    }
}

pub(super) fn parse_arguments(
    kind: PackageCommandKind,
    arguments: &mut super::Arguments,
) -> Result<Option<(PackageCommand, PackageCommandOptions, bool)>, String> {
    let mut positionals = Vec::new();
    let mut revision = None;
    let mut alias = None;
    let mut package = None;
    let mut project_root = None;
    let mut target_names = Vec::new();
    let mut resume = false;
    let mut discard_review = false;
    let mut accept_all = false;
    let mut help = false;
    let mut offline = false;
    let mut build_inputs = Vec::new();
    let mut build_directories = Default::default();
    let mut grants = super::build_grants::Arguments::default();
    while let Some(argument) = arguments.next_argument() {
        if grants.take(&argument, arguments)? {
            continue;
        }
        let argument = argument
            .into_string()
            .map_err(|_| "package arguments must be UTF-8 (except --project paths)".to_owned())?;
        match argument.as_str() {
            "--help" => super::set_flag(&mut help, &argument)?,
            "--offline" => super::set_flag(&mut offline, &argument)?,
            "--resume" => super::set_flag(&mut resume, &argument)?,
            "--discard-review" => super::set_flag(&mut discard_review, &argument)?,
            "--dangerously-accept-all" => super::set_flag(&mut accept_all, &argument)?,
            "--build-directories-readonly" | "--build-directories-readwrite" => {
                super::parse_directory(arguments, &argument, &mut build_directories)?;
            }
            "--build-input" | "--optional-build-input" => {
                build_inputs.push(parse_build_input(arguments, &argument)?);
            }
            "--project" => super::set_once(&mut project_root, &argument, || {
                take_value(arguments, &argument).map(PathBuf::from)
            })?,
            "--rev" | "--to" => {
                if !matches!(
                    (&kind, argument.as_str()),
                    (PackageCommandKind::Install, "--rev") | (PackageCommandKind::Update, "--to")
                ) {
                    return Err(format!("{argument} is not valid for this package command"));
                }
                super::set_once(&mut revision, &argument, || take_text(arguments, &argument))?;
            }
            "--package" => {
                if !matches!(kind, PackageCommandKind::Install) {
                    return Err("--package is only valid for install".to_owned());
                }
                super::set_once(&mut package, &argument, || take_text(arguments, &argument))?;
            }
            "--as" => {
                if !matches!(kind, PackageCommandKind::Install) {
                    return Err("--as is only valid for install".to_owned());
                }
                super::set_once(&mut alias, &argument, || take_text(arguments, &argument))?;
            }
            "--target" => target_names.push(take_text(arguments, &argument)?),
            _ if argument.starts_with('-') => {
                return Err(super::unrecognized_option(&argument));
            }
            _ => {
                if argument.is_empty() {
                    return Err("source or package selection must not be empty".to_owned());
                }
                if matches!(kind, PackageCommandKind::Install) && !positionals.is_empty() {
                    return Err("install requires exactly one source".to_owned());
                }
                if positionals.contains(&argument) {
                    return Err(format!("duplicate package selection `{argument}`"));
                }
                positionals.push(argument);
            }
        }
    }
    if help {
        return Ok(None);
    }
    let (programs, network) = grants.finish()?;
    if discard_review && (programs.allow || network.is_granted()) {
        return Err("--discard-review cannot accept Build grants".into());
    }
    if resume && discard_review {
        return Err("--resume and --discard-review cannot be combined".to_owned());
    }
    if discard_review && accept_all {
        return Err("--discard-review and --dangerously-accept-all cannot be combined".to_owned());
    }
    // A pending review already recorded its package selection, target set, and
    // Build input inventory on disk; disallow overriding them during resume or
    // discard so the resumed transaction matches what the user reviewed.
    if (resume || discard_review)
        && (!positionals.is_empty()
            || revision.is_some()
            || alias.is_some()
            || package.is_some()
            || !build_inputs.is_empty()
            || !target_names.is_empty())
    {
        return Err("--resume and --discard-review reuse the pending package selection, targets and Build inputs".to_owned());
    }
    let targets = explicit_targets(&target_names)?;
    let build_inputs = if build_inputs.is_empty() {
        None
    } else {
        Some(BuildSourceCaptureRequest::new(build_inputs)?)
    };
    let command = if resume {
        PackageCommand::Resume { kind }
    } else if discard_review {
        PackageCommand::DiscardReview
    } else {
        match kind {
            PackageCommandKind::Install => PackageCommand::Install {
                source: positionals
                    .pop()
                    .ok_or_else(|| "install requires a source".to_owned())?,
                revision,
                alias,
                package,
            },
            PackageCommandKind::Update => PackageCommand::Update {
                packages: positionals,
                revision,
            },
        }
    };
    Ok(Some((
        command,
        PackageCommandOptions {
            programs,
            network,
            project_root: project_root.unwrap_or_else(|| PathBuf::from(".")),
            targets,
            offline,
            build_inputs,
            build_directories,
        },
        accept_all,
    )))
}

pub(super) fn parse_graph_arguments(
    arguments: &mut super::Arguments,
) -> Result<Option<GraphArguments>, String> {
    parse_graph_arguments_inner(arguments, true)
}

fn parse_graph_arguments_inner(
    arguments: &mut super::Arguments,
    allow_batch_file: bool,
) -> Result<Option<GraphArguments>, String> {
    if allow_batch_file
        && let Some(first) = arguments.remaining.front()
        && first == "--batch-file"
    {
        let _ = arguments.next_argument();
        let batch_path = take_value(arguments, "--batch-file")?;
        if arguments.next_argument().is_some() {
            return Err("unexpected extra arguments with --batch-file".to_owned());
        }
        let batch_contents = std::fs::read_to_string(&batch_path).map_err(|error| {
            format!(
                "failed to read package graph batch file {}: {error}",
                batch_path.to_string_lossy()
            )
        })?;
        let batch_tokens = batch_contents
            .lines()
            .map(|line| std::ffi::OsString::from(unescape_batch_line(line)))
            .collect();
        let mut nested = super::Arguments {
            remaining: batch_tokens,
            verbose: arguments.verbose,
        };
        return parse_graph_arguments_inner(&mut nested, false);
    }

    let mut entries = Vec::new();
    let mut root = None;
    let mut target_selected: Option<Vec<TargetProfile>> = None;
    let mut profile = None;
    let mut build_arguments = Vec::new();
    let mut saw_option = false;

    while let Some(argument_value) = arguments.next_argument() {
        if argument_value == "--" {
            build_arguments = arguments.take_section("build", "--", false)?;
            break;
        }
        let text = argument_value.into_string().map_err(|_| {
            "package graph arguments must be UTF-8 (except --root paths)".to_owned()
        })?;
        match text.as_str() {
            "--help" => return Ok(None),
            "--batch-file" => {
                return Err(
                    "--batch-file cannot appear inside a batch file or after other arguments"
                        .to_owned(),
                );
            }
            "--root" => {
                saw_option = true;
                super::set_once(&mut root, "--root", || {
                    take_value(arguments, "--root").map(PathBuf::from)
                })?;
            }
            "--target" => {
                saw_option = true;
                if target_selected.is_some() {
                    return Err("invalid or repeated option: --target".to_owned());
                }
                let name = take_text(arguments, "--target")?;
                let parsed = TargetProfile::from_omega_target_name(Some(&name))
                    .map_err(|error| error.message)?;
                target_selected = Some(vec![parsed]);
            }
            "--all-hosted" => {
                saw_option = true;
                if target_selected.is_some() {
                    return Err("invalid or repeated option: --all-hosted".to_owned());
                }
                let hosted = TargetProfile::ALL
                    .into_iter()
                    .filter(|candidate| {
                        matches!(
                            candidate.platform_family(),
                            TargetPlatformFamily::Linux
                                | TargetPlatformFamily::Macos
                                | TargetPlatformFamily::Windows
                        ) && target::NativeTarget::hosted_targets()
                            .contains(&candidate.native_target())
                    })
                    .collect::<Vec<_>>();
                target_selected = Some(hosted);
            }
            "--profile" => {
                saw_option = true;
                super::set_once(&mut profile, "--profile", || {
                    take_text(arguments, "--profile")
                })?;
            }
            _ if text.starts_with('-') => {
                return Err(format!("invalid or repeated option: {text}"));
            }
            _ => {
                if saw_option {
                    return Err(format!(
                        "unexpected positional argument after options: {text}"
                    ));
                }
                if text.is_empty() {
                    return Err("entry build.omg path must not be empty".to_owned());
                }
                entries.push(PathBuf::from(text));
            }
        }
    }

    if entries.is_empty() {
        return Err("expected a subsystem build.omg".to_owned());
    }
    let targets = match target_selected {
        Some(selected) => selected,
        None => vec![TargetProfile::from_omega_target_name(None).map_err(|error| error.message)?],
    };
    Ok(Some(GraphArguments {
        entries,
        root,
        targets,
        profile,
        arguments: build_arguments,
    }))
}

fn unescape_batch_line(line: &str) -> String {
    let mut result = String::with_capacity(line.len());
    let mut chars = line.chars();
    while let Some(character) = chars.next() {
        if character == '\\' {
            match chars.next() {
                Some('n') => result.push('\n'),
                Some('r') => result.push('\r'),
                Some('t') => result.push('\t'),
                Some('\\') => result.push('\\'),
                Some(other) => {
                    result.push('\\');
                    result.push(other);
                }
                None => result.push('\\'),
            }
        } else {
            result.push(character);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;
    use std::ffi::OsString;

    fn test_arguments(tokens: &[&str]) -> super::super::Arguments {
        super::super::Arguments {
            remaining: tokens.iter().map(OsString::from).collect::<VecDeque<_>>(),
            verbose: false,
        }
    }

    #[test]
    fn parse_graph_arguments_handles_entries_hosted_targets_and_build_args() {
        let mut arguments = test_arguments(&[
            "source/subsystems/compiler/psi/build.omg",
            "source/subsystems/interpreter/build.omg",
            "--root",
            ".",
            "--all-hosted",
            "--profile",
            "release",
            "--",
            "--flag",
        ]);
        let parsed = parse_graph_arguments(&mut arguments)
            .expect("valid graph arguments")
            .expect("non-help invocation");
        assert_eq!(
            parsed.entries,
            vec![
                PathBuf::from("source/subsystems/compiler/psi/build.omg"),
                PathBuf::from("source/subsystems/interpreter/build.omg"),
            ]
        );
        assert_eq!(parsed.root, Some(PathBuf::from(".")));
        assert_eq!(
            parsed.targets.len(),
            target::NativeTarget::hosted_targets().len()
        );
        assert_eq!(parsed.profile.as_deref(), Some("release"));
        assert_eq!(parsed.arguments, vec!["--flag"]);
    }

    #[test]
    fn parse_graph_arguments_rejects_empty_and_conflicting_target_options() {
        let mut empty = test_arguments(&[]);
        assert_eq!(
            parse_graph_arguments(&mut empty),
            Err("expected a subsystem build.omg".to_owned())
        );

        let mut conflict = test_arguments(&[
            "source/subsystems/compiler/psi/build.omg",
            "--target",
            "linux_x86_64",
            "--all-hosted",
        ]);
        assert_eq!(
            parse_graph_arguments(&mut conflict),
            Err("invalid or repeated option: --all-hosted".to_owned())
        );

        assert_eq!(unescape_batch_line("a\\nb\\tc\\\\d\\re"), "a\nb\tc\\d\re");

        let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
            "package-graph-batch-recursion",
            false,
        )
        .unwrap();
        let batch_path = directory.path().join("batch.txt");
        std::fs::write(&batch_path, "--batch-file\nbatch.txt\n").unwrap();
        let mut recursive = test_arguments(&["--batch-file", batch_path.to_str().unwrap()]);
        assert_eq!(
            parse_graph_arguments(&mut recursive),
            Err(
                "--batch-file cannot appear inside a batch file or after other arguments"
                    .to_owned()
            )
        );
    }
}
