// Support submodule for `arguments`: parses `omega packages audit` into either a locator audit (`--kind`) or a project audit.

use super::{explicit_targets, parse_build_input, set_flag, take_text, take_value};
use package_compilation::BuildSourceCaptureRequest;
use package_manager::operations::PackageInspectionOptions;
use std::path::PathBuf;

pub(super) const USAGE: &str = "usage: omega packages audit --kind <local|git> <locator> [--rev <rev>]\n       omega packages audit [--project <dir>] [--target <name>]... [--details] [--offline] [--build-input <path>]... [--optional-build-input <path>]... [--build-directories-readonly <host::/guest>]... [--build-directories-readwrite <host::/guest>]...\nChecks current project source with accepted dependency pins; no lock means fresh unaccepted inspection.\n--allow Network raises the root Build network ceiling.\n--allow ProgramLaunch raises the root Build program-launch ceiling for mapped Build directories.\n--offline disables package source network acquisition for this invocation.\n--details includes full normalized policy after the readable summary.\nExit 0: checked; 1: unavailable; 3: policy requires review; 64: invalid arguments.\nInspection never accepts changes or resumes a pending publication.";

pub(super) enum ParsedAudit {
    Locator(SourceArguments),
    Project(PackageInspectionOptions),
}

pub(crate) struct SourceArguments {
    pub(crate) source_kind: String, // Validated to `"local"` or `"git"`.
    pub(crate) locator: String,     // Non-empty trimmed source path or URL.
    pub(crate) rev: Option<String>, // Only permitted when `source_kind == "git"`.
}

pub(super) fn parse(arguments: &mut super::Arguments) -> Result<Option<ParsedAudit>, String> {
    let mut project_root = None;
    let mut target_names = Vec::new();
    let mut help = false;
    let mut details = false;
    let mut offline = false;
    let mut build_inputs = Vec::new();
    let mut build_directories = Default::default();
    let mut grants = super::build_grants::Arguments::default();
    let mut source_kind = None;
    let mut git_revision = None;
    let mut locator = None;
    while let Some(argument) = arguments.next_argument() {
        if grants.take(&argument, arguments)? {
            continue;
        }
        match argument.to_str() {
            Some(flag @ "--help") => set_flag(&mut help, flag)?,
            Some("--details") => set_flag(&mut details, "--details")?,
            Some("--offline") => set_flag(&mut offline, "--offline")?,
            Some(flag @ ("--build-directories-readonly" | "--build-directories-readwrite")) => {
                super::parse_directory(arguments, flag, &mut build_directories)?;
            }
            Some(flag @ ("--build-input" | "--optional-build-input")) => {
                build_inputs.push(parse_build_input(arguments, flag)?);
            }
            Some("--kind") => super::set_once(&mut source_kind, "--kind", || {
                let kind = take_text(arguments, "--kind")?;
                if kind != "local" && kind != "git" {
                    return Err(format!("--kind requires `local` or `git`, not `{kind}`"));
                }
                Ok(kind)
            })?,
            Some("--rev") => {
                super::set_once(&mut git_revision, "--rev", || take_text(arguments, "--rev"))?
            }
            Some("--project") => super::set_once(&mut project_root, "--project", || {
                take_value(arguments, "--project").map(PathBuf::from)
            })?,
            Some("--target") => target_names.push(take_text(arguments, "--target")?),
            _ => super::positional(argument, &mut locator, |locator| {
                locator
                    .into_string()
                    .map_err(|_| "source locator must be UTF-8".to_owned())
            })?,
        }
    }
    if help {
        return Ok(None);
    }
    let (programs, network) = grants.finish()?;
    let has_project_arguments = programs.allow
        || network.is_granted()
        || project_root.is_some()
        || !target_names.is_empty()
        || details
        || offline
        || !build_inputs.is_empty()
        || !build_directories.is_empty();
    let has_locator_arguments =
        source_kind.is_some() || git_revision.is_some() || locator.is_some();
    // Locator audits (`--kind`/`--rev`/positional) and project audits
    // (`--project`/`--target`/`--details`/`--offline`/build grants) are
    // mutually exclusive command forms.
    if has_locator_arguments && has_project_arguments {
        return Err(
            "a --kind package-source audit cannot include project audit arguments".to_owned(),
        );
    }
    if has_locator_arguments {
        let source_kind = source_kind
            .ok_or_else(|| "--kind <local|git> is required to audit a package source".to_owned())?;
        if source_kind == "local" && git_revision.is_some() {
            return Err("--rev applies only to --kind git".to_owned());
        }
        let locator = locator.ok_or_else(|| "missing source locator".to_owned())?;
        if locator.trim().is_empty() {
            return Err("source locator must not be empty".to_owned());
        }
        return Ok(Some(ParsedAudit::Locator(SourceArguments {
            source_kind,
            locator,
            rev: git_revision,
        })));
    }
    let targets = explicit_targets(&target_names)?;
    let build_inputs = if build_inputs.is_empty() {
        None
    } else {
        Some(BuildSourceCaptureRequest::new(build_inputs)?)
    };
    Ok(Some(ParsedAudit::Project(PackageInspectionOptions {
        programs,
        network,
        project_root: project_root.unwrap_or_else(|| PathBuf::from(".")),
        targets,
        details,
        offline,
        build_inputs,
        build_directories,
    })))
}

#[cfg(test)]
mod tests {
    use super::USAGE;
    use crate::arguments::USAGE_ERROR_EXIT;

    // A script written from `--help` must see the status the parser really
    // exits with; 2 belongs to the compiler request contract's `Incomplete`.
    #[test]
    fn usage_documents_the_usage_error_exit_status() {
        let documented = format!("{USAGE_ERROR_EXIT}: invalid arguments");
        assert!(USAGE.contains(&documented), "{USAGE}");
        assert!(!USAGE.contains("2: invalid arguments"), "{USAGE}");
    }
}
