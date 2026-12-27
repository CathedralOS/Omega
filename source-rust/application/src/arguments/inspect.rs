// Support submodule for `arguments`: parses `omega psi inspect` for either source compilation (`--machine`) or a saved `.psi` file (`--artifact`).

use std::path::PathBuf;

pub(super) const USAGE: &str = "usage: omega psi inspect --machine <qualified> [--target <name>] [--output <file>] <root.omg>\n       omega psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <new-file> | --verify-observation-profile <file>]";

pub(crate) enum ProfileAction {
    Emit(PathBuf),   // Write a new observation profile file (`--emit-observation-profile`).
    Verify(PathBuf), // Check the artifact against an existing profile (`--verify-observation-profile`).
}

pub(crate) enum InspectTerminalArguments {
    Source {
        machine: String,             // Qualified machine name required by `--machine`.
        root_path: PathBuf,          // Omega source root; `.psi` files are refused here.
        target_name: Option<String>, // Defaults to the host target profile when omitted.
        output: Option<PathBuf>,     // Optional path to write the encoded `PSITERM\0` artifact.
    },
    Artifact {
        path: PathBuf,                    // Saved `.psi` file path (`--artifact`).
        max_psi_input_bytes: Option<u64>, // Pre-decode file-size limit (`--max-psi-input-bytes`).
        profile: Option<ProfileAction>,   // Optional observation profile emit or verify action.
    },
}

pub(super) fn parse_arguments(
    arguments: &mut super::Arguments,
) -> Result<Option<InspectTerminalArguments>, String> {
    let mut help = false;
    let mut machine = None;
    let mut root_path = None;
    let mut target_name = None;
    let mut artifact_path = None;
    let mut profile = None;
    let mut max_psi_input_bytes = None;
    let mut output = None;
    while let Some(argument) = arguments.next_argument() {
        match argument.to_str() {
            Some(flag @ ("--emit-observation-profile" | "--verify-observation-profile")) => {
                if profile.is_some() {
                    return Err("choose one observation profile action".into());
                }
                let path = PathBuf::from(super::take_value(arguments, flag)?);
                profile = Some(if flag == "--emit-observation-profile" {
                    ProfileAction::Emit(path)
                } else {
                    ProfileAction::Verify(path)
                });
            }
            Some("--max-psi-input-bytes") => super::parse_byte_limit(
                arguments,
                "--max-psi-input-bytes",
                &mut max_psi_input_bytes,
            )?,
            Some(flag @ "--help") => super::set_flag(&mut help, flag)?,
            Some(flag @ ("--output" | "--artifact")) => {
                let slot = if flag == "--output" {
                    &mut output
                } else {
                    &mut artifact_path
                };
                super::set_once(slot, flag, || {
                    super::take_value(arguments, flag).map(PathBuf::from)
                })?;
            }
            Some(flag @ ("--machine" | "--target")) => {
                let slot = if flag == "--machine" {
                    &mut machine
                } else {
                    &mut target_name
                };
                super::set_once(slot, flag, || super::take_text(arguments, flag))?;
            }
            _ => super::positional(argument, &mut root_path, |path| Ok(PathBuf::from(path)))?,
        }
    }
    if help {
        return Ok(None);
    }
    match artifact_path {
        Some(path)
            if root_path.is_none()
                && machine.is_none()
                && target_name.is_none()
                && output.is_none() =>
        {
            Ok(Some(InspectTerminalArguments::Artifact {
                path,
                max_psi_input_bytes,
                profile,
            }))
        }
        Some(_) => Err("--artifact cannot be combined with source inspection arguments".into()),
        None if profile.is_some() => {
            Err("observation profile inspection requires --artifact".into())
        }
        None if max_psi_input_bytes.is_some() => {
            Err("--max-psi-input-bytes requires --artifact for Psi inspection".into())
        }
        None => {
            let root_path = root_path.ok_or_else(|| "missing root Omega source path".to_owned())?;
            if root_path
                .extension()
                .is_some_and(|extension| extension.eq_ignore_ascii_case("psi"))
            {
                return Err(
                    "inspect a saved .psi artifact with omega psi inspect --artifact <file>".into(),
                );
            }
            Ok(Some(InspectTerminalArguments::Source {
                machine: machine.ok_or_else(|| "missing --machine <qualified>".to_owned())?,
                root_path,
                target_name,
                output,
            }))
        }
    }
}
