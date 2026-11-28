/*

Console adapter for `omega psi inspect`.

We either compile a source program and extract the requested machine's Terminal
Psi module (`InspectTerminalArguments::Source`, optionally writing the encoded
`PSITERM\0` artifact to `--output`), or decode an existing `.psi` file from
disk (`InspectTerminalArguments::Artifact`). In both cases we print the
human-readable `terminal_summary` followed by the lowercase hex
`program_fingerprint`.

The receiving host can limit the file read before decoding.

*/

use std::path::Path;

use crate::arguments::{InspectTerminalArguments, inspect::ProfileAction};
use crate::inspection::{
    InspectTerminalRequest, inspect_terminal, inspect_terminal_artifact, terminal_summary,
};

use crate::diagnostic_output::DiagnosticOutput;

pub(crate) fn run(arguments: InspectTerminalArguments, diagnostics: DiagnosticOutput) {
    let (selected, result, output) = match arguments {
        InspectTerminalArguments::Source {
            machine,
            root_path,
            target_name,
            output,
        } => {
            let request = InspectTerminalRequest {
                root_path,
                machine,
                target_name,
            };
            (request.machine.clone(), inspect_terminal(&request), output)
        }
        InspectTerminalArguments::Artifact {
            path,
            max_psi_input_bytes,
            profile,
        } => {
            let bytes = read_artifact_or_exit(&path, max_psi_input_bytes);
            let inspection = inspect_terminal_artifact(
                &bytes,
                terminal_codec::PsiLoadLimits {
                    max_input_bytes: max_psi_input_bytes,
                    ..Default::default()
                },
            );
            if let (Ok(inspection), Some(action)) = (&inspection, profile)
                && let Err(error) = inspect_profile(
                    inspection.artifact.view().closed_module(),
                    action,
                    max_psi_input_bytes,
                )
            {
                eprintln!("cannot inspect Psi observation profile: {error}");
                std::process::exit(1);
            }
            ("artifact".to_owned(), inspection, None)
        }
    };
    let inspection = match result {
        Ok(inspection) => inspection,
        Err(error) => {
            use crate::inspection::InspectTerminalError;
            match &error {
                InspectTerminalError::Diagnostics(rows) => {
                    eprintln!("{}", diagnostics.diagnostics(rows))
                }
                InspectTerminalError::Artifact(_) => eprintln!("{error}"),
            }
            std::process::exit(1);
        }
    };
    if let Some(path) = output
        && let Err(error) = std::fs::write(path, inspection.artifact.to_bytes())
    {
        eprintln!("cannot write Psi artifact: {error}");
        std::process::exit(1);
    }
    print!(
        "{}",
        terminal_summary(&selected, inspection.artifact.semantic_module())
    );
    print!("psi program_fingerprint=");
    for byte in inspection
        .artifact
        .view()
        .identity()
        .program_fingerprint
        .as_bytes()
    {
        print!("{byte:02x}");
    }
    println!();
}

fn read_artifact_or_exit(path: &Path, max_bytes: Option<u64>) -> Vec<u8> {
    crate::saved_program::input::read_artifact(path, max_bytes).unwrap_or_else(|error| {
        eprintln!("cannot read Psi artifact: {error}");
        std::process::exit(1);
    })
}

fn inspect_profile(
    module: &terminal_codec::ClosedTerminalModule,
    action: ProfileAction,
    max_bytes: Option<u64>,
) -> Result<(), String> {
    match action {
        ProfileAction::Emit(path) => {
            use platform_custody::record_file::{RecordFileLimits, RecordFileRoot};

            let bytes = module.observation_profile()?;
            let directory = path
                .parent()
                .filter(|dir| !dir.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let name = Path::new(path.file_name().ok_or("missing profile output file name")?);
            let refuse = |error| format!("cannot save {}: {error:?}", path.display());
            RecordFileRoot::open_directory(directory)
                .map_err(refuse)?
                .write_new(
                    name,
                    &bytes,
                    RecordFileLimits {
                        maximum_bytes: bytes.len(),
                    },
                )
                .map_err(refuse)
        }
        ProfileAction::Verify(path) => {
            let bytes = crate::saved_program::input::read_artifact(&path, max_bytes)
                .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            module.verify_observation_profile(&bytes)
        }
    }
}
