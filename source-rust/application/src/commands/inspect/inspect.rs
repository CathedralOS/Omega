// Console adapter for `omega psi inspect`.
//
// For `omega psi inspect`, we either compile a source program and extract the
// requested machine's Terminal Psi module (`InspectTerminalArguments::Source`,
// optionally writing the encoded `PSITERM\0` artifact to `--output`), or
// decode an existing `.psi` file from disk (`InspectTerminalArguments::Artifact`,
// with optional `--max-psi-input-bytes` cap and observation profile emit/verify).
// In both cases we print `terminal_summary`, synchronization projection and
// control summaries, and the lowercase hex `program_fingerprint`.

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
            let exit = super::inspection_error_exit_status(&error, diagnostics);
            std::process::exit(exit);
        }
    };
    if let Some(path) = output {
        if let Err(error) =
            terminal_codec::admit_psi_publication(inspection.artifact.semantic_module())
        {
            eprintln!("cannot publish Psi artifact: {error}");
            std::process::exit(1);
        }
        if let Err(error) = std::fs::write(path, inspection.artifact.to_bytes()) {
            eprintln!("cannot write Psi artifact: {error}");
            std::process::exit(1);
        }
    }
    let module = inspection.artifact.semantic_module();
    let identity = inspection.artifact.view().identity();
    let fingerprint = std::fmt::from_fn(|formatter| {
        for byte in identity.program_fingerprint.as_bytes() {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    });
    match module
        .interfaces
        .installed_interrupt_registrations
        .as_slice()
    {
        [] => {}
        [registration] => {
            println!(
                "psi interrupt_installation count=1 entry={} machine={} operation={} vocabulary={} fingerprint={fingerprint}",
                crate::inspection::format_entry(module.entry),
                registration.machine.get(),
                registration.operation.get(),
                identity.vocabulary_marker.get(),
            );
            match compiler::installed_completion_contract(module, registration) {
                Ok(cases) => println!("psi interrupt_completion operands={cases}"),
                Err(reason) => {
                    eprintln!("cannot inspect installed completion contract: {reason}");
                    std::process::exit(1);
                }
            }
        }
        many => println!("psi interrupt_installation count={}", many.len()),
    }
    print!(
        "{}",
        terminal_summary(&selected, inspection.artifact.semantic_module())
    );
    println!(
        "{}",
        inspection
            .artifact
            .closed_module()
            .synchronization_projection()
    );
    println!(
        "{}",
        inspection
            .artifact
            .closed_module()
            .synchronization_control()
    );
    println!("psi program_fingerprint={fingerprint}");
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
                .filter(|parent_directory| !parent_directory.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let name = Path::new(path.file_name().ok_or("missing profile output file name")?);
            let refuse = |error| format!("cannot save observation profile: {error}");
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
