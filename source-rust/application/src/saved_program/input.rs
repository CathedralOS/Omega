// Reads saved Psi bytes under optional host size limits and admits them either as host-pinned trusted artifacts or for contained interpretation.
use diagnostics::Diagnostic;

/// The receiving host may bound the encoded bytes before any Psi decoding.
pub(crate) fn read_artifact(
    path: &std::path::Path,
    max_bytes: Option<u64>,
) -> std::io::Result<Vec<u8>> {
    use std::io::{Error, ErrorKind, Read};
    let mut file = std::fs::File::open(path)?;
    if let Some(limit) = max_bytes {
        let exceeded = || {
            Error::new(
                ErrorKind::FileTooLarge,
                format!("saved Psi exceeds the host input limit of {limit} bytes"),
            )
        };
        let file_len = file.metadata()?.len();
        if file_len > limit {
            return Err(exceeded());
        }
        let mut bytes = Vec::with_capacity(usize::try_from(file_len).unwrap_or(0));
        // The file can grow after metadata was read. A stream may report no length.
        file.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
        if bytes.len() as u64 > limit {
            return Err(exceeded());
        }
        Ok(bytes)
    } else {
        let initial_capacity = file
            .metadata()
            .ok()
            .and_then(|meta| usize::try_from(meta.len()).ok())
            .unwrap_or(0);
        let mut bytes = Vec::with_capacity(initial_capacity);
        file.read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

/// Open saved Psi for `omega run`. With `--trusted-artifact` the host vouches
/// for the producer of that exact manifest; without it the program is admitted
/// only for contained interpretation.
pub(crate) fn open_run_program(
    path: &std::path::Path,
    trusted_artifact: Option<&str>,
    max_input_bytes: Option<u64>,
) -> Result<psi_authorization::AdmittedTerminalArtifact, Vec<Diagnostic>> {
    if trusted_artifact.is_some() {
        return open_trusted_program(path, trusted_artifact, max_input_bytes).map(Into::into);
    }
    let artifact = decode(path, max_input_bytes)?;
    psi_authorization::admit_contained_interpretation(std::sync::Arc::new(artifact))
        .map(Into::into)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason.to_string())
                    .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
            ]
        })
}

fn decode(
    path: &std::path::Path,
    max_input_bytes: Option<u64>,
) -> Result<terminal_codec::CanonicalTerminalArtifact, Vec<Diagnostic>> {
    let bytes = read_artifact(path, max_input_bytes).map_err(|error| {
        vec![
            Diagnostic::error(format!(
                "cannot read Psi artifact {}: {error}",
                path.display()
            ))
            .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
        ]
    })?;
    let limits = terminal_codec::PsiLoadLimits {
        max_input_bytes,
        ..Default::default()
    };
    terminal_codec::CanonicalTerminalArtifact::from_bytes_within(&bytes, limits).map_err(|error| {
        let reason = if error.is_resource_refusal() {
            "saved Psi exceeds the host's load limits"
        } else {
            "cannot inspect Psi artifact"
        };
        vec![
            Diagnostic::error(format!("{reason}: {error}"))
                .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
        ]
    })
}

pub(crate) fn open_trusted_program(
    path: &std::path::Path,
    trusted_artifact: Option<&str>,
    max_input_bytes: Option<u64>,
) -> Result<psi_authorization::AuthorizedTerminalArtifact, Vec<Diagnostic>> {
    let expected = trusted_artifact.ok_or_else(|| vec![Diagnostic::error("saved Psi execution requires --trusted-artifact with the manifest identity supplied by the trusted producer").with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid)])?;
    let artifact = decode(path, max_input_bytes)?;
    if artifact.manifest().identity().to_string() != expected {
        return Err(vec![
            Diagnostic::error(
                "saved Psi manifest differs from the artifact authorized by this host",
            )
            .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
        ]);
    }
    let producer = psi_authorization::HostProducerTrust::accept(
        "trusted producer of the host-pinned artifact",
    );
    psi_authorization::authorize_terminal_artifact(std::sync::Arc::new(artifact), Some(&producer))
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason.to_string())
                    .with_refusal_kind(diagnostics::CliRefusalKind::SavedProgramInvalid),
            ]
        })
}
