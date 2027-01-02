//! Target-neutral `chi-to-psi` driver: lowers admitted Chi into canonical
//! Terminal Psi, obtains the sole lowered-form checker verdict, and seals
//! checked programs into portable `PublishedPsi`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use std::fmt;
use std::sync::Arc;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::publish_checked_program;
use chi::{AdmittedChi, ChiOrigin};
use chi_admission::ReceivingEnvironment;
use chi_to_lowered_program::external_chi::{
    ChiOriginEntry, ChiOriginTable, ExternalChiLowerError, lower_admitted_chi,
};
use chi_wire::{ChiDecodeAndAdmitError, ChiDecodeLimits, decode_and_admit_chi};
use diagnostics::{Diagnostic, RefusalKind};
use lowered_program_to_checked_program::{PublicationJudgmentRequest, judge_publication};
use semantic_vocabulary::MachineId;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use terminal_codec::{CanonicalTerminalArtifact, TerminalPublication};

pub use checked_program as checked;
pub use checked_program_to_psi as publish;
pub use chi;
pub use chi_admission as admission;
pub use chi_internal as internal;
pub use chi_to_lowered_program as lower;
pub use chi_wire as wire;
pub use lowered_program_to_checked_program::{
    AutomaticDischargeMode, ProofSession, warm_integer_proof_prefix,
};
pub use lowered_source_publication;
pub use provider_choice_inputs;
pub use terminal_check_tables;

/// Published portable Psi artifact sealed after Stage 06 checking.
pub type PublishedPsi = Arc<CanonicalTerminalArtifact>;

/// Diagnostic emitted when external Chi admission, lowering, Stage 06 checking,
/// or Stage 07 publication refuses a module, preserving attributed `ChiOrigin`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChiCompileDiagnostic {
    pub message: String,
    pub refusal_kind: Option<RefusalKind>,
    pub origin: Option<ChiOrigin>,
    pub origin_tag: Option<String>,
    pub formatted: String,
}

impl ChiCompileDiagnostic {
    fn from_parts(
        message: String,
        refusal_kind: Option<RefusalKind>,
        origin_entry: Option<&ChiOriginEntry>,
    ) -> Self {
        let (origin, origin_tag, formatted) = match origin_entry {
            Some(entry) if !matches!(entry.origin, ChiOrigin::None) => {
                let location = entry.format_location();
                let formatted = format!("[{location}] {message}");
                (
                    Some(entry.origin),
                    entry.tag_text.as_deref().map(str::to_owned),
                    formatted,
                )
            }
            Some(_) | None => (None, None, message.clone()),
        };
        Self {
            message,
            refusal_kind,
            origin,
            origin_tag,
            formatted,
        }
    }

    fn from_lower_error(error: ExternalChiLowerError) -> Self {
        Self::from_parts(error.message.into_string(), None, error.origin.as_ref())
    }

    fn from_compiler_diagnostic(diagnostic: Diagnostic, origins: &ChiOriginTable) -> Self {
        let origin_entry = origins.resolve_optional_span(diagnostic.source_span);
        Self::from_parts(diagnostic.message, diagnostic.refusal_kind, origin_entry)
    }

    fn from_decode_and_admit_error(error: ChiDecodeAndAdmitError) -> Self {
        match error {
            ChiDecodeAndAdmitError::Wire(wire_err) => {
                Self::from_parts(format!("CHI wire decode failed: {wire_err}"), None, None)
            }
            ChiDecodeAndAdmitError::Admission(adm_err) => {
                let origin = (!matches!(adm_err.origin, ChiOrigin::None)).then_some(adm_err.origin);
                let message = format!(
                    "external Chi admission refused ({:?}, subject={})",
                    adm_err.rule, adm_err.subject_index
                );
                let formatted = match origin {
                    Some(ChiOrigin::GeneratorLocation {
                        guest_pc, op_index, ..
                    }) => format!("[guest_pc=0x{guest_pc:x} op#{op_index}] {message}"),
                    Some(ChiOrigin::SourceSpan {
                        file_id,
                        start_byte,
                        byte_len,
                    }) => format!("[source_file#{file_id}@{start_byte}+{byte_len}] {message}"),
                    Some(ChiOrigin::None) | None => message.clone(),
                };
                Self {
                    message,
                    refusal_kind: None,
                    origin,
                    origin_tag: None,
                    formatted,
                }
            }
        }
    }
}

impl fmt::Display for ChiCompileDiagnostic {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.formatted)
    }
}

/// Checked, published portable Psi artifact compiled from external `AdmittedChi`.
#[derive(Debug, Clone)]
pub struct ChiCompiledProgram {
    psi: PublishedPsi,
    entry: MachineId,
    machines: Box<[(Box<str>, MachineId)]>,
    public_machines: Box<[MachineId]>,
}

impl ChiCompiledProgram {
    /// Borrow the sealed, Stage-06-checked portable `PublishedPsi`.
    #[inline]
    pub fn psi(&self) -> &PublishedPsi {
        &self.psi
    }

    /// Consume this compiled program and return the owned `PublishedPsi`.
    #[inline]
    pub fn into_psi(self) -> PublishedPsi {
        self.psi
    }

    /// The entry `MachineId` in the published Psi module.
    #[inline]
    pub fn entry(&self) -> MachineId {
        self.entry
    }

    /// Look up a compiled local machine's `MachineId` by its declared Chi name.
    pub fn machine_id(&self, name: &str) -> Option<MachineId> {
        self.machines
            .iter()
            .find(|(machine_name, _)| machine_name.as_ref() == name)
            .map(|(_, machine_id)| *machine_id)
    }

    /// All `(name, MachineId)` pairs compiled in this Chi module.
    pub fn machines(&self) -> &[(Box<str>, MachineId)] {
        &self.machines
    }

    /// All public (`is_public == true`) `MachineId`s declared in this Chi module.
    pub fn public_machines(&self) -> &[MachineId] {
        &self.public_machines
    }
}

/// Compile a sealed external [`AdmittedChi`] through:
/// 1. Stage 00 (`00_chi-to-lowered-program`): shared lowering and storage elaboration.
/// 2. Stage 01 (`01_lowered-program-to-checked-program`): the **sole** soundness checker.
/// 3. Stage 02 (`02_checked-program-to-psi`): seals checked Terminal Psi into `PublishedPsi`.
///
/// Stage 06 checked Chi program prior to portable `PSITERM\0` wire publication.
pub struct CheckedChiProgram {
    checked: lowered_program_to_checked_program::CheckedPublication<TerminalCompilation>,
    origin_table: ChiOriginTable,
    entry: MachineId,
    machines: Box<[(Box<str>, MachineId)]>,
    public_machines: Box<[MachineId]>,
}

impl fmt::Debug for CheckedChiProgram {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CheckedChiProgram")
            .field("entry", &self.entry)
            .field("machines", &self.machines)
            .field("public_machines", &self.public_machines)
            .finish()
    }
}

impl CheckedChiProgram {
    /// Entry machine id in the checked program.
    #[inline]
    pub fn entry(&self) -> MachineId {
        self.entry
    }

    /// Look up a lowered local machine by its declared Chi name.
    pub fn machine_id(&self, name: &str) -> Option<MachineId> {
        self.machines
            .iter()
            .find(|(entry_name, _)| entry_name.as_ref() == name)
            .map(|(_, machine_id)| *machine_id)
    }

    /// Publish this Stage 06 checked program into portable `PublishedPsi` (`PSITERM\0`).
    pub fn publish(self) -> Result<ChiCompiledProgram, Vec<ChiCompileDiagnostic>> {
        let mut timings = CompileTimings::default();
        let mut produced = publish_checked_program(
            self.checked.program(),
            TerminalPublication::Portable,
            &mut timings,
        )
        .map_err(|diagnostics| {
            diagnostics
                .into_iter()
                .map(|diagnostic| {
                    ChiCompileDiagnostic::from_compiler_diagnostic(diagnostic, &self.origin_table)
                })
                .collect::<Vec<_>>()
        })?;

        // Publish machine export metadata ONLY for public Chi machines across
        // hosted native targets so `psi-to-code` and `component-description`
        // can export multi-method Chi modules without exposing private helpers.
        const HOSTED_TARGETS: [&str; 6] = [
            "linux_x86_64",
            "linux_arm64",
            "macos_arm64",
            "macos_x86_64",
            "windows_x86_64",
            "windows_arm64",
        ];
        for (machine_name, machine_id) in self.machines.iter() {
            if !self.public_machines.contains(machine_id) {
                continue;
            }
            for target_name in HOSTED_TARGETS {
                produced = produced.with_exported_machine(target_name, machine_name, *machine_id);
            }
        }

        let artifact = produced
            .into_portable_publication_retaining_evidence()
            .map_err(|error| {
                vec![ChiCompileDiagnostic::from_parts(
                    format!("failed to seal PublishedPsi publication metadata: {error}"),
                    None,
                    None,
                )]
            })?;

        Ok(ChiCompiledProgram {
            psi: Arc::new(artifact),
            entry: self.entry,
            machines: self.machines,
            public_machines: self.public_machines,
        })
    }
}

/// Lower an already-admitted [`AdmittedChi`] module through Stage 00 and verify
/// it through Stage 06 (`01_lowered-program-to-checked-program`, the sole
/// soundness checker), stopping before Stage 07 portable wire publication.
pub fn check_admitted_chi(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
) -> Result<CheckedChiProgram, Vec<ChiCompileDiagnostic>> {
    check_admitted_chi_with_session(admitted, environment, None)
}

/// Same as [`check_admitted_chi`], reusing an optional shared [`ProofSession`].
pub fn check_admitted_chi_with_session(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
    proof_session: Option<&ProofSession>,
) -> Result<CheckedChiProgram, Vec<ChiCompileDiagnostic>> {
    let lowered = lower_admitted_chi(admitted, environment)
        .map_err(|error| vec![ChiCompileDiagnostic::from_lower_error(error)])?;
    let origin_table = lowered.origin_table;
    let entry = lowered.entry;
    let machine_names = lowered.machine_names;
    let public_machines = lowered.public_machines;

    let compilation = TerminalCompilation::Prepared(PreparedCompilation::new(
        RootPurpose::Execution,
        lowered.elaboration,
    ));

    let (checked, _advisories) = judge_publication(
        compilation,
        PublicationJudgmentRequest {
            proof_session,
            ..PublicationJudgmentRequest::default()
        },
    )
    .map_err(|rejection| {
        rejection
            .into_diagnostics()
            .into_iter()
            .map(|diagnostic| {
                ChiCompileDiagnostic::from_compiler_diagnostic(diagnostic, &origin_table)
            })
            .collect::<Vec<_>>()
    })?;

    Ok(CheckedChiProgram {
        checked,
        origin_table,
        entry,
        machines: machine_names,
        public_machines,
    })
}

/// Any lowering or Stage 06 checking refusal fails closed before publication and
/// attributes the refusal to the preserved `ChiOrigin` (including guest PC,
/// op index, and tag for generator locations).
pub fn compile_admitted_chi(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
) -> Result<ChiCompiledProgram, Vec<ChiCompileDiagnostic>> {
    compile_admitted_chi_with_session(admitted, environment, None)
}

/// Same as [`compile_admitted_chi`], reusing an optional shared [`ProofSession`].
pub fn compile_admitted_chi_with_session(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
    proof_session: Option<&ProofSession>,
) -> Result<ChiCompiledProgram, Vec<ChiCompileDiagnostic>> {
    check_admitted_chi_with_session(admitted, environment, proof_session)?.publish()
}

/// Decode `CHI\0` Version 1 wire bytes, validate them through `chi-admission`,
/// and compile the resulting `AdmittedChi` through Stage 06 checking and
/// Stage 07 publication.
pub fn compile_chi_bytes(
    bytes: &[u8],
    environment: &ReceivingEnvironment,
) -> Result<ChiCompiledProgram, Vec<ChiCompileDiagnostic>> {
    compile_chi_bytes_with_limits(bytes, &ChiDecodeLimits::default(), environment, None)
}

/// Same as [`compile_chi_bytes`], with explicit [`ChiDecodeLimits`] and an
/// optional [`ProofSession`].
pub fn compile_chi_bytes_with_limits(
    bytes: &[u8],
    limits: &ChiDecodeLimits,
    environment: &ReceivingEnvironment,
    proof_session: Option<&ProofSession>,
) -> Result<ChiCompiledProgram, Vec<ChiCompileDiagnostic>> {
    let admitted = decode_and_admit_chi(bytes, limits, environment)
        .map_err(|error| vec![ChiCompileDiagnostic::from_decode_and_admit_error(error)])?;
    compile_admitted_chi_with_session(&admitted, environment, proof_session)
}
