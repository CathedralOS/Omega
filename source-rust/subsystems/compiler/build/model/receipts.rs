// Completed Build evaluation receipts read by source settlement and native
// planning.
//
// We capture the accepted Terminal Psi program identity, observed dependency
// preparations, path-independent observation digest, and actual invocation usage
// counters in `NativeBuildEvaluation`, and pair it with resolved binding metadata
// in `NativeBindingMaterialization`. `identity_digest` hashes the code identity,
// dependency preparations, invocation-local counters, and observation digest under
// `omega.native-build-evaluation.v3\0`.

// Receipts carry no package resolver, source tree, symbol table handle, or
// execution capability. `identity_digest` deliberately excludes aggregate sponsor
// ceilings and session peaks so concurrent package billing cannot perturb a
// provider's semantic identity.

// Unit tests for encoding, usage validation, and identity sensitivity live in
// `receipts/tests.rs`.

mod dependencies;
#[cfg(test)]
mod tests;
pub use dependencies::DependencyPreparations;
use record_storage::Record;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBuildEvaluation {
    pub terminal_code: psi_program_identity::TerminalPsiIdentity, // Exact checked Terminal Psi program executed.
    pub usage: crate::contracts::BuildEvaluationUsage, // Validated on construction and deserialization.
    pub observation_digest: [u8; 32], // Path-independent digest of `BuildObservationSummary`.
    pub dependency_preparations: Arc<DependencyPreparations>, // Ordered dependency preparations observed during the run.
}

impl NativeBuildEvaluation {
    pub fn from_execution(
        terminal_code: psi_program_identity::TerminalPsiIdentity,
        dependency_preparations: Arc<DependencyPreparations>,
        usage: crate::contracts::BuildEvaluationUsage,
        observation_digest: [u8; 32],
    ) -> Result<Self, String> {
        let receipt = Self {
            dependency_preparations,
            terminal_code,
            usage,
            observation_digest,
        };
        receipt.validate()?;
        Ok(receipt)
    }

    pub fn validate(&self) -> Result<(), String> {
        self.usage
            .validate()
            .map_err(|reason| format!("native Build evaluation usage: {reason:?}"))
    }

    pub fn identity_digest(&self) -> [u8; 32] {
        // @Volatile: changing the domain tag or field order below invalidates
        // cached native Build evaluation identities.
        let mut digest =
            wire::digest_encoder::DomainDigestEncoder::new(b"omega.native-build-evaluation.v3\0");
        self.dependency_preparations.write_identity(&mut digest);
        digest.raw(&self.terminal_code.vocabulary_marker.get().to_le_bytes());
        digest.raw(self.terminal_code.program_fingerprint.as_bytes());
        let usage = &self.usage;
        digest.raw(&usage.usage_schema_version.to_le_bytes());
        digest.raw(&usage.step_schedule_marker.to_le_bytes());
        let crate::contracts::EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule,
            storage_schedule,
        } = usage.measurement;
        digest.raw(&work_schedule.marker().to_le_bytes());
        digest.raw(&storage_schedule.marker().to_le_bytes());
        for counter in [
            usage.invocation_work_budget,
            usage.work_units,
            usage.build_log_bytes,
            usage.filesystem_operation_attempts,
            usage.peak_live_storage_cells,
            usage.peak_live_payload_bytes,
            usage.result_storage_cells,
            usage.result_payload_bytes,
        ] {
            digest.u64(counter);
        }
        digest.raw(&self.observation_digest);
        digest.finish()
    }
}

// @Volatile: fixed wire tag distinguishing this receipt layout before variable
// fields; bump alongside `Record` encode/decode layout changes.
const EVALUATION_RECORD_TAG: u32 = u32::from_le_bytes(*b"BER3");

impl Record for NativeBuildEvaluation {
    fn write(
        &self,
        output_record_writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output_record_writer.record(|output_record_writer| {
            self.terminal_code.write(output_record_writer)?;
            EVALUATION_RECORD_TAG.write(output_record_writer)?;
            self.usage.write(output_record_writer)?;
            self.observation_digest.write(output_record_writer)?;
            self.dependency_preparations.write(output_record_writer)
        })
    }

    fn read<C>(
        input: &mut record_storage::RecordReader<'_, C>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let code = psi_program_identity::TerminalPsiIdentity::read(input)?;
            if u32::read(input)? != EVALUATION_RECORD_TAG {
                return Err(input.error("unrecognized Build evaluation receipt"));
            }
            let usage = crate::contracts::BuildEvaluationUsage::read(input)?;
            let observations = <[u8; 32]>::read(input)?;
            let preparations = Arc::<DependencyPreparations>::read(input)?;
            Self::from_execution(code, preparations, usage, observations)
                .map_err(|_| input.error("invalid native Build execution receipt"))
        })
    }
}

/// The value and receipt of a completed native-binding invocation. Source
/// settlement joins its requirement first; native consumers receive no symbol
/// table handle, source span, or declaration lookup capability.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct NativeBindingMaterialization {
    pub requirement_identity: Box<str>,
    pub service_declaration: [u8; 32],
    pub target: Box<str>,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub producer_identity: Box<str>,
    pub supplier_package: semantic_vocabulary::PackageKeyIdentity,
    pub source_occurrence_digest: [u8; 32],
    pub evaluation: std::sync::Arc<NativeBuildEvaluation>,
}
