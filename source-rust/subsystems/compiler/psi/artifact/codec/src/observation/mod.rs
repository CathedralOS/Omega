//! Reconstruct the selected observer directly from a closed Psi module.
//! The receiver compares the entire canonical encoding. It never allocates
//! tables using counts from a supplied profile.
mod schema;
mod sites;

use crate::ClosedTerminalModule;
use psi_declaration_encoding::wire::Writer;
use terminal_psi::{
    StructuralAccess, TargetMachineCallable, TerminalMachine, TerminalMachineResult,
};

const DOMAIN: &[u8] = b"omega.terminal.observation-profile.v2";

impl ClosedTerminalModule {
    /// Derive TerminalTraceV1 from the same immutable module that owns the
    /// semantic fingerprint. This operation does not authorize execution.
    pub fn observation_profile(&self) -> Result<Vec<u8>, String> {
        let mut profile = Vec::new();
        self.visit_observation_rows(|bytes| {
            profile.extend_from_slice(bytes);
            Ok(())
        })?;
        Ok(profile)
    }

    /// Compare rows as they are derived. A verifier never needs to retain a
    /// second copy of the profile or read a length from the supplied bytes.
    pub fn verify_observation_profile(&self, mut supplied: &[u8]) -> Result<(), String> {
        const MISMATCH: &str = "observation profile differs from the canonical module observer";
        self.visit_observation_rows(|row| {
            supplied = supplied.strip_prefix(row).ok_or(MISMATCH)?;
            Ok(())
        })?;
        if !supplied.is_empty() {
            return Err(MISMATCH.into());
        }
        Ok(())
    }

    fn visit_observation_rows(
        &self,
        mut emit: impl FnMut(&[u8]) -> Result<(), String>,
    ) -> Result<(), String> {
        // Local construction checks the encoding. Receiving the bytes additionally
        // checks the structural foundation that identifies each observable site.
        let reopened;
        let closed = if self.load_account().is_some() {
            self
        } else {
            reopened =
                Self::from_semantic_bytes(self.semantic_bytes()).map_err(|err| err.to_string())?;
            &reopened
        };
        let module = closed.module();
        if module.identities.invocation_scope().is_some() {
            return Err("observation profile requires a portable Psi module".into());
        }
        let Some(TargetMachineCallable::Machine(id)) = module.entry else {
            return Err("observation profile requires an executable entry".into());
        };
        let entry = module
            .machine(id)
            .ok_or("observation profile entry is absent")?;
        let identity = closed.identity();
        let commitment = identity.program_fingerprint.as_bytes();
        if commitment == &[0; 32] {
            return Err("observation profile requires a nonzero module commitment".into());
        }
        let mut out = Writer::default();
        out.bytes(DOMAIN);
        out.u16(2);
        out.u16(identity.vocabulary_marker.get());
        out.bytes(commitment);
        encode_root(&mut out, entry)?;
        emit(&out.finish())?;
        sites::encode_sites(module, &mut emit)
    }
}

fn count(out: &mut Writer, len: usize) -> Result<(), String> {
    out.len("observation rows", len)
        .map_err(|err| err.to_string())
}

fn encode_root(out: &mut Writer, entry: &TerminalMachine) -> Result<(), String> {
    count(out, 1)?;
    out.u8(1);
    out.id(entry.id);
    schema::arguments(
        out,
        &entry.parameter_order,
        entry.parameters.iter().map(|p| p.scalar_type),
        &entry.structural_parameters,
    )?;
    match &entry.result {
        TerminalMachineResult::Unit => out.u8(1),
        TerminalMachineResult::Scalar(result) => {
            out.u8(2);
            schema::scalar(out, result.scalar_type)?;
        }
        TerminalMachineResult::Structural(result) => {
            out.u8(3);
            schema::structural(
                out,
                result.structural_type,
                result.multiplicity,
                StructuralAccess::Owned,
                &result.qualifications,
                &result.projected_qualifications,
            )?;
        }
    }
    Ok(())
}
