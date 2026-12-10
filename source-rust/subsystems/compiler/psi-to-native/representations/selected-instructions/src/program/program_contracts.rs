//! Facts object publication needs after instruction selection has finished.
//!
//! Preparation owns the ordered ABI rows. Selection shares that immutable
//! slice and the sealed storage geometry; later native forms retain this
//! contract chunk rather than reopening the prepared program. The metadata
//! commitment is derived here once, never supplied by a caller.

use std::sync::{Arc, OnceLock};

use semantic_vocabulary::MachineId;
use target::TargetProfile;
use target_vocabulary::function_abi::LegalizedFunctionAbi;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramContracts {
    pub borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts,
    profile: Option<TargetProfile>,
    function_abis: Arc<[LegalizedFunctionAbi]>,
    publication: target_vocabulary::NativePublicationFacts,
    execution: Option<target_vocabulary::NativeExecutionFacts>,
    allow_opportunistic_vector_registers: bool,
    proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    metadata_identity: [u8; 32],
}

impl SelectedProgramContracts {
    pub fn new(
        borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts,
        profile: Option<TargetProfile>,
        function_abis: Arc<[LegalizedFunctionAbi]>,
        publication: target_vocabulary::NativePublicationFacts,
        execution: Option<target_vocabulary::NativeExecutionFacts>,
    ) -> Result<Self, &'static str> {
        if function_abis
            .windows(2)
            .any(|rows| rows[0].machine >= rows[1].machine)
        {
            return Err("function ABI rows are unordered or repeated");
        }
        if publication.functions().len() != function_abis.len()
            || publication
                .functions()
                .iter()
                .zip(function_abis.iter())
                .any(|(source, abi)| source.machine != abi.machine)
        {
            return Err("publication functions differ from the ABI roster");
        }
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.selected-program-publication-metadata.v1\0",
        );
        match profile {
            None => digest.byte(0),
            Some(profile) => {
                digest.byte(1);
                let identity = profile.identity().as_str().as_bytes();
                digest.raw(&(identity.len() as u64).to_le_bytes());
                digest.raw(identity);
            }
        }
        digest.raw(&(function_abis.len() as u64).to_le_bytes());
        let mut row_bytes = Vec::new();
        for abi in function_abis.iter() {
            if abi.entry_scalar_codecs.len() != abi.call_plan.parameters.len() {
                return Err("function ABI entry conversions have another parameter count");
            }
            for (placement, codec) in abi
                .call_plan
                .parameters
                .iter()
                .zip(&abi.entry_scalar_codecs)
            {
                let valid = if placement.shape.class
                    == calling_conventions::ValueClass::BorrowedScalarReference
                {
                    codec.is_none_or(|word| runtime_abi::ScalarStorageCodec::decode(word).is_some())
                } else {
                    *codec == Some(0)
                };
                if !valid {
                    return Err("function ABI has an incompatible entry conversion");
                }
            }
            if abi.scalar_values().any(|value| {
                semantic_vocabulary::ClosedScalarType::try_from(value.scalar_type).is_err()
            }) {
                return Err("function ABI contains an unclosed scalar type");
            }
            row_bytes.clear();
            target_vocabulary::identity::function_abi::encode_function_abi(&mut row_bytes, abi);
            digest.raw(&row_bytes);
        }
        if function_abis.is_empty() != execution.is_none() {
            return Err("execution context differs from the function ABI roster");
        }
        if let Some(facts) = &execution
            && function_abis
                .binary_search_by_key(&facts.roots().entry, |row| row.machine)
                .is_err()
        {
            return Err("execution context entry has no current function ABI");
        }
        Ok(Self {
            borrowed_storage_layouts,
            profile,
            function_abis,
            publication,
            execution,
            allow_opportunistic_vector_registers: true,
            proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges::empty(),
            metadata_identity: digest.finish(),
        })
    }

    pub fn with_proved_value_ranges(
        mut self,
        proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    ) -> Self {
        self.proved_value_ranges = proved_value_ranges;
        self
    }

    pub const fn proved_value_ranges(
        &self,
    ) -> &operation_evidence::value_ranges::ProvedValueRanges {
        &self.proved_value_ranges
    }

    pub const fn with_opportunistic_vector_registers(mut self, allowed: bool) -> Self {
        self.allow_opportunistic_vector_registers = allowed;
        self
    }

    pub const fn allows_opportunistic_vector_registers(&self) -> bool {
        self.allow_opportunistic_vector_registers
    }

    pub const fn profile(&self) -> Option<TargetProfile> {
        self.profile
    }

    pub fn function_abis(&self) -> &Arc<[LegalizedFunctionAbi]> {
        &self.function_abis
    }

    pub fn function_abi(&self, machine: MachineId) -> Option<&LegalizedFunctionAbi> {
        self.function_abis
            .binary_search_by_key(&machine, |row| row.machine)
            .ok()
            .map(|index| &self.function_abis[index])
    }

    pub const fn publication(&self) -> &target_vocabulary::NativePublicationFacts {
        &self.publication
    }

    pub const fn execution(&self) -> Option<&target_vocabulary::NativeExecutionFacts> {
        self.execution.as_ref()
    }

    /// Bind every publication field using only fixed-size commitments. Layout
    /// replacement remains visible without rehashing either roster's body.
    pub fn identity_bytes(&self) -> [u8; 32] {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.selected-program-contracts.v3\0",
        );
        digest.raw(&self.borrowed_storage_layouts.identity_bytes());
        digest.raw(&self.metadata_identity);
        digest.raw(&self.publication.identity_bytes());
        match &self.execution {
            None => digest.byte(0),
            Some(facts) => {
                digest.byte(1);
                digest.raw(&facts.identity_bytes());
            }
        }
        digest.byte(u8::from(self.allow_opportunistic_vector_registers));
        digest.finish()
    }
}

impl Default for SelectedProgramContracts {
    fn default() -> Self {
        static EMPTY: OnceLock<SelectedProgramContracts> = OnceLock::new();
        EMPTY
            .get_or_init(|| {
                Self::new(
                    Default::default(),
                    None,
                    Arc::from([]),
                    Default::default(),
                    None,
                )
                .expect("the empty ABI and publication rosters are ordered")
            })
            .clone()
    }
}

#[cfg(test)]
mod tests;
