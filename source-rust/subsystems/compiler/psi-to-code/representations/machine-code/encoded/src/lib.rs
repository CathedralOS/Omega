#![deny(clippy::wildcard_enum_match_arm)]
// We transport the encoded machine program, `EncodedBodyContracts`, and shared fixed-activation
// routines issued by stage 11 (selected-form encoding) into stage 12. Construction is gated on
// `EncodingIssuer` from `issuer` so downstream stages cannot fabricate unverified machine code.
//
// Scope boundary: this crate only carries issued encoded bodies and entries across the
// stage 11 to stage 12 boundary. Instruction encoding and relocation resolution belong to the
// pipeline stages.
#![forbid(unsafe_code)]

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

pub mod entries;

use crate::issuer::EncodingIssuer;

/// The encoded program, encoded fixed-activation routines, and body contracts
/// issued by selected-form encoding. Only stage 11 holds the issuer capability
/// needed to construct it.
///
/// ```compile_fail,E0308
/// fn bypass(
///     current: machine_code::EncodedMachineProgram,
///     contracts: machine_code::layout::EncodedBodyContracts<()>,
/// ) {
///     let _ = encoded_body::EncodedFunctionBody::from_encoding(
///         (),
///         current,
///         contracts,
///         std::sync::Arc::from([]),
///     );
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedFunctionBody<Contracts> {
    current: machine_code::EncodedMachineProgram,
    contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
    fixed_activations: std::sync::Arc<[entries::IssuedFixedActivationCall]>,
}

impl<Contracts> EncodedFunctionBody<Contracts> {
    pub const fn from_encoding(
        _issuer: EncodingIssuer,
        current: machine_code::EncodedMachineProgram,
        contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
        fixed_activations: std::sync::Arc<[entries::IssuedFixedActivationCall]>,
    ) -> Self {
        Self {
            current,
            contracts,
            fixed_activations,
        }
    }

    pub fn into_parts(
        self,
    ) -> (
        machine_code::EncodedMachineProgram,
        machine_code::layout::EncodedBodyContracts<Contracts>,
        std::sync::Arc<[entries::IssuedFixedActivationCall]>,
    ) {
        (self.current, self.contracts, self.fixed_activations)
    }

    pub const fn current(&self) -> &machine_code::EncodedMachineProgram {
        &self.current
    }

    pub const fn contracts(&self) -> &machine_code::layout::EncodedBodyContracts<Contracts> {
        &self.contracts
    }

    pub fn fixed_activations(&self) -> &[entries::IssuedFixedActivationCall] {
        &self.fixed_activations
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoding_origin_is_copy_and_equal() {
        let encoding_origin = entries::encoding_origin(issuer::ENCODER);
        let copied_origin = encoding_origin;
        assert_eq!(encoding_origin, copied_origin);
    }
}
