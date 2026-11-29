//! Issued selected-form encoding records produced by stage 11 and consumed by stage 12.
#![forbid(unsafe_code)]

pub mod entries;

use encoded_body_issuer::EncodingIssuer;

/// The encoded program and body contracts issued by selected-form encoding.
/// Only stage 11 holds the issuer capability needed to construct it.
///
/// ```compile_fail,E0308
/// fn bypass(
///     current: machine_code::EncodedMachineProgram,
///     contracts: machine_code::layout::EncodedBodyContracts<()>,
/// ) {
///     let _ = encoded_body::EncodedFunctionBody::from_encoding((), current, contracts);
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedFunctionBody<Contracts> {
    current: machine_code::EncodedMachineProgram,
    contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
}

impl<Contracts> EncodedFunctionBody<Contracts> {
    pub fn from_encoding(
        _issuer: EncodingIssuer,
        current: machine_code::EncodedMachineProgram,
        contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
    ) -> Self {
        Self { current, contracts }
    }

    pub fn into_parts(
        self,
    ) -> (
        machine_code::EncodedMachineProgram,
        machine_code::layout::EncodedBodyContracts<Contracts>,
    ) {
        (self.current, self.contracts)
    }

    pub fn current(&self) -> &machine_code::EncodedMachineProgram {
        &self.current
    }
}
