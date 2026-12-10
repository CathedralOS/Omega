use mathematical_kernel::{Budget, Context, Signature, Term, infer_sort, weak_head_normalize};
use semantic_vocabulary::{MathematicalArgument, ScalarTerm};
use terminal_psi::{ErasedProofFormal, TerminalModule};

use super::{MathematicalProofActualError as Error, mathematical_carrier_key};

pub(crate) fn prepare(
    module: &TerminalModule,
    caller: &[ErasedProofFormal],
    expected: &TerminalModule,
    trusted_caller: &[ErasedProofFormal],
    proof_evidence: &[u8],
    arguments: &[MathematicalArgument],
    expected_result_key: &[u8],
    slot: &super::slots::Slot<'_>,
    trusted_slot: &super::slots::Slot<'_>,
    budget: &mut Budget,
) -> Result<crate::DecodedMathematicalProofEvidence, Error> {
    if arguments.is_empty() {
        return Err(Error::SourceCarrierMismatch);
    }
    let mut decoded =
        crate::decode_mathematical_proof_evidence(proof_evidence).map_err(Error::Wire)?;
    if decoded.proof_evidence.level_arity != 0 || !decoded.proof_evidence.context.is_empty() {
        return Err(Error::OpenContext);
    }
    let signature = Signature::from_declarations(decoded.proof_evidence.signature.clone());
    let mut result = decoded.proof_evidence.expected;
    for argument in arguments {
        let carrier = match argument {
            MathematicalArgument::Formal { position } => {
                let source = caller
                    .get(*position as usize)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let trusted = trusted_caller
                    .get(*position as usize)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let identity = expected
                    .identities
                    .text(trusted.type_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or(Error::SourceCarrierMismatch)?;
                if module.identities.text(source.type_identity) != Some(identity) {
                    return Err(Error::SourceCarrierMismatch);
                }
                let carrier = expected
                    .types
                    .mathematical_carriers
                    .iter()
                    .find(|row| row.type_identity == trusted.type_identity)
                    .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = module
                    .types
                    .mathematical_carriers
                    .iter()
                    .find(|row| row.type_identity == source.type_identity)
                    .ok_or(Error::KernelCarrierMismatch)?;
                if actual_carrier.carrier_key != carrier.carrier_key {
                    return Err(Error::KernelCarrierMismatch);
                }
                carrier
            }
            MathematicalArgument::Scalar {
                type_identity,
                term,
            } => {
                let ScalarTerm::Value { id, scalar_type } = term else {
                    return Err(Error::SourceCarrierMismatch);
                };
                for scope in [slot, trusted_slot] {
                    let mut found = false;
                    for value in scope.owner.parameters.iter().chain(&scope.block.parameters) {
                        if value.id == *id {
                            if value.scalar_type != *scalar_type {
                                return Err(Error::SourceCarrierMismatch);
                            }
                            found = true;
                        }
                    }
                    if !found {
                        return Err(Error::SourceCarrierMismatch);
                    }
                }
                let carrier = expected
                    .types
                    .mathematical_carriers
                    .iter()
                    .find(|row| {
                        expected.identities.text(row.type_identity) == Some(type_identity.as_str())
                    })
                    .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = module
                    .types
                    .mathematical_carriers
                    .iter()
                    .find(|row| {
                        module.identities.text(row.type_identity) == Some(type_identity.as_str())
                    })
                    .ok_or(Error::KernelCarrierMismatch)?;
                if actual_carrier.carrier_key != carrier.carrier_key {
                    return Err(Error::KernelCarrierMismatch);
                }
                carrier
            }
        };
        let function = weak_head_normalize(&mut decoded.arena, &signature, result, budget)
            .map_err(Error::Kernel)?;
        let Term::Pi { domain, codomain } = decoded.arena.get(function) else {
            return Err(Error::KernelCarrierMismatch);
        };
        infer_sort(
            &mut decoded.arena,
            &Context::empty().with_signature(signature.clone()),
            domain,
            budget,
        )
        .map_err(Error::Kernel)?;
        let key = mathematical_carrier_key(
            &decoded.arena,
            &mathematical_kernel::MathematicalProofEvidence {
                term: domain,
                expected: domain,
                ..decoded.proof_evidence.clone()
            },
        )
        .map_err(Error::Wire)?;
        if key != carrier.carrier_key {
            return Err(Error::KernelCarrierMismatch);
        }
        result = codomain;
    }
    infer_sort(
        &mut decoded.arena,
        &Context::empty().with_signature(signature.clone()),
        result,
        budget,
    )
    .map_err(Error::Kernel)?;
    let key = mathematical_carrier_key(
        &decoded.arena,
        &mathematical_kernel::MathematicalProofEvidence {
            term: result,
            expected: result,
            ..decoded.proof_evidence.clone()
        },
    )
    .map_err(Error::Wire)?;
    if key != expected_result_key {
        return Err(Error::KernelCarrierMismatch);
    }
    Ok(decoded)
}
