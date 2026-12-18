// Verifies `ProofTerm::MathematicalApplication` arguments by peeling Pi domains against source and kernel carriers before batch replay.

use mathematical_kernel::{Budget, Context, Signature, Term, infer_sort, weak_head_normalize};
use semantic_vocabulary::{MathematicalArgument, ScalarTerm};
use terminal_psi::{
    ErasedProofFormal, TerminalIdentityIndex, TerminalMathematicalCarrier, TerminalModule,
};

use super::{MathematicalProofActualError as Error, mathematical_carrier_key};

fn find_carrier_by_type_identity(
    carriers: &[TerminalMathematicalCarrier],
    sorted: bool,
    type_identity: TerminalIdentityIndex,
) -> Option<&TerminalMathematicalCarrier> {
    if sorted {
        let pos = carriers.partition_point(|row| row.type_identity < type_identity);
        carriers
            .get(pos)
            .filter(|row| row.type_identity == type_identity)
    } else {
        carriers
            .iter()
            .find(|row| row.type_identity == type_identity)
    }
}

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
    let expected_carriers = expected.types.mathematical_carriers.as_slice();
    let actual_carriers = module.types.mathematical_carriers.as_slice();
    let expected_carriers_sorted =
        expected_carriers.len() > 8 && expected_carriers.is_sorted_by_key(|row| row.type_identity);
    let actual_carriers_sorted =
        actual_carriers.len() > 8 && actual_carriers.is_sorted_by_key(|row| row.type_identity);
    let context = Context::empty().with_signature(Signature::from_declarations(
        decoded.proof_evidence.signature.clone(),
    ));
    let original_term = decoded.proof_evidence.term;
    let original_expected = decoded.proof_evidence.expected;
    let mut result = original_expected;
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
                let carrier = find_carrier_by_type_identity(
                    expected_carriers,
                    expected_carriers_sorted,
                    trusted.type_identity,
                )
                .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = find_carrier_by_type_identity(
                    actual_carriers,
                    actual_carriers_sorted,
                    source.type_identity,
                )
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
                let carrier = expected_carriers
                    .iter()
                    .find(|row| {
                        expected.identities.text(row.type_identity) == Some(type_identity.as_str())
                    })
                    .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = actual_carriers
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
        let function = weak_head_normalize(&mut decoded.arena, context.signature(), result, budget)
            .map_err(Error::Kernel)?;
        let Term::Pi { domain, codomain } = decoded.arena.get(function) else {
            return Err(Error::KernelCarrierMismatch);
        };
        // Temporarily point both `term` and `expected` at the peeled domain so
        // `mathematical_carrier_key` hashes the domain type under this exact signature.
        infer_sort(&mut decoded.arena, &context, domain, budget).map_err(Error::Kernel)?;
        decoded.proof_evidence.term = domain;
        decoded.proof_evidence.expected = domain;
        let key = mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence)
            .map_err(Error::Wire)?;
        if key != carrier.carrier_key {
            return Err(Error::KernelCarrierMismatch);
        }
        result = codomain;
    }
    infer_sort(&mut decoded.arena, &context, result, budget).map_err(Error::Kernel)?;
    decoded.proof_evidence.term = result;
    decoded.proof_evidence.expected = result;
    let key =
        mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence).map_err(Error::Wire)?;
    if key != expected_result_key {
        return Err(Error::KernelCarrierMismatch);
    }
    decoded.proof_evidence.term = original_term;
    decoded.proof_evidence.expected = original_expected;
    Ok(decoded)
}

#[cfg(test)]
mod tests {
    use super::find_carrier_by_type_identity;
    use terminal_psi::{TerminalIdentityIndex, TerminalMathematicalCarrier};

    #[test]
    fn carrier_lookup_handles_sorted_duplicates_and_unsorted_fallback() {
        let mut carriers: Vec<TerminalMathematicalCarrier> = (0..12u32)
            .map(|index| TerminalMathematicalCarrier {
                type_identity: TerminalIdentityIndex(index * 2 + 10),
                carrier_key: vec![index as u8],
            })
            .collect();
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(10))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(32))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[11u8][..])
        );
        assert!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(11)).is_none()
        );

        carriers[4].type_identity = carriers[3].type_identity;
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, carriers[3].type_identity)
                .map(|row| row.carrier_key.as_slice()),
            Some(&[3u8][..])
        );

        carriers.swap(0, 11);
        assert_eq!(
            find_carrier_by_type_identity(&carriers, false, TerminalIdentityIndex(10))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
    }
}
