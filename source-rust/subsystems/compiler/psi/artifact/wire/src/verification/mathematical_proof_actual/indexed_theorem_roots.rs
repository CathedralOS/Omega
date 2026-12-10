use std::collections::BTreeSet;

use mathematical_kernel::{
    Budget, proof_evidence_assumption_closure, verify_mathematical_proof_evidence_batch,
};
use terminal_psi::{TerminalIndexedTheorem, TerminalModule};

use crate::{
    MathematicalProofActualError as Error, decode_mathematical_proof_evidence,
    mathematical_carrier_key,
};

pub fn verify_indexed_theorem_roots(
    module: &TerminalModule,
    expected: &TerminalModule,
    mut grants: impl FnMut(&TerminalIndexedTheorem) -> Result<BTreeSet<u32>, Error>,
    budget: &mut Budget,
) -> Result<(), Error> {
    if module.proofs.indexed_theorems.len() != expected.proofs.indexed_theorems.len() {
        return Err(Error::KernelCarrierMismatch);
    }
    let mut matched = vec![false; expected.proofs.indexed_theorems.len()];
    let mut pending = Vec::new();
    for actual in &module.proofs.indexed_theorems {
        if actual.evidence_source_position as usize >= actual.source_contract.parameter_types.len()
            || module
                .identities
                .text(actual.type_identity)
                .is_none_or(str::is_empty)
            || module
                .identities
                .text(actual.source_contract.semantic_declaration)
                .is_none_or(str::is_empty)
            || module
                .identities
                .text(actual.source_contract.callable)
                .is_none_or(str::is_empty)
        {
            return Err(Error::SourceCarrierMismatch);
        }
        let candidates = expected
            .proofs
            .indexed_theorems
            .iter()
            .enumerate()
            .filter(|(_, row)| {
                actual.source_contract.same_identity_as(
                    &module.identities,
                    &row.source_contract,
                    &expected.identities,
                ) && actual.ensure_ordinal == row.ensure_ordinal
                    && actual.evidence_source_position == row.evidence_source_position
                    && module
                        .identities
                        .text(actual.type_identity)
                        .filter(|text| !text.is_empty())
                        == expected
                            .identities
                            .text(row.type_identity)
                            .filter(|text| !text.is_empty())
            })
            .collect::<Vec<_>>();
        let [(position, trusted)] = candidates.as_slice() else {
            return Err(Error::SourceCarrierMismatch);
        };
        if matched[*position] {
            return Err(Error::SourceCarrierMismatch);
        }
        matched[*position] = true;
        let decoded =
            decode_mathematical_proof_evidence(&actual.proof_evidence).map_err(Error::Wire)?;
        let expected_judgment =
            decode_mathematical_proof_evidence(&trusted.proof_evidence).map_err(Error::Wire)?;
        if !decoded.proof_evidence.context.is_empty()
            || !expected_judgment.proof_evidence.context.is_empty()
            || decoded.proof_evidence.level_arity != expected_judgment.proof_evidence.level_arity
        {
            return Err(Error::OpenContext);
        }
        if mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence).map_err(Error::Wire)?
            != mathematical_carrier_key(&expected_judgment.arena, &expected_judgment.proof_evidence)
                .map_err(Error::Wire)?
        {
            return Err(Error::KernelCarrierMismatch);
        }
        pending.push((decoded, actual, grants(trusted)?));
    }
    let judgments = pending
        .iter()
        .map(|(decoded, _, _)| (&decoded.arena, &decoded.proof_evidence))
        .collect::<Vec<_>>();
    verify_mathematical_proof_evidence_batch(&judgments, budget).map_err(Error::KernelBatch)?;
    for (decoded, actual, granted) in &pending {
        let closure = proof_evidence_assumption_closure(&decoded.arena, &decoded.proof_evidence);
        if closure.iter().copied().collect::<Vec<_>>() != actual.assumption_closure {
            return Err(Error::KernelCarrierMismatch);
        }
        let ungranted = closure
            .difference(granted)
            .copied()
            .collect::<BTreeSet<_>>();
        if !ungranted.is_empty() {
            return Err(Error::UngrantedAssumptions(ungranted));
        }
    }
    Ok(())
}
