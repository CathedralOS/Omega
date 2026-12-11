use std::collections::BTreeSet;

use mathematical_kernel::{
    Budget, proof_evidence_assumption_closure, verify_mathematical_proof_evidence_batch,
};
use terminal_psi::{TerminalIndexedTheorem, TerminalModule};

use crate::{
    MathematicalProofActualError as Error, decode_mathematical_proof_evidence,
    mathematical_carrier_key,
};

type TheoremLookupKey<'a> = (&'a str, &'a str, &'a str, u32, u32);

fn theorem_lookup_key<'a>(
    module: &'a TerminalModule,
    row: &TerminalIndexedTheorem,
) -> Option<TheoremLookupKey<'a>> {
    let type_text = module
        .identities
        .text(row.type_identity)
        .filter(|text| !text.is_empty())?;
    let semantic_text = module
        .identities
        .text(row.source_contract.semantic_declaration)
        .filter(|text| !text.is_empty())?;
    let callable_text = module
        .identities
        .text(row.source_contract.callable)
        .filter(|text| !text.is_empty())?;
    Some((
        type_text,
        semantic_text,
        callable_text,
        row.ensure_ordinal,
        row.evidence_source_position,
    ))
}

pub fn verify_indexed_theorem_roots(
    module: &TerminalModule,
    expected: &TerminalModule,
    mut grants: impl FnMut(&TerminalIndexedTheorem) -> Result<BTreeSet<u32>, Error>,
    budget: &mut Budget,
) -> Result<(), Error> {
    if module.proofs.indexed_theorems.len() != expected.proofs.indexed_theorems.len() {
        return Err(Error::KernelCarrierMismatch);
    }
    let mut expected_index: Vec<(TheoremLookupKey<'_>, usize, &TerminalIndexedTheorem)> = expected
        .proofs
        .indexed_theorems
        .iter()
        .enumerate()
        .filter_map(|(position, row)| Some((theorem_lookup_key(expected, row)?, position, row)))
        .collect();
    if expected_index.len() > 1 && !expected_index.is_sorted_by(|a, b| a.0 <= b.0) {
        expected_index.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    }
    let mut matched = vec![false; expected.proofs.indexed_theorems.len()];
    let mut pending = Vec::with_capacity(module.proofs.indexed_theorems.len());
    for actual in &module.proofs.indexed_theorems {
        if actual.evidence_source_position as usize >= actual.source_contract.parameter_types.len()
        {
            return Err(Error::SourceCarrierMismatch);
        }
        let Some(key) = theorem_lookup_key(module, actual) else {
            return Err(Error::SourceCarrierMismatch);
        };
        let start = expected_index.partition_point(|(candidate_key, _, _)| *candidate_key < key);
        let mut unique_match: Option<(usize, &TerminalIndexedTheorem)> = None;
        for &(candidate_key, position, row) in &expected_index[start..] {
            if candidate_key != key {
                break;
            }
            if actual.source_contract.same_identity_as(
                &module.identities,
                &row.source_contract,
                &expected.identities,
            ) {
                if unique_match.is_some() {
                    return Err(Error::SourceCarrierMismatch);
                }
                unique_match = Some((position, row));
            }
        }
        let Some((position, trusted)) = unique_match else {
            return Err(Error::SourceCarrierMismatch);
        };
        if matched[position] {
            return Err(Error::SourceCarrierMismatch);
        }
        matched[position] = true;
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
        if closure.len() != actual.assumption_closure.len()
            || !closure
                .iter()
                .copied()
                .eq(actual.assumption_closure.iter().copied())
        {
            return Err(Error::KernelCarrierMismatch);
        }
        if !closure.iter().all(|id| granted.contains(id)) {
            let ungranted = closure
                .difference(granted)
                .copied()
                .collect::<BTreeSet<_>>();
            return Err(Error::UngrantedAssumptions(ungranted));
        }
    }
    Ok(())
}
