// We bind mathematical proof arguments in a received `TerminalModule` to the exact
// source carriers and invocation slots expected by the receiver, then replay every
// decoded proof evidence in a single kernel batch and check each proof's transitive
// assumption closure against the receiver's ordinal grants.
//
// Two distinct carrier keys exist because named theorem formals and concrete
// proof actuals do not share the same signature scope:
//   - `mathematical_carrier_key` hashes the full signature together with `expected`
//     (putting `expected` in both term and expected slots). An ordinal grant refers
//     to a declaration index in this complete signature.
//   - `theorem_implication_key` truncates the signature to the minimal prefix that
//     `expected` depends on (`proof_evidence_type_signature_prefix`), so callers can
//     identify the implication independently of proof-local declarations. Comparing
//     this key alone never authorizes signature assumptions.
//
// `verify_module_mathematical_actuals` collects every mathematical call/jump slot
// in both modules via `slots`, binds their declaration and formal rosters 1:1,
// prepares each concrete actual (`ProofTerm::Mathematical`) or Pi-application
// (`ProofTerm::MathematicalApplication` via `applications`), verifies forwarded
// formals against their enclosing scope, replays all collected judgments together
// in `verify_mathematical_proof_evidence_batch`, and enforces `check_grants`.
//
// Scope boundary: this module verifies carried mathematical proof terms and indexed
// theorem roots (`indexed_theorem_roots`) against a trusted reference module and
// caller-supplied assumption grants. It does not perform proof search, synthesize
// grants, or check decode-time structural wire shape (that lives in `theorem_citations`).
//
// Provenance: unit tests for carrier vs. implication keys and forwarded formals
// live in `type_key_tests.rs`; `slots.rs`, `applications.rs`, and
// `indexed_theorem_roots.rs` hold the slot collector, Pi-application checker, and
// indexed-theorem batch verifier.

pub(crate) mod applications;
pub(crate) mod slots;

use mathematical_kernel::{
    Budget, CoreError, MathematicalProofEvidence, MathematicalProofEvidenceBatchError, TermArena,
    proof_evidence_assumption_closure, verify_mathematical_proof_evidence,
    verify_mathematical_proof_evidence_batch,
};
use semantic_vocabulary::ProofTerm;

use crate::{CodecError, decode_mathematical_proof_evidence, encode_mathematical_proof_evidence};

#[derive(Debug)]
pub enum MathematicalProofActualError {
    NotMathematical, // A non-mathematical `ProofTerm` occupied a mathematical carrier slot.
    SourceCarrierMismatch, // Declaration, formal roster, slot key, or source type text disagreed with expected.
    KernelCarrierMismatch, // Encoded kernel carrier/implication key or assumption closure disagreed with expected.
    OpenContext, // Carried proof evidence had nonzero `level_arity` or a non-empty local context.
    UngrantedAssumptions(Vec<u32>), // Signature assumption ordinals used by the proof but absent from receiver grants.
    Wire(CodecError),
    Kernel(CoreError),
    KernelBatch(MathematicalProofEvidenceBatchError),
}

/// An ordinal grant refers to one declaration in this complete signature.
pub fn mathematical_carrier_key(
    arena: &TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> Result<Vec<u8>, CodecError> {
    encode_mathematical_proof_evidence(
        arena,
        &MathematicalProofEvidence {
            term: proof_evidence.expected,
            ..proof_evidence.clone()
        },
    )
}

/// Named theorem formals identify their implication independently of the
/// derivation. Comparing this key alone cannot authorize signature assumptions.
pub fn theorem_implication_key(
    arena: &TermArena,
    proof_evidence: &MathematicalProofEvidence,
) -> Result<Vec<u8>, CodecError> {
    let prefix = mathematical_kernel::proof_evidence_type_signature_prefix(arena, proof_evidence)
        .map_err(|_| {
        CodecError::MalformedMathematicalProofEvidence(
            "mathematical type has an invalid dependency",
        )
    })?;
    encode_mathematical_proof_evidence(
        arena,
        &MathematicalProofEvidence {
            signature: proof_evidence.signature[..prefix].to_vec(),
            term: proof_evidence.expected,
            ..proof_evidence.clone()
        },
    )
}

#[cfg(test)]
mod type_key_tests;

pub fn verify_mathematical_proof_actual(
    actual: &ProofTerm,
    expected_source_identity: &str,
    expected_carrier_key: &[u8],
    granted_assumptions: &[u32],
    budget: &mut Budget,
) -> Result<(), MathematicalProofActualError> {
    let mut decoded =
        prepare_mathematical_proof_actual(actual, expected_source_identity, expected_carrier_key)?;
    verify_mathematical_proof_evidence(&mut decoded.arena, &decoded.proof_evidence, budget)
        .map_err(MathematicalProofActualError::Kernel)?;
    check_grants(&decoded, granted_assumptions)
}

fn prepare_mathematical_proof_actual(
    actual: &ProofTerm,
    expected_source_identity: &str,
    expected_carrier_key: &[u8],
) -> Result<crate::DecodedMathematicalProofEvidence, MathematicalProofActualError> {
    let ProofTerm::Mathematical {
        type_identity,
        proof_evidence,
    } = actual
    else {
        return Err(MathematicalProofActualError::NotMathematical);
    };
    if type_identity.as_ref() != expected_source_identity {
        return Err(MathematicalProofActualError::SourceCarrierMismatch);
    }
    let decoded = decode_mathematical_proof_evidence(proof_evidence)
        .map_err(MathematicalProofActualError::Wire)?;
    if !decoded.proof_evidence.context.is_empty() || decoded.proof_evidence.level_arity != 0 {
        return Err(MathematicalProofActualError::OpenContext);
    }
    if mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence)
        .map_err(MathematicalProofActualError::Wire)?
        != expected_carrier_key
    {
        return Err(MathematicalProofActualError::KernelCarrierMismatch);
    }
    Ok(decoded)
}

pub(crate) fn grant_contains(granted: &[u32], sorted: bool, id: u32) -> bool {
    let Some(&first) = granted.first() else {
        return false;
    };
    if sorted {
        if id <= first {
            return id == first;
        }
        let last_index = granted.len() - 1;
        let last = granted[last_index];
        if id >= last {
            return id == last;
        }
        if last_index <= 1 {
            return false;
        }
        if usize::try_from(id)
            .ok()
            .is_some_and(|slot| granted.get(slot) == Some(&id))
        {
            return true;
        }
        if usize::try_from(id - first)
            .ok()
            .is_some_and(|slot| granted.get(slot) == Some(&id))
        {
            return true;
        }
        granted[1..last_index].binary_search(&id).is_ok()
    } else {
        if usize::try_from(id)
            .ok()
            .is_some_and(|slot| granted.get(slot) == Some(&id))
        {
            return true;
        }
        granted.contains(&id)
    }
}

fn check_grants(
    decoded: &crate::DecodedMathematicalProofEvidence,
    granted_assumptions: &[u32],
) -> Result<(), MathematicalProofActualError> {
    let closure = proof_evidence_assumption_closure(&decoded.arena, &decoded.proof_evidence);
    let sorted = granted_assumptions.is_sorted();
    if closure
        .iter()
        .all(|&id| grant_contains(granted_assumptions, sorted, id))
    {
        return Ok(());
    }
    let ungranted = closure
        .into_iter()
        .filter(|&id| !grant_contains(granted_assumptions, sorted, id))
        .collect::<Vec<_>>();
    Err(MathematicalProofActualError::UngrantedAssumptions(
        ungranted,
    ))
}

pub(crate) fn index_carriers_by_id(
    carriers: &[terminal_psi::TerminalMathematicalCarrier],
) -> Vec<(
    terminal_psi::TerminalIdentityIndex,
    &terminal_psi::TerminalMathematicalCarrier,
)> {
    let mut rows: Vec<_> = carriers
        .iter()
        .map(|row| (row.type_identity, row))
        .collect();
    if rows.len() > 1 && !rows.is_sorted_by(|a, b| a.0 <= b.0) {
        rows.sort_unstable_by_key(|&(id, _)| id);
    }
    rows
}

pub(crate) fn find_carrier_by_id<'a>(
    index: &[(
        terminal_psi::TerminalIdentityIndex,
        &'a terminal_psi::TerminalMathematicalCarrier,
    )],
    id: terminal_psi::TerminalIdentityIndex,
) -> Option<&'a terminal_psi::TerminalMathematicalCarrier> {
    let &(first_id, first_row) = index.first()?;
    if id <= first_id {
        return (id == first_id).then_some(first_row);
    }
    let last_index = index.len() - 1;
    let (last_id, last_row) = index[last_index];
    if id >= last_id {
        return (id == last_id).then_some(last_row);
    }
    if last_index <= 1 {
        return None;
    }
    let offset = (id.0 - first_id.0) as usize;
    if let Some(&(candidate_id, candidate_row)) = index.get(offset)
        && candidate_id == id
    {
        return Some(candidate_row);
    }
    index[1..last_index]
        .binary_search_by_key(&id, |&(key, _)| key)
        .ok()
        .map(|slot| index[1 + slot].1)
}

pub(crate) fn index_carriers_by_text(
    module: &terminal_psi::TerminalModule,
) -> Vec<(&str, &terminal_psi::TerminalMathematicalCarrier)> {
    let mut rows: Vec<_> = module
        .types
        .mathematical_carriers
        .iter()
        .filter_map(|row| Some((module.identities.text(row.type_identity)?, row)))
        .collect();
    if rows.len() > 1 && !rows.is_sorted_by(|a, b| a.0 <= b.0) {
        rows.sort_unstable_by_key(|&(text, _)| text);
    }
    rows
}

pub(crate) fn find_carrier_by_text<'a>(
    index: &[(&str, &'a terminal_psi::TerminalMathematicalCarrier)],
    identity: &str,
) -> Option<&'a terminal_psi::TerminalMathematicalCarrier> {
    let &(first_key, first_row) = index.first()?;
    match identity.cmp(first_key) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(first_row),
        std::cmp::Ordering::Greater => {}
    }
    let last_index = index.len() - 1;
    let (last_key, last_row) = index[last_index];
    match identity.cmp(last_key) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last_row),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return None;
    }
    index[1..last_index]
        .binary_search_by_key(&identity, |&(key, _)| key)
        .ok()
        .map(|slot| index[1 + slot].1)
}

/// Ordinal grants authorize declarations in the trusted proof's complete
/// signature. The implication shared by its callers can omit proof-local
/// declarations and therefore has a different identity.
fn theorem_grant_carrier(
    source: &ProofTerm,
    identity: &str,
    expected: &terminal_psi::TerminalMathematicalCarrier,
) -> Result<terminal_psi::TerminalMathematicalCarrier, MathematicalProofActualError> {
    use MathematicalProofActualError as Error;
    let ProofTerm::Mathematical {
        type_identity,
        proof_evidence,
    } = source
    else {
        return Err(Error::SourceCarrierMismatch);
    };
    if type_identity.as_ref() != identity {
        return Err(Error::SourceCarrierMismatch);
    }
    let trusted = decode_mathematical_proof_evidence(proof_evidence).map_err(Error::Wire)?;
    if theorem_implication_key(&trusted.arena, &trusted.proof_evidence).map_err(Error::Wire)?
        != expected.carrier_key
    {
        return Err(Error::KernelCarrierMismatch);
    }
    Ok(terminal_psi::TerminalMathematicalCarrier {
        type_identity: expected.type_identity,
        carrier_key: mathematical_carrier_key(&trusted.arena, &trusted.proof_evidence)
            .map_err(Error::Wire)?,
    })
}

/// A logical forwarding use cites its exact enclosing machine proof slot.
/// Source and artifact rosters have already matched by declaration and type.
fn forwarded_proof_formal<'a>(
    destination: &terminal_psi::ErasedProofFormal,
    received: &ProofTerm,
    trusted: &ProofTerm,
    invocation_formals: &'a [terminal_psi::ErasedProofFormal],
    block_formals: &'a [terminal_psi::ErasedProofFormal],
) -> Result<&'a terminal_psi::ErasedProofFormal, MathematicalProofActualError> {
    use MathematicalProofActualError as Error;
    use terminal_psi::ProofFormalSource::GenericParameter;
    let (formals, position) = match received {
        ProofTerm::InvocationFormal { position } => (invocation_formals, *position),
        ProofTerm::Formal { position } => (block_formals, *position),
        ProofTerm::Mathematical { .. }
        | ProofTerm::MathematicalApplication { .. }
        | ProofTerm::Array { .. }
        | ProofTerm::Construction { .. }
        | ProofTerm::Scalar(_)
        | ProofTerm::Projection { .. } => return Err(Error::SourceCarrierMismatch),
    };
    let source = formals
        .get(position as usize)
        .ok_or(Error::SourceCarrierMismatch)?;
    if matches!(destination.source, GenericParameter(_))
        && (!matches!(received, ProofTerm::InvocationFormal { .. })
            || received != trusted
            || !matches!(source.source, GenericParameter(_)))
    {
        return Err(Error::SourceCarrierMismatch);
    }
    Ok(source)
}

pub fn verify_module_mathematical_actuals(
    module: &terminal_psi::TerminalModule,
    expected: &terminal_psi::TerminalModule,
    mut grants: impl FnMut(
        &terminal_psi::TerminalMathematicalCarrier,
    ) -> Result<Vec<u32>, MathematicalProofActualError>,
    budget: &mut Budget,
) -> Result<(), MathematicalProofActualError> {
    use MathematicalProofActualError as Error;
    let actual_slots = slots::collect(module)?;
    let mut expected_slots = slots::collect(expected)?;
    slots::bind_rosters(module, expected)?;
    if actual_slots.len() != expected_slots.len() {
        return Err(Error::SourceCarrierMismatch);
    }
    if expected_slots.len() > 1 && !expected_slots.is_sorted_by_key(|slot| slot.key) {
        expected_slots.sort_unstable_by_key(|slot| slot.key);
    }
    let expected_carriers_by_id = index_carriers_by_id(&expected.types.mathematical_carriers);
    let actual_carriers_by_text = index_carriers_by_text(module);
    let mut pending = Vec::new();
    let mut matched = vec![false; expected_slots.len()];
    for (actual_slot_index, actual) in actual_slots.iter().enumerate() {
        let ordinal = if expected_slots
            .get(actual_slot_index)
            .is_some_and(|slot| slot.key == actual.key)
            && (actual_slot_index == 0 || expected_slots[actual_slot_index - 1].key != actual.key)
        {
            actual_slot_index
        } else if !expected_slots
            .first()
            .is_some_and(|first| actual.key >= first.key)
            || expected_slots
                .last()
                .is_some_and(|last| actual.key > last.key)
        {
            return Err(Error::SourceCarrierMismatch);
        } else if expected_slots[0].key == actual.key {
            0
        } else if expected_slots.len() == 2 {
            1
        } else {
            1 + expected_slots[1..].partition_point(|slot| slot.key < actual.key)
        };
        let Some(trusted) = expected_slots
            .get(ordinal)
            .filter(|slot| slot.key == actual.key)
        else {
            return Err(Error::SourceCarrierMismatch);
        };
        if expected_slots
            .get(ordinal + 1)
            .is_some_and(|slot| slot.key == actual.key)
            || matched[ordinal]
        {
            return Err(Error::SourceCarrierMismatch);
        }
        matched[ordinal] = true;
        slots::bind_slot(module, actual, expected, trusted)?;
        if actual.actuals.len() != trusted.formals.len()
            || trusted.actuals.len() != trusted.formals.len()
        {
            return Err(Error::SourceCarrierMismatch);
        }
        for ((term, formal), source_term) in actual
            .actuals
            .iter()
            .zip(trusted.formals)
            .zip(trusted.actuals)
        {
            let carrier = find_carrier_by_id(&expected_carriers_by_id, formal.type_identity);
            match (term, carrier) {
                (ProofTerm::Mathematical { .. }, Some(carrier)) => {
                    let identity = expected
                        .identities
                        .text(formal.type_identity)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    let actual_carrier = find_carrier_by_text(&actual_carriers_by_text, identity)
                        .ok_or(Error::KernelCarrierMismatch)?;
                    if actual_carrier.carrier_key != carrier.carrier_key {
                        return Err(Error::KernelCarrierMismatch);
                    }
                    let source_carrier;
                    let grant_carrier = if matches!(
                        formal.source,
                        terminal_psi::ProofFormalSource::GenericParameter(_)
                    ) {
                        source_carrier = theorem_grant_carrier(source_term, identity, carrier)?;
                        &source_carrier
                    } else {
                        carrier
                    };
                    let decoded = prepare_mathematical_proof_actual(
                        term,
                        identity,
                        &grant_carrier.carrier_key,
                    )?;
                    pending.push((decoded, grants(grant_carrier)?));
                }
                (
                    ProofTerm::MathematicalApplication {
                        type_identity,
                        proof_evidence,
                        arguments,
                        formal_scope,
                    },
                    Some(carrier),
                ) => {
                    let identity = expected
                        .identities
                        .text(formal.type_identity)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    if type_identity.as_ref() != identity {
                        return Err(Error::SourceCarrierMismatch);
                    }
                    let actual_carrier = find_carrier_by_text(&actual_carriers_by_text, identity)
                        .ok_or(Error::KernelCarrierMismatch)?;
                    if actual_carrier.carrier_key != carrier.carrier_key {
                        return Err(Error::KernelCarrierMismatch);
                    }
                    let (caller, trusted_caller) = match formal_scope {
                        semantic_vocabulary::ProofFormalScope::Block => (
                            &actual.block.erased_proof_formals,
                            &trusted.block.erased_proof_formals,
                        ),
                        semantic_vocabulary::ProofFormalScope::Invocation => (
                            &actual.owner.contract.erased_proof_formals,
                            &trusted.owner.contract.erased_proof_formals,
                        ),
                    };
                    let ProofTerm::MathematicalApplication {
                        arguments: source_arguments,
                        formal_scope: source_scope,
                        ..
                    } = source_term
                    else {
                        return Err(Error::SourceCarrierMismatch);
                    };
                    if arguments != source_arguments || formal_scope != source_scope {
                        return Err(Error::SourceCarrierMismatch);
                    }
                    let decoded = applications::prepare(
                        module,
                        caller,
                        expected,
                        trusted_caller,
                        proof_evidence,
                        arguments,
                        &carrier.carrier_key,
                        actual,
                        trusted,
                        budget,
                    )?;
                    pending.push((decoded, grants(carrier)?));
                }
                (ProofTerm::Formal { .. } | ProofTerm::InvocationFormal { .. }, Some(carrier)) => {
                    let source = forwarded_proof_formal(
                        formal,
                        term,
                        source_term,
                        &actual.owner.contract.erased_proof_formals,
                        &actual.block.erased_proof_formals,
                    )?;
                    let identity = expected
                        .identities
                        .text(formal.type_identity)
                        .ok_or(Error::SourceCarrierMismatch)?;
                    if module.identities.text(source.type_identity) != Some(identity) {
                        return Err(Error::SourceCarrierMismatch);
                    }
                    let actual_carrier = find_carrier_by_text(&actual_carriers_by_text, identity)
                        .ok_or(Error::KernelCarrierMismatch)?;
                    if actual_carrier.carrier_key != carrier.carrier_key {
                        return Err(Error::KernelCarrierMismatch);
                    }
                    let _authorized = grants(carrier)?;
                }
                (_, Some(_)) => return Err(Error::NotMathematical),
                (_, None)
                    if slots::contains_mathematical(
                        module,
                        term,
                        &actual.block.erased_proof_formals,
                        &actual.owner.contract.erased_proof_formals,
                    ) =>
                {
                    return Err(Error::KernelCarrierMismatch);
                }
                (_, None) => {}
            }
        }
    }
    let judgments = pending
        .iter()
        .map(|(decoded, _)| (&decoded.arena, &decoded.proof_evidence))
        .collect::<Vec<_>>();
    verify_mathematical_proof_evidence_batch(&judgments, budget).map_err(Error::KernelBatch)?;
    for (decoded, granted) in &pending {
        check_grants(decoded, granted)?;
    }
    Ok(())
}

pub(crate) mod indexed_theorem_roots;
