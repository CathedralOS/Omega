// Support module for `physical`: encodes canonical little-endian byte sequences for terminal, operator-occurrence, and boundary-occurrence identities.

pub(crate) fn terminal_identity_bytes(terminal: terminal_psi::TerminalPsiIdentity) -> Vec<u8> {
    let marker: [u8; 2] = terminal.vocabulary_marker.get().to_le_bytes();
    let fingerprint: &[u8; 32] = terminal.program_fingerprint.as_bytes();
    let mut canonical = [0u8; 34];
    canonical[0..2].copy_from_slice(&marker);
    canonical[2..34].copy_from_slice(fingerprint);
    canonical.to_vec()
}

pub(crate) fn append_operator_occurrence_identity(
    canonical: &mut Vec<u8>,
    machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
    operation_ordinal: usize,
) {
    let machine_bytes: [u8; 8] = machine.get().to_le_bytes();
    let operation_bytes: [u8; 8] = operation.get().to_le_bytes();
    let ordinal: [u8; 8] = u64::try_from(operation_ordinal)
        .expect("counted row fits u64")
        .to_le_bytes();
    let mut buffer = [0u8; 24];
    buffer[0..8].copy_from_slice(&machine_bytes);
    buffer[8..16].copy_from_slice(&operation_bytes);
    buffer[16..24].copy_from_slice(&ordinal);
    canonical.extend_from_slice(&buffer);
}

#[inline]
fn encode_invocation_site(
    site: semantic_vocabulary::InvocationSite,
    destination: &mut [u8],
) -> usize {
    match site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            let bytes: [u8; 8] = operation.get().to_le_bytes();
            destination[0] = 0;
            destination[1..9].copy_from_slice(&bytes);
            9
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
            let bytes: [u8; 8] = edge.get().to_le_bytes();
            destination[0] = 1;
            destination[1..9].copy_from_slice(&bytes);
            9
        }
        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
            let bytes: [u8; 8] = edge.get().to_le_bytes();
            destination[0] = 2;
            destination[1..9].copy_from_slice(&bytes);
            9
        }
        semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => {
            let edge_bytes: [u8; 8] = edge.get().to_le_bytes();
            let action_bytes: [u8; 4] = action_ordinal.to_le_bytes();
            destination[0] = 3;
            destination[1..9].copy_from_slice(&edge_bytes);
            destination[9..13].copy_from_slice(&action_bytes);
            13
        }
    }
}

pub(crate) fn append_boundary_occurrence_identity(
    canonical: &mut Vec<u8>,
    machine: semantic_vocabulary::MachineId,
    site: impl Into<semantic_vocabulary::InvocationSite>,
    boundary: semantic_vocabulary::BoundaryMachineId,
    operation_ordinal: usize,
) {
    let machine_bytes: [u8; 8] = machine.get().to_le_bytes();
    let boundary_bytes: [u8; 8] = boundary.get().to_le_bytes();
    let ordinal: [u8; 8] = u64::try_from(operation_ordinal)
        .expect("counted row fits u64")
        .to_le_bytes();
    // `Cleanup` is the widest invocation site at 13 bytes (1-byte tag + 8-byte
    // edge + 4-byte action ordinal), so 8 + 13 + 8 + 8 = 37 bytes fits every
    // boundary occurrence on the stack without heap scratch.
    let mut buffer = [0u8; 37];
    buffer[0..8].copy_from_slice(&machine_bytes);
    let site_len = encode_invocation_site(site.into(), &mut buffer[8..]);
    let position = 8 + site_len;
    buffer[position..position + 8].copy_from_slice(&boundary_bytes);
    buffer[position + 8..position + 16].copy_from_slice(&ordinal);
    canonical.extend_from_slice(&buffer[..position + 16]);
}
