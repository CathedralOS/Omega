pub(crate) fn terminal_identity_bytes(terminal: terminal_psi::TerminalPsiIdentity) -> Vec<u8> {
    let mut canonical = Vec::with_capacity(40);
    crate::codec_bytes::push_encoded(
        &mut canonical,
        terminal.vocabulary_marker.get().to_le_bytes(),
    );
    canonical.extend_from_slice(terminal.program_fingerprint.as_bytes());
    canonical
}

pub(crate) fn append_operator_occurrence_identity(
    canonical: &mut Vec<u8>,
    machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
    operation_ordinal: usize,
) {
    crate::codec_bytes::push_encoded(canonical, machine.get().to_le_bytes());
    crate::codec_bytes::push_encoded(canonical, operation.get().to_le_bytes());
    crate::codec_bytes::push_count_u64(canonical, operation_ordinal);
}

pub(crate) fn append_boundary_occurrence_identity(
    canonical: &mut Vec<u8>,
    machine: semantic_vocabulary::MachineId,
    site: impl Into<semantic_vocabulary::InvocationSite>,
    boundary: semantic_vocabulary::BoundaryMachineId,
    operation_ordinal: usize,
) {
    crate::codec_bytes::push_encoded(canonical, machine.get().to_le_bytes());
    append_invocation_site(canonical, site.into());
    crate::codec_bytes::push_encoded(canonical, boundary.get().to_le_bytes());
    crate::codec_bytes::push_count_u64(canonical, operation_ordinal);
}

pub(crate) fn append_invocation_site(
    canonical: &mut Vec<u8>,
    site: semantic_vocabulary::InvocationSite,
) {
    match site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            canonical.push(0);
            crate::codec_bytes::push_encoded(canonical, operation.get().to_le_bytes());
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => {
            canonical.push(1);
            crate::codec_bytes::push_encoded(canonical, edge.get().to_le_bytes());
        }
        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
            canonical.push(2);
            crate::codec_bytes::push_encoded(canonical, edge.get().to_le_bytes());
        }
        semantic_vocabulary::InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => {
            canonical.push(3);
            crate::codec_bytes::push_encoded(canonical, edge.get().to_le_bytes());
            crate::codec_bytes::push_encoded(canonical, action_ordinal.to_le_bytes());
        }
    }
}
