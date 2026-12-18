// Support module for `call_inlining`: partitions call-site provenance between
// the first inlined entry instruction and cloned tail exits, rejecting sites
// whose work settles unclaimed provenance.

use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use selected_instructions::{
    SelectedInstruction, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
};
use semantic_vocabulary::{EdgeId, OperationId};

pub(super) struct SplitCallProvenance {
    pub(super) entry: Option<SelectedInstructionProvenance>, // Attached to the first inlined entry instruction when non-empty.
    pub(super) tail_exit_work: Vec<WorkSettlement>, // Return-edge work moved onto each cloned tail exit.
}

/// Partition call-site provenance for inlining.
///
/// For a `TailCall`, Stage 05 merges the return edge (and any contracted jump
/// edges) onto the call terminator; return-edge work moves to each cloned exit
/// while entry-side edges, obligations, and operation work stay on the first
/// inlined instruction. Returns `None` if any work settlement targets an
/// unclaimed site or if a non-tail call site carries edge provenance.
pub(super) fn split_call_site_provenance(
    call_inst: &SelectedInstruction,
    call_op: OperationId,
    tail_return_edge: Option<EdgeId>,
) -> Option<SplitCallProvenance> {
    // Check the unsplit input. Return-edge work leaves the entry candidate,
    // so checking that candidate alone misses malformed exit settlements.
    if !call_inst.provenance.work_settles_only_claimed_sites() {
        return None;
    }
    if let Some(psi_return_edge) = tail_return_edge {
        let mut entry_edges = Vec::new();
        for &edge in &call_inst.provenance.edges {
            if edge != psi_return_edge {
                entry_edges.push(edge);
            }
        }
        let mut entry_work = Vec::new();
        let mut tail_exit_work = Vec::new();
        for &settlement in &call_inst.provenance.work {
            if settlement.site == PsiProvenance::Edge(psi_return_edge) {
                tail_exit_work.push(settlement);
            } else {
                entry_work.push(settlement);
            }
        }
        let entry = if entry_edges.is_empty()
            && entry_work.is_empty()
            && call_inst.provenance.obligations.is_empty()
            && call_inst.provenance.inlined_obligations().is_empty()
        {
            None
        } else {
            let mut candidate =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    operations: vec![call_op],
                    edges: entry_edges,
                    obligations: call_inst.provenance.obligations.clone(),
                    work: entry_work,
                    ..Default::default()
                });
            candidate.extend_inlined_obligations(
                call_inst.provenance.inlined_obligations().iter().copied(),
            );
            if !candidate.work_settles_only_claimed_sites() {
                return None;
            }
            Some(candidate)
        };
        return Some(SplitCallProvenance {
            entry,
            tail_exit_work,
        });
    }

    if !call_inst.provenance.edges.is_empty() {
        return None;
    }
    let entry = if call_inst.provenance.work.is_empty()
        && call_inst.provenance.obligations.is_empty()
        && call_inst.provenance.inlined_obligations().is_empty()
    {
        None
    } else {
        let mut candidate =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![call_op],
                obligations: call_inst.provenance.obligations.clone(),
                work: call_inst.provenance.work.clone(),
                ..Default::default()
            });
        candidate
            .extend_inlined_obligations(call_inst.provenance.inlined_obligations().iter().copied());
        if !candidate.work_settles_only_claimed_sites() {
            return None;
        }
        Some(candidate)
    };
    Some(SplitCallProvenance {
        entry,
        tail_exit_work: Vec::new(),
    })
}
