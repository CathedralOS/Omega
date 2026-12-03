/*
  Semantic operations, values, edges, proof obligations, and logical work
  settlements retained by a `SelectedInstruction`.

  `SelectedInstructionProvenance::work_settles_only_claimed_sites` verifies
  that every `WorkSettlement` on an instruction names a `PsiProvenance` site
  already claimed in `operations` or `edges`, settles each site at most once,
  and charges a nonzero unit count.
*/

use operation_evidence::provenance::PsiProvenance;
use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::{EdgeId, ObligationId, OperationId, ValueId};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SelectedInstructionProvenance {
    pub operations: Vec<OperationId>,
    pub values: Vec<ValueId>,
    pub edges: Vec<EdgeId>,
    pub obligations: Vec<ObligationId>,
    pub work: Vec<WorkSettlement>,
}

impl SelectedInstructionProvenance {
    pub fn is_empty(&self) -> bool {
        self.operations.is_empty()
            && self.values.is_empty()
            && self.edges.is_empty()
            && self.obligations.is_empty()
            && self.work.is_empty()
    }

    pub fn work_settles_only_claimed_sites(&self) -> bool {
        let mut settled = std::collections::BTreeSet::new();
        self.work.iter().all(|settlement| {
            settlement.units != 0
                && settled.insert(settlement.site)
                && match settlement.site {
                    PsiProvenance::Operation(operation) => self.operations.contains(&operation),
                    PsiProvenance::Edge(edge) => self.edges.contains(&edge),
                }
        })
    }
}

#[cfg(test)]
mod tests;
