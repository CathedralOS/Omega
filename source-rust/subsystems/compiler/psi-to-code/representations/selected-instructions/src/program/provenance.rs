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
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId, ValueId};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SelectedInstructionProvenanceData {
    pub operations: Vec<OperationId>,
    pub values: Vec<ValueId>,
    pub edges: Vec<EdgeId>,
    pub obligations: Vec<ObligationId>,
    pub work: Vec<WorkSettlement>,
}

impl SelectedInstructionProvenanceData {
    pub fn is_empty(&self) -> bool {
        self.operations.is_empty()
            && self.values.is_empty()
            && self.edges.is_empty()
            && self.obligations.is_empty()
            && self.work.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct ProvenanceStorage {
    data: SelectedInstructionProvenanceData,
    inlined_machine: Option<MachineId>,
    inlined_call_chain: Vec<crate::InlinedCalleeRecord>,
    inlined_obligations: Vec<(MachineId, ObligationId)>,
}

impl ProvenanceStorage {
    fn is_empty(&self) -> bool {
        self.data.is_empty()
            && self.inlined_machine.is_none()
            && self.inlined_call_chain.is_empty()
            && self.inlined_obligations.is_empty()
    }
}

static EMPTY_PROVENANCE: ProvenanceStorage = ProvenanceStorage {
    data: SelectedInstructionProvenanceData {
        operations: Vec::new(),
        values: Vec::new(),
        edges: Vec::new(),
        obligations: Vec::new(),
        work: Vec::new(),
    },
    inlined_machine: None,
    inlined_call_chain: Vec::new(),
    inlined_obligations: Vec::new(),
};

/// Shared copy-on-write provenance payload (8 bytes inline, zero allocation when
/// empty, refcount-only clone across instruction copies and machine-effect rows).
#[derive(Clone, Default)]
pub struct SelectedInstructionProvenance {
    inner: Option<Arc<ProvenanceStorage>>,
}

const _: () = assert!(std::mem::size_of::<SelectedInstructionProvenance>() == 8);

impl SelectedInstructionProvenance {
    pub fn from_data(data: SelectedInstructionProvenanceData) -> Self {
        if data.is_empty() {
            Self { inner: None }
        } else {
            Self {
                inner: Some(Arc::new(ProvenanceStorage {
                    data,
                    inlined_machine: None,
                    inlined_call_chain: Vec::new(),
                    inlined_obligations: Vec::new(),
                })),
            }
        }
    }

    #[inline]
    fn as_storage(&self) -> &ProvenanceStorage {
        self.inner.as_deref().unwrap_or(&EMPTY_PROVENANCE)
    }

    #[inline]
    fn storage_mut(&mut self) -> &mut ProvenanceStorage {
        Arc::make_mut(
            self.inner
                .get_or_insert_with(|| Arc::new(ProvenanceStorage::default())),
        )
    }

    #[inline]
    pub fn as_data(&self) -> &SelectedInstructionProvenanceData {
        &self.as_storage().data
    }

    pub fn into_data(self) -> SelectedInstructionProvenanceData {
        self.inner
            .map(|storage| Arc::unwrap_or_clone(storage).data)
            .unwrap_or_default()
    }

    pub fn is_empty(&self) -> bool {
        self.inner
            .as_deref()
            .is_none_or(ProvenanceStorage::is_empty)
    }

    #[inline]
    pub fn inlined_machine(&self) -> Option<MachineId> {
        self.as_storage().inlined_machine
    }

    pub fn set_inlined_machine(&mut self, machine: MachineId) {
        self.storage_mut().inlined_machine = Some(machine);
    }

    #[inline]
    pub fn inlined_call_chain(&self) -> &[crate::InlinedCalleeRecord] {
        &self.as_storage().inlined_call_chain
    }

    pub fn set_inlined_call_chain(&mut self, chain: Vec<crate::InlinedCalleeRecord>) {
        if chain.is_empty() {
            if let Some(inner) = self.inner.as_mut()
                && !inner.inlined_call_chain.is_empty()
            {
                let storage = Arc::make_mut(inner);
                storage.inlined_call_chain.clear();
                if storage.is_empty() {
                    self.inner = None;
                }
            }
            return;
        }
        self.storage_mut().inlined_call_chain = chain;
    }

    #[inline]
    pub fn inlined_obligations(&self) -> &[(MachineId, ObligationId)] {
        &self.as_storage().inlined_obligations
    }

    pub fn push_inlined_obligation(&mut self, machine: MachineId, obligation: ObligationId) {
        let storage = self.storage_mut();
        let entry = (machine, obligation);
        if !storage.inlined_obligations.contains(&entry) {
            storage.inlined_obligations.push(entry);
        }
    }

    pub fn extend_inlined_obligations(
        &mut self,
        obligations: impl IntoIterator<Item = (MachineId, ObligationId)>,
    ) {
        let mut iter = obligations.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        let storage = self.storage_mut();
        for entry in iter {
            if !storage.inlined_obligations.contains(&entry) {
                storage.inlined_obligations.push(entry);
            }
        }
    }

    #[inline]
    pub fn has_any_obligations(&self) -> bool {
        let storage = self.as_storage();
        !storage.data.obligations.is_empty() || !storage.inlined_obligations.is_empty()
    }

    pub fn clear_work(&mut self) {
        if let Some(inner) = self.inner.as_mut()
            && !inner.data.work.is_empty()
        {
            let storage = Arc::make_mut(inner);
            storage.data.work.clear();
            if storage.is_empty() {
                self.inner = None;
            }
        }
    }

    pub fn work_settles_only_claimed_sites(&self) -> bool {
        let data = self.as_data();
        if data.work.is_empty() {
            return true;
        }
        if !data.work.iter().all(|settlement| {
            settlement.units != 0
                && match settlement.site {
                    PsiProvenance::Operation(operation) => data.operations.contains(&operation),
                    PsiProvenance::Edge(edge) => data.edges.contains(&edge),
                }
        }) {
            return false;
        }
        if data.work.len() <= 16 {
            for (index, settlement) in data.work.iter().enumerate() {
                if data.work[..index]
                    .iter()
                    .any(|prior| prior.site == settlement.site)
                {
                    return false;
                }
            }
            true
        } else if data.work.windows(2).all(|pair| pair[0].site < pair[1].site) {
            true
        } else {
            let mut sites: Vec<PsiProvenance> =
                data.work.iter().map(|settlement| settlement.site).collect();
            sites.sort_unstable();
            sites.windows(2).all(|pair| pair[0] != pair[1])
        }
    }
}

impl From<SelectedInstructionProvenanceData> for SelectedInstructionProvenance {
    fn from(data: SelectedInstructionProvenanceData) -> Self {
        Self::from_data(data)
    }
}

impl Deref for SelectedInstructionProvenance {
    type Target = SelectedInstructionProvenanceData;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_data()
    }
}

impl DerefMut for SelectedInstructionProvenance {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.storage_mut().data
    }
}

impl PartialEq for SelectedInstructionProvenance {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (&self.inner, &other.inner) {
            (None, None) => true,
            (Some(left), Some(right)) if Arc::ptr_eq(left, right) => true,
            _ => self.as_storage() == other.as_storage(),
        }
    }
}

impl Eq for SelectedInstructionProvenance {}

impl std::fmt::Debug for SelectedInstructionProvenance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let storage = self.as_storage();
        if storage.inlined_machine.is_none()
            && storage.inlined_call_chain.is_empty()
            && storage.inlined_obligations.is_empty()
        {
            std::fmt::Debug::fmt(&storage.data, f)
        } else {
            std::fmt::Debug::fmt(storage, f)
        }
    }
}

#[cfg(test)]
mod tests;
