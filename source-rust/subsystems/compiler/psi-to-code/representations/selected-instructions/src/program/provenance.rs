// Copy-on-write 8-byte instruction provenance (`SelectedInstructionProvenance`) retaining Psi operations, values, edges, obligations, inlined call chains, and work settlements.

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
struct InlinedProvenanceStorage {
    data: SelectedInstructionProvenanceData,
    inlined_machine: Option<MachineId>,
    inlined_call_chain: Vec<crate::InlinedCalleeRecord>,
    inlined_obligations: Vec<(MachineId, ObligationId)>,
}

impl InlinedProvenanceStorage {
    fn is_empty(&self) -> bool {
        self.data.is_empty()
            && self.inlined_machine.is_none()
            && self.inlined_call_chain.is_empty()
            && self.inlined_obligations.is_empty()
    }

    fn has_inlined_metadata(&self) -> bool {
        self.inlined_machine.is_some()
            || !self.inlined_call_chain.is_empty()
            || !self.inlined_obligations.is_empty()
    }
}

/// Split common non-inlined provenance from rare inlined metadata so the
/// ordinary `Arc` payload avoids carrying 56 bytes of empty inline fields.
#[derive(Debug, Clone)]
enum ProvenanceStorage {
    Plain(SelectedInstructionProvenanceData),
    Inlined(Box<InlinedProvenanceStorage>),
}

impl ProvenanceStorage {
    #[inline]
    fn as_data(&self) -> &SelectedInstructionProvenanceData {
        match self {
            Self::Plain(data) => data,
            Self::Inlined(storage) => &storage.data,
        }
    }

    #[inline]
    fn data_mut(&mut self) -> &mut SelectedInstructionProvenanceData {
        match self {
            Self::Plain(data) => data,
            Self::Inlined(storage) => &mut storage.data,
        }
    }

    #[inline]
    fn into_data(self) -> SelectedInstructionProvenanceData {
        match self {
            Self::Plain(data) => data,
            Self::Inlined(storage) => storage.data,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Plain(data) => data.is_empty(),
            Self::Inlined(storage) => storage.is_empty(),
        }
    }

    #[inline]
    fn inlined_machine(&self) -> Option<MachineId> {
        match self {
            Self::Plain(_) => None,
            Self::Inlined(storage) => storage.inlined_machine,
        }
    }

    #[inline]
    fn inlined_call_chain(&self) -> &[crate::InlinedCalleeRecord] {
        match self {
            Self::Plain(_) => &[],
            Self::Inlined(storage) => &storage.inlined_call_chain,
        }
    }

    #[inline]
    fn inlined_obligations(&self) -> &[(MachineId, ObligationId)] {
        match self {
            Self::Plain(_) => &[],
            Self::Inlined(storage) => &storage.inlined_obligations,
        }
    }

    fn ensure_inlined(&mut self) -> &mut InlinedProvenanceStorage {
        if let Self::Plain(data) = self {
            let moved = std::mem::take(data);
            *self = Self::Inlined(Box::new(InlinedProvenanceStorage {
                data: moved,
                inlined_machine: None,
                inlined_call_chain: Vec::new(),
                inlined_obligations: Vec::new(),
            }));
        }
        match self {
            Self::Inlined(storage) => storage,
            Self::Plain(_) => unreachable!("promoted above"),
        }
    }
}

impl PartialEq for ProvenanceStorage {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Plain(left), Self::Plain(right)) => left == right,
            (Self::Inlined(left), Self::Inlined(right)) => left == right,
            (Self::Plain(plain), Self::Inlined(inlined))
            | (Self::Inlined(inlined), Self::Plain(plain)) => {
                !inlined.has_inlined_metadata() && plain == &inlined.data
            }
        }
    }
}

impl Eq for ProvenanceStorage {}

static EMPTY_PROVENANCE_DATA: SelectedInstructionProvenanceData =
    SelectedInstructionProvenanceData {
        operations: Vec::new(),
        values: Vec::new(),
        edges: Vec::new(),
        obligations: Vec::new(),
        work: Vec::new(),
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
                inner: Some(Arc::new(ProvenanceStorage::Plain(data))),
            }
        }
    }

    #[inline]
    pub fn from_operation(operation: OperationId) -> Self {
        Self {
            inner: Some(Arc::new(ProvenanceStorage::Plain(
                SelectedInstructionProvenanceData {
                    operations: vec![operation],
                    values: Vec::new(),
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            ))),
        }
    }

    #[inline]
    pub fn from_value(value: ValueId) -> Self {
        Self {
            inner: Some(Arc::new(ProvenanceStorage::Plain(
                SelectedInstructionProvenanceData {
                    operations: Vec::new(),
                    values: vec![value],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            ))),
        }
    }

    #[inline]
    pub fn from_operation_value(operation: OperationId, value: ValueId) -> Self {
        Self {
            inner: Some(Arc::new(ProvenanceStorage::Plain(
                SelectedInstructionProvenanceData {
                    operations: vec![operation],
                    values: vec![value],
                    edges: Vec::new(),
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            ))),
        }
    }

    #[inline]
    pub fn from_edge(edge: EdgeId) -> Self {
        Self {
            inner: Some(Arc::new(ProvenanceStorage::Plain(
                SelectedInstructionProvenanceData {
                    operations: Vec::new(),
                    values: Vec::new(),
                    edges: vec![edge],
                    obligations: Vec::new(),
                    work: Vec::new(),
                },
            ))),
        }
    }

    #[inline]
    pub fn operations_slice(&self) -> &[OperationId] {
        &self.as_data().operations
    }

    #[inline]
    pub fn values_slice(&self) -> &[ValueId] {
        &self.as_data().values
    }

    #[inline]
    pub fn edges_slice(&self) -> &[EdgeId] {
        &self.as_data().edges
    }

    #[inline]
    pub fn obligations_slice(&self) -> &[ObligationId] {
        &self.as_data().obligations
    }

    #[inline]
    pub fn work_slice(&self) -> &[WorkSettlement] {
        &self.as_data().work
    }

    #[inline]
    pub fn has_work(&self) -> bool {
        self.inner
            .as_deref()
            .is_some_and(|storage| !storage.as_data().work.is_empty())
    }

    #[inline]
    fn storage_mut(&mut self) -> &mut ProvenanceStorage {
        Arc::make_mut(self.inner.get_or_insert_with(|| {
            Arc::new(ProvenanceStorage::Plain(
                SelectedInstructionProvenanceData::default(),
            ))
        }))
    }

    #[inline]
    pub fn as_data(&self) -> &SelectedInstructionProvenanceData {
        self.inner
            .as_deref()
            .map_or(&EMPTY_PROVENANCE_DATA, ProvenanceStorage::as_data)
    }

    pub fn into_data(self) -> SelectedInstructionProvenanceData {
        self.inner
            .map(|storage| Arc::unwrap_or_clone(storage).into_data())
            .unwrap_or_default()
    }

    pub fn is_empty(&self) -> bool {
        self.inner
            .as_deref()
            .is_none_or(ProvenanceStorage::is_empty)
    }

    #[inline]
    pub fn inlined_machine(&self) -> Option<MachineId> {
        self.inner
            .as_deref()
            .and_then(ProvenanceStorage::inlined_machine)
    }

    pub fn set_inlined_machine(&mut self, machine: MachineId) {
        self.storage_mut().ensure_inlined().inlined_machine = Some(machine);
    }

    #[inline]
    pub fn inlined_call_chain(&self) -> &[crate::InlinedCalleeRecord] {
        self.inner
            .as_deref()
            .map_or(&[], ProvenanceStorage::inlined_call_chain)
    }

    pub fn set_inlined_call_chain(&mut self, chain: Vec<crate::InlinedCalleeRecord>) {
        if chain.is_empty() {
            if let Some(inner) = self.inner.as_mut()
                && !inner.inlined_call_chain().is_empty()
            {
                let storage = Arc::make_mut(inner);
                if let ProvenanceStorage::Inlined(inlined) = storage {
                    inlined.inlined_call_chain.clear();
                    if inlined.is_empty() {
                        self.inner = None;
                    }
                }
            }
            return;
        }
        self.storage_mut().ensure_inlined().inlined_call_chain = chain;
    }

    #[inline]
    pub fn inlined_obligations(&self) -> &[(MachineId, ObligationId)] {
        self.inner
            .as_deref()
            .map_or(&[], ProvenanceStorage::inlined_obligations)
    }

    pub fn push_inlined_obligation(&mut self, machine: MachineId, obligation: ObligationId) {
        let storage = self.storage_mut().ensure_inlined();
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
        let storage = self.storage_mut().ensure_inlined();
        for entry in iter {
            if !storage.inlined_obligations.contains(&entry) {
                storage.inlined_obligations.push(entry);
            }
        }
    }

    #[inline]
    pub fn has_any_obligations(&self) -> bool {
        self.inner.as_deref().is_some_and(|storage| match storage {
            ProvenanceStorage::Plain(data) => !data.obligations.is_empty(),
            ProvenanceStorage::Inlined(inlined) => {
                !inlined.data.obligations.is_empty() || !inlined.inlined_obligations.is_empty()
            }
        })
    }

    pub fn clear_work(&mut self) {
        if let Some(inner) = self.inner.as_mut()
            && !inner.as_data().work.is_empty()
        {
            let storage = Arc::make_mut(inner);
            storage.data_mut().work.clear();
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
        // Most instructions settle only a handful of sites, so check duplicates
        // inline up to 16 entries and avoid allocating a sort buffer unless an
        // unsorted batch is larger than that.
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
        self.storage_mut().data_mut()
    }
}

impl PartialEq for SelectedInstructionProvenance {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (&self.inner, &other.inner) {
            (None, None) => true,
            (Some(left), Some(right)) if Arc::ptr_eq(left, right) => true,
            (Some(left), Some(right)) => left == right,
            (None, Some(storage)) | (Some(storage), None) => storage.is_empty(),
        }
    }
}

impl Eq for SelectedInstructionProvenance {}

impl std::fmt::Debug for SelectedInstructionProvenance {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.inner.as_deref() {
            None => std::fmt::Debug::fmt(&EMPTY_PROVENANCE_DATA, formatter),
            Some(ProvenanceStorage::Plain(data)) => std::fmt::Debug::fmt(data, formatter),
            Some(ProvenanceStorage::Inlined(inlined)) if !inlined.has_inlined_metadata() => {
                std::fmt::Debug::fmt(&inlined.data, formatter)
            }
            Some(ProvenanceStorage::Inlined(inlined)) => std::fmt::Debug::fmt(inlined, formatter),
        }
    }
}

#[cfg(test)]
mod tests;
