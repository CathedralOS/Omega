// Inline common instruction evidence and share larger records on copy.

use operation_evidence::provenance::PsiProvenance;
use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId, ValueId};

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
    fn data(&self) -> &SelectedInstructionProvenanceData {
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

#[derive(Clone, Default, PartialEq, Eq)]
enum Evidence {
    #[default]
    Empty,
    SingleOperation(OperationId),
    SingleValue(ValueId),
    SingleEdge(EdgeId),
    OperationAndValue(OperationId, ValueId),
    OperationAndEdge(OperationId, EdgeId),
    OperationAndObligation(OperationId, ObligationId),
    ValueAndEdge(ValueId, EdgeId),
    Heap(Arc<ProvenanceStorage>),
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct SelectedInstructionProvenance {
    inner: Evidence,
}
const _: () = assert!(std::mem::size_of::<SelectedInstructionProvenance>() == 24);

// Ordered builders preserve positional operands and duplicate claims for validation.
// A second item in one column always requires shared storage.
macro_rules! ordered_column {
    ($column:ident,$id:ty,$slice:ident,$push:ident,$set:ident,$extend:ident) => {
        pub fn $set(&mut self, entries: Vec<$id>) {
            if entries.is_empty() && self.$slice().is_empty() {
                return;
            }
            if self.$slice().is_empty()
                && let [entry] = entries.as_slice()
            {
                self.$push(*entry);
                return;
            }
            self.storage_mut().data_mut().$column = entries;
            self.compact();
        }
        pub fn $extend(&mut self, entries: impl IntoIterator<Item = $id>) {
            let mut entries = entries.into_iter().peekable();
            let Some(first) = entries.next() else {
                return;
            };
            if self.$slice().is_empty() && entries.peek().is_none() {
                self.$push(first);
                return;
            }
            self.storage_mut()
                .data_mut()
                .$column
                .extend(std::iter::once(first).chain(entries));
        }
    };
}

impl SelectedInstructionProvenance {
    /// Preserve operand positions, owner order and malformed duplicates for validation.
    pub fn from_data(data: SelectedInstructionProvenanceData) -> Self {
        let inner = Self::inline(&data)
            .unwrap_or_else(|| Evidence::Heap(Arc::new(ProvenanceStorage::Plain(data))));
        Self { inner }
    }
    fn inline(data: &SelectedInstructionProvenanceData) -> Option<Evidence> {
        Some(
            match (
                data.operations.as_slice(),
                data.values.as_slice(),
                data.edges.as_slice(),
                data.obligations.as_slice(),
                data.work.as_slice(),
            ) {
                ([], [], [], [], []) => Evidence::Empty,
                ([operation], [], [], [], []) => Evidence::SingleOperation(*operation),
                ([], [value], [], [], []) => Evidence::SingleValue(*value),
                ([], [], [edge], [], []) => Evidence::SingleEdge(*edge),
                ([operation], [value], [], [], []) => {
                    Evidence::OperationAndValue(*operation, *value)
                }
                ([operation], [], [edge], [], []) => Evidence::OperationAndEdge(*operation, *edge),
                ([operation], [], [], [obligation], []) => {
                    Evidence::OperationAndObligation(*operation, *obligation)
                }
                ([], [value], [edge], [], []) => Evidence::ValueAndEdge(*value, *edge),
                _ => return None,
            },
        )
    }
    #[inline]
    pub fn from_operation(operation: OperationId) -> Self {
        Self {
            inner: Evidence::SingleOperation(operation),
        }
    }
    #[inline]
    pub fn from_value(value: ValueId) -> Self {
        Self {
            inner: Evidence::SingleValue(value),
        }
    }
    #[inline]
    pub fn from_edge(edge: EdgeId) -> Self {
        Self {
            inner: Evidence::SingleEdge(edge),
        }
    }
    #[inline]
    pub fn from_operation_value(operation: OperationId, value: ValueId) -> Self {
        Self {
            inner: Evidence::OperationAndValue(operation, value),
        }
    }
    #[inline]
    pub fn from_operation_edge(operation: OperationId, edge: EdgeId) -> Self {
        Self {
            inner: Evidence::OperationAndEdge(operation, edge),
        }
    }
    #[inline]
    pub fn from_operation_obligation(operation: OperationId, obligation: ObligationId) -> Self {
        Self {
            inner: Evidence::OperationAndObligation(operation, obligation),
        }
    }
    #[inline]
    pub fn from_value_edge(value: ValueId, edge: EdgeId) -> Self {
        Self {
            inner: Evidence::ValueAndEdge(value, edge),
        }
    }
    #[inline]
    pub fn operations_slice(&self) -> &[OperationId] {
        match &self.inner {
            Evidence::SingleOperation(operation)
            | Evidence::OperationAndValue(operation, _)
            | Evidence::OperationAndEdge(operation, _)
            | Evidence::OperationAndObligation(operation, _) => std::slice::from_ref(operation),
            Evidence::Heap(storage) => &storage.data().operations,
            Evidence::Empty
            | Evidence::SingleValue(_)
            | Evidence::SingleEdge(_)
            | Evidence::ValueAndEdge(_, _) => &[],
        }
    }
    #[inline]
    pub fn values_slice(&self) -> &[ValueId] {
        match &self.inner {
            Evidence::SingleValue(value)
            | Evidence::OperationAndValue(_, value)
            | Evidence::ValueAndEdge(value, _) => std::slice::from_ref(value),
            Evidence::Heap(storage) => &storage.data().values,
            Evidence::Empty
            | Evidence::SingleOperation(_)
            | Evidence::SingleEdge(_)
            | Evidence::OperationAndEdge(_, _)
            | Evidence::OperationAndObligation(_, _) => &[],
        }
    }
    #[inline]
    pub fn edges_slice(&self) -> &[EdgeId] {
        match &self.inner {
            Evidence::SingleEdge(edge)
            | Evidence::OperationAndEdge(_, edge)
            | Evidence::ValueAndEdge(_, edge) => std::slice::from_ref(edge),
            Evidence::Heap(storage) => &storage.data().edges,
            Evidence::Empty
            | Evidence::SingleOperation(_)
            | Evidence::SingleValue(_)
            | Evidence::OperationAndValue(_, _)
            | Evidence::OperationAndObligation(_, _) => &[],
        }
    }
    #[inline]
    pub fn obligations_slice(&self) -> &[ObligationId] {
        match &self.inner {
            Evidence::OperationAndObligation(_, obligation) => std::slice::from_ref(obligation),
            Evidence::Heap(storage) => &storage.data().obligations,
            Evidence::Empty
            | Evidence::SingleOperation(_)
            | Evidence::SingleValue(_)
            | Evidence::SingleEdge(_)
            | Evidence::OperationAndValue(_, _)
            | Evidence::OperationAndEdge(_, _)
            | Evidence::ValueAndEdge(_, _) => &[],
        }
    }
    #[inline]
    pub fn work_slice(&self) -> &[WorkSettlement] {
        match &self.inner {
            Evidence::Heap(storage) => &storage.data().work,
            Evidence::Empty
            | Evidence::SingleOperation(_)
            | Evidence::SingleValue(_)
            | Evidence::SingleEdge(_)
            | Evidence::OperationAndValue(_, _)
            | Evidence::OperationAndEdge(_, _)
            | Evidence::OperationAndObligation(_, _)
            | Evidence::ValueAndEdge(_, _) => &[],
        }
    }
    pub fn has_work(&self) -> bool {
        !self.work_slice().is_empty()
    }
    pub fn is_empty(&self) -> bool {
        matches!(self.inner, Evidence::Empty)
    }
    fn storage(&self) -> Option<&ProvenanceStorage> {
        if let Evidence::Heap(inner) = &self.inner {
            Some(inner)
        } else {
            None
        }
    }
    fn storage_mut(&mut self) -> &mut ProvenanceStorage {
        if !matches!(self.inner, Evidence::Heap(_)) {
            let data = SelectedInstructionProvenanceData {
                operations: self.operations_slice().to_vec(),
                values: self.values_slice().to_vec(),
                edges: self.edges_slice().to_vec(),
                obligations: self.obligations_slice().to_vec(),
                work: self.work_slice().to_vec(),
            };
            self.inner = Evidence::Heap(Arc::new(ProvenanceStorage::Plain(data)));
        }
        let Evidence::Heap(storage) = &mut self.inner else {
            unreachable!("promoted above")
        };
        Arc::make_mut(storage)
    }
    fn compact(&mut self) {
        if let Evidence::Heap(storage) = &self.inner {
            let storage = storage.as_ref();
            if let ProvenanceStorage::Inlined(metadata) = storage
                && metadata.has_inlined_metadata()
            {
                return;
            }
            if let Some(inner) = Self::inline(storage.data()) {
                self.inner = inner;
            }
        }
    }
    pub fn push_operation(&mut self, operation: OperationId) {
        if self.operations_slice().contains(&operation) {
            return;
        }
        if let Some(ProvenanceStorage::Plain(data)) = self.storage()
            && let [obligation] = data.obligations.as_slice()
            && data.values.is_empty()
            && data.edges.is_empty()
            && data.work.is_empty()
            && data.operations.is_empty()
        {
            *self = Self::from_operation_obligation(operation, *obligation);
            return;
        }
        if let Evidence::Empty = self.inner {
            self.inner = Evidence::SingleOperation(operation);
            return;
        }
        if let Evidence::SingleValue(value) = self.inner {
            self.inner = Evidence::OperationAndValue(operation, value);
            return;
        }
        if let Evidence::SingleEdge(edge) = self.inner {
            self.inner = Evidence::OperationAndEdge(operation, edge);
            return;
        }
        let entries = &mut self.storage_mut().data_mut().operations;
        entries.push(operation);
        entries.sort_unstable();
        entries.dedup();
    }
    pub fn push_value(&mut self, value: ValueId) {
        if self.values_slice().contains(&value) {
            return;
        }
        if let Evidence::Empty = self.inner {
            self.inner = Evidence::SingleValue(value);
            return;
        }
        if let Evidence::SingleOperation(operation) = self.inner {
            self.inner = Evidence::OperationAndValue(operation, value);
            return;
        }
        if let Evidence::SingleEdge(edge) = self.inner {
            self.inner = Evidence::ValueAndEdge(value, edge);
            return;
        }
        let entries = &mut self.storage_mut().data_mut().values;
        entries.push(value);
        entries.sort_unstable();
        entries.dedup();
    }
    pub fn push_edge(&mut self, edge: EdgeId) {
        if self.edges_slice().contains(&edge) {
            return;
        }
        if let Evidence::Empty = self.inner {
            self.inner = Evidence::SingleEdge(edge);
            return;
        }
        if let Evidence::SingleOperation(operation) = self.inner {
            self.inner = Evidence::OperationAndEdge(operation, edge);
            return;
        }
        if let Evidence::SingleValue(value) = self.inner {
            self.inner = Evidence::ValueAndEdge(value, edge);
            return;
        }
        let entries = &mut self.storage_mut().data_mut().edges;
        entries.push(edge);
        entries.sort_unstable();
        entries.dedup();
    }
    pub fn push_obligation(&mut self, obligation: ObligationId) {
        if self.obligations_slice().contains(&obligation) {
            return;
        }
        if let Evidence::SingleOperation(operation) = self.inner {
            self.inner = Evidence::OperationAndObligation(operation, obligation);
            return;
        }
        let entries = &mut self.storage_mut().data_mut().obligations;
        entries.push(obligation);
        entries.sort_unstable();
        entries.dedup();
    }
    pub fn push_work(&mut self, work: WorkSettlement) {
        self.storage_mut().data_mut().work.push(work);
    }
    pub fn merge_work(&mut self, work: WorkSettlement) {
        let entries = &mut self.storage_mut().data_mut().work;
        if let Some(existing) = entries.iter_mut().find(|entry| entry.site == work.site) {
            existing.units = existing.units.saturating_add(work.units);
        } else {
            entries.push(work);
        }
    }
    /// Union IDs in canonical order, charging repeated work sites once with summed units.
    pub fn merge_from(&mut self, other: &Self) {
        self.merge_evidence(other, true);
    }

    /// Some rewrites publish the first operation as owner, or use values positionally.
    pub fn merge_in_order(&mut self, other: &Self) {
        self.merge_evidence(other, false);
    }

    fn merge_evidence(&mut self, other: &Self, canonical: bool) {
        if other.is_empty() {
            return;
        }
        if self.is_empty() && (!canonical || other.storage().is_none()) {
            *self = other.clone();
            return;
        }
        macro_rules! merge_column {
            ($field:ident, $slice:ident, $extend:ident) => {
                if !other.$slice().is_empty()
                    && !(self.$slice().len() == 1 && self.$slice() == other.$slice())
                {
                    if canonical && (self.$slice().len() + other.$slice().len() > 1) {
                        let entries = &mut self.storage_mut().data_mut().$field;
                        entries.extend_from_slice(other.$slice());
                        entries.sort_unstable();
                        entries.dedup();
                    } else {
                        for &entry in other.$slice() {
                            if !self.$slice().contains(&entry) {
                                self.$extend([entry]);
                            }
                        }
                    }
                }
            };
        }
        merge_column!(operations, operations_slice, extend_operations);
        merge_column!(values, values_slice, extend_values);
        merge_column!(edges, edges_slice, extend_edges);
        merge_column!(obligations, obligations_slice, extend_obligations);
        for &work in other.work_slice() {
            self.merge_work(work);
        }
        if self.inlined_machine().is_none()
            && let Some(machine) = other.inlined_machine()
        {
            self.set_inlined_machine(machine);
        }
        if self.inlined_call_chain().is_empty() && !other.inlined_call_chain().is_empty() {
            self.set_inlined_call_chain(other.inlined_call_chain().to_vec());
        }
        self.extend_inlined_obligations(other.inlined_obligations().iter().copied());
        if canonical {
            self.compact();
        }
    }

    pub fn clear_inlined_context(&mut self) {
        if self.inlined_machine().is_none() && self.inlined_call_chain().is_empty() {
            return;
        }
        if let ProvenanceStorage::Inlined(metadata) = self.storage_mut() {
            metadata.inlined_machine = None;
            metadata.inlined_call_chain.clear();
        }
        self.compact();
    }
    pub fn clear_obligations(&mut self) {
        if !self.obligations_slice().is_empty() {
            self.storage_mut().data_mut().obligations.clear();
            self.compact();
        }
    }
    pub fn take_work(&mut self) -> Vec<WorkSettlement> {
        if !self.has_work() {
            return Vec::new();
        }
        let work = std::mem::take(&mut self.storage_mut().data_mut().work);
        self.compact();
        work
    }
    pub fn canonicalize_values(&mut self) {
        if self.values_slice().len() > 1 {
            let entries = &mut self.storage_mut().data_mut().values;
            entries.sort_unstable();
            entries.dedup();
            self.compact();
        }
    }
    pub fn canonicalize_edges(&mut self) {
        if self.edges_slice().len() > 1 {
            let entries = &mut self.storage_mut().data_mut().edges;
            entries.sort_unstable();
            entries.dedup();
            self.compact();
        }
    }
    pub fn canonicalize(&mut self) {
        if let Evidence::Heap(storage) = &mut self.inner {
            let data = Arc::make_mut(storage).data_mut();
            data.operations.sort_unstable();
            data.operations.dedup();
            data.values.sort_unstable();
            data.values.dedup();
            data.edges.sort_unstable();
            data.edges.dedup();
            data.obligations.sort_unstable();
            data.obligations.dedup();
            self.compact();
        }
    }

    ordered_column!(
        operations,
        OperationId,
        operations_slice,
        push_operation,
        set_operations,
        extend_operations
    );
    ordered_column!(
        values,
        ValueId,
        values_slice,
        push_value,
        set_values,
        extend_values
    );
    ordered_column!(
        edges,
        EdgeId,
        edges_slice,
        push_edge,
        set_edges,
        extend_edges
    );
    ordered_column!(
        obligations,
        ObligationId,
        obligations_slice,
        push_obligation,
        set_obligations,
        extend_obligations
    );
    ordered_column!(
        work,
        WorkSettlement,
        work_slice,
        push_work,
        set_work,
        extend_work
    );
    pub fn clear_values(&mut self) {
        if !self.values_slice().is_empty() {
            self.storage_mut().data_mut().values.clear();
            self.compact();
        }
    }
    pub fn split_obligations(&mut self, start: usize) -> Vec<ObligationId> {
        if start == self.obligations_slice().len() {
            return Vec::new();
        }
        let trailing = self.storage_mut().data_mut().obligations.split_off(start);
        self.compact();
        trailing
    }
    pub fn clear_operations(&mut self) {
        if !self.operations_slice().is_empty() {
            self.storage_mut().data_mut().operations.clear();
            self.compact();
        }
    }
    pub fn clear_work(&mut self) {
        if self.has_work() {
            self.storage_mut().data_mut().work.clear();
            self.compact();
        }
    }
    pub fn has_any_obligations(&self) -> bool {
        !self.obligations_slice().is_empty() || !self.inlined_obligations().is_empty()
    }
    pub fn inlined_machine(&self) -> Option<MachineId> {
        self.storage().and_then(ProvenanceStorage::inlined_machine)
    }

    pub fn set_inlined_machine(&mut self, machine: MachineId) {
        self.storage_mut().ensure_inlined().inlined_machine = Some(machine);
    }

    #[inline]
    pub fn inlined_call_chain(&self) -> &[crate::InlinedCalleeRecord] {
        self.storage()
            .map_or(&[], ProvenanceStorage::inlined_call_chain)
    }

    pub fn set_inlined_call_chain(&mut self, chain: Vec<crate::InlinedCalleeRecord>) {
        if chain.is_empty() {
            if let Evidence::Heap(inner) = &mut self.inner
                && !inner.inlined_call_chain().is_empty()
            {
                let storage = Arc::make_mut(inner);
                if let ProvenanceStorage::Inlined(inlined) = storage {
                    inlined.inlined_call_chain.clear();
                    self.compact();
                }
            }
            return;
        }
        self.storage_mut().ensure_inlined().inlined_call_chain = chain;
    }

    #[inline]
    pub fn inlined_obligations(&self) -> &[(MachineId, ObligationId)] {
        self.storage()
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

    pub fn work_settles_only_claimed_sites(&self) -> bool {
        let Some(storage) = self.storage() else {
            return true;
        };
        let data = storage.data();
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

impl std::fmt::Debug for SelectedInstructionProvenance {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(ProvenanceStorage::Inlined(metadata)) = self.storage()
            && metadata.has_inlined_metadata()
        {
            return std::fmt::Debug::fmt(metadata, formatter);
        }
        formatter
            .debug_struct("SelectedInstructionProvenanceData")
            .field("operations", &self.operations_slice())
            .field("values", &self.values_slice())
            .field("edges", &self.edges_slice())
            .field("obligations", &self.obligations_slice())
            .field("work", &self.work_slice())
            .finish()
    }
}
#[cfg(test)]
mod tests;
