// Inline common instruction evidence and share larger records on copy.

use operation_evidence::provenance::PsiProvenance;
use operation_evidence::provenance::WorkSettlement;
use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId, ValueId};

use std::num::NonZeroU16;
use std::sync::{Arc, LazyLock};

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

// The semantic ID constructors are not const. Initialize each table once in
// static storage so packed evidence can borrow a typed slice without allocating.
const ID_COUNT: usize = 4096;
static STATIC_OPERATION_IDS: LazyLock<[OperationId; ID_COUNT]> = LazyLock::new(|| {
    std::array::from_fn(|index| OperationId::new(index as u64 + 1).expect("one-based ID"))
});
static STATIC_VALUE_IDS: LazyLock<[ValueId; ID_COUNT]> = LazyLock::new(|| {
    std::array::from_fn(|index| ValueId::new(index as u64 + 1).expect("one-based ID"))
});
static STATIC_EDGE_IDS: LazyLock<[EdgeId; ID_COUNT]> = LazyLock::new(|| {
    std::array::from_fn(|index| EdgeId::new(index as u64 + 1).expect("one-based ID"))
});
static STATIC_OBLIGATION_IDS: LazyLock<[ObligationId; ID_COUNT]> = LazyLock::new(|| {
    std::array::from_fn(|index| ObligationId::new(index as u64 + 1).expect("one-based ID"))
});

#[inline]
fn pack(raw: u64) -> Option<NonZeroU16> {
    if raw > ID_COUNT as u64 {
        return None;
    }
    NonZeroU16::new(raw as u16)
}

#[derive(Clone, Default, PartialEq, Eq)]
enum Evidence {
    #[default]
    Empty,
    SingleOperation(OperationId),
    SingleValue(ValueId),
    SingleEdge(EdgeId),
    SingleObligation(ObligationId),
    OpVal16(NonZeroU16, NonZeroU16),
    OpEdge16(NonZeroU16, NonZeroU16),
    ValEdge16(NonZeroU16, NonZeroU16),
    OpObl16(NonZeroU16, NonZeroU16),
    ValObl16(NonZeroU16, NonZeroU16),
    EdgeObl16(NonZeroU16, NonZeroU16),
    OpValEdge16(NonZeroU16, NonZeroU16, NonZeroU16),
    OpValObl16(NonZeroU16, NonZeroU16, NonZeroU16),
    OpEdgeObl16(NonZeroU16, NonZeroU16, NonZeroU16),
    ValEdgeObl16(NonZeroU16, NonZeroU16, NonZeroU16),
    OpValEdgeObl16(NonZeroU16, NonZeroU16, NonZeroU16, NonZeroU16),
    Heap(Arc<ProvenanceStorage>),
}

#[derive(Clone, Default, Eq)]
pub struct SelectedInstructionProvenance {
    inner: Evidence,
}
const _: () = assert!(std::mem::size_of::<SelectedInstructionProvenance>() == 16);

impl PartialEq for SelectedInstructionProvenance {
    fn eq(&self, other: &Self) -> bool {
        match (self.storage(), other.storage()) {
            (Some(_), None) => Self::matches_inline(self, other),
            (None, Some(_)) => Self::matches_inline(other, self),
            (None, None) | (Some(_), Some(_)) => self.inner == other.inner,
        }
    }
}

struct Columns<'a> {
    operations: &'a [OperationId],
    values: &'a [ValueId],
    edges: &'a [EdgeId],
    obligations: &'a [ObligationId],
}

impl Columns<'_> {
    #[inline]
    fn inline(self) -> Option<Evidence> {
        Some(
            match (self.operations, self.values, self.edges, self.obligations) {
                ([], [], [], []) => Evidence::Empty,
                ([operation], [], [], []) => Evidence::SingleOperation(*operation),
                ([], [value], [], []) => Evidence::SingleValue(*value),
                ([], [], [edge], []) => Evidence::SingleEdge(*edge),
                ([], [], [], [obligation]) => Evidence::SingleObligation(*obligation),
                ([operation], [value], [], []) => {
                    Evidence::OpVal16(pack(operation.get())?, pack(value.get())?)
                }
                ([operation], [], [edge], []) => {
                    Evidence::OpEdge16(pack(operation.get())?, pack(edge.get())?)
                }
                ([], [value], [edge], []) => {
                    Evidence::ValEdge16(pack(value.get())?, pack(edge.get())?)
                }
                ([operation], [], [], [obligation]) => {
                    Evidence::OpObl16(pack(operation.get())?, pack(obligation.get())?)
                }
                ([], [value], [], [obligation]) => {
                    Evidence::ValObl16(pack(value.get())?, pack(obligation.get())?)
                }
                ([], [], [edge], [obligation]) => {
                    Evidence::EdgeObl16(pack(edge.get())?, pack(obligation.get())?)
                }
                ([operation], [value], [edge], []) => Evidence::OpValEdge16(
                    pack(operation.get())?,
                    pack(value.get())?,
                    pack(edge.get())?,
                ),
                ([operation], [value], [], [obligation]) => Evidence::OpValObl16(
                    pack(operation.get())?,
                    pack(value.get())?,
                    pack(obligation.get())?,
                ),
                ([operation], [], [edge], [obligation]) => Evidence::OpEdgeObl16(
                    pack(operation.get())?,
                    pack(edge.get())?,
                    pack(obligation.get())?,
                ),
                ([], [value], [edge], [obligation]) => Evidence::ValEdgeObl16(
                    pack(value.get())?,
                    pack(edge.get())?,
                    pack(obligation.get())?,
                ),
                ([operation], [value], [edge], [obligation]) => Evidence::OpValEdgeObl16(
                    pack(operation.get())?,
                    pack(value.get())?,
                    pack(edge.get())?,
                    pack(obligation.get())?,
                ),
                _ => return None,
            },
        )
    }
}

macro_rules! push_id {
    ($push:ident, $id:ty, $column:ident, $slice:ident) => {
        #[inline]
        pub fn $push(&mut self, entry: $id) {
            if self.$slice().is_empty() && self.storage().is_none() {
                let mut columns = self.columns();
                columns.$column = std::slice::from_ref(&entry);
                if let Some(inner) = columns.inline() {
                    self.inner = inner;
                    return;
                }
            } else if self.$slice().contains(&entry) {
                return;
            }
            let entries = &mut self.storage_mut().data_mut().$column;
            entries.push(entry);
            entries.sort_unstable();
            entries.dedup();
        }
    };
}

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
    fn matches_inline(&self, inline: &Self) -> bool {
        self.inlined_machine().is_none()
            && self.inlined_call_chain().is_empty()
            && self.inlined_obligations().is_empty()
            && !self.has_work()
            && self.operations_slice() == inline.operations_slice()
            && self.values_slice() == inline.values_slice()
            && self.edges_slice() == inline.edges_slice()
            && self.obligations_slice() == inline.obligations_slice()
    }
    fn inline(data: &SelectedInstructionProvenanceData) -> Option<Evidence> {
        if !data.work.is_empty() {
            return None;
        }
        Columns {
            operations: &data.operations,
            values: &data.values,
            edges: &data.edges,
            obligations: &data.obligations,
        }
        .inline()
    }
    #[inline]
    fn columns(&self) -> Columns<'_> {
        Columns {
            operations: self.operations_slice(),
            values: self.values_slice(),
            edges: self.edges_slice(),
            obligations: self.obligations_slice(),
        }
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
        if let (Some(first), Some(second)) = (pack(operation.get()), pack(value.get())) {
            return Self {
                inner: Evidence::OpVal16(first, second),
            };
        }
        Self::from_data(SelectedInstructionProvenanceData {
            operations: vec![operation],
            values: vec![value],
            ..Default::default()
        })
    }
    #[inline]
    pub fn from_operation_edge(operation: OperationId, edge: EdgeId) -> Self {
        if let (Some(first), Some(second)) = (pack(operation.get()), pack(edge.get())) {
            return Self {
                inner: Evidence::OpEdge16(first, second),
            };
        }
        Self::from_data(SelectedInstructionProvenanceData {
            operations: vec![operation],
            edges: vec![edge],
            ..Default::default()
        })
    }
    #[inline]
    pub fn from_value_edge(value: ValueId, edge: EdgeId) -> Self {
        if let (Some(first), Some(second)) = (pack(value.get()), pack(edge.get())) {
            return Self {
                inner: Evidence::ValEdge16(first, second),
            };
        }
        Self::from_data(SelectedInstructionProvenanceData {
            values: vec![value],
            edges: vec![edge],
            ..Default::default()
        })
    }
    #[inline]
    pub fn from_operation_obligation(operation: OperationId, obligation: ObligationId) -> Self {
        if let (Some(first), Some(second)) = (pack(operation.get()), pack(obligation.get())) {
            return Self {
                inner: Evidence::OpObl16(first, second),
            };
        }
        Self::from_data(SelectedInstructionProvenanceData {
            operations: vec![operation],
            obligations: vec![obligation],
            ..Default::default()
        })
    }
    #[inline]
    pub fn operations_slice(&self) -> &[OperationId] {
        match &self.inner {
            Evidence::SingleOperation(entry) => std::slice::from_ref(entry),
            Evidence::OpVal16(id, _)
            | Evidence::OpEdge16(id, _)
            | Evidence::OpObl16(id, _)
            | Evidence::OpValEdge16(id, _, _)
            | Evidence::OpValObl16(id, _, _)
            | Evidence::OpEdgeObl16(id, _, _)
            | Evidence::OpValEdgeObl16(id, _, _, _) => {
                std::slice::from_ref(&STATIC_OPERATION_IDS[usize::from(id.get() - 1)])
            }
            Evidence::Heap(storage) => &storage.data().operations,
            Evidence::Empty
            | Evidence::SingleValue(..)
            | Evidence::SingleEdge(..)
            | Evidence::SingleObligation(..)
            | Evidence::ValEdge16(..)
            | Evidence::ValObl16(..)
            | Evidence::EdgeObl16(..)
            | Evidence::ValEdgeObl16(..) => &[],
        }
    }
    #[inline]
    pub fn values_slice(&self) -> &[ValueId] {
        match &self.inner {
            Evidence::SingleValue(entry) => std::slice::from_ref(entry),
            Evidence::OpVal16(_, id)
            | Evidence::ValEdge16(id, _)
            | Evidence::ValObl16(id, _)
            | Evidence::OpValEdge16(_, id, _)
            | Evidence::OpValObl16(_, id, _)
            | Evidence::ValEdgeObl16(id, _, _)
            | Evidence::OpValEdgeObl16(_, id, _, _) => {
                std::slice::from_ref(&STATIC_VALUE_IDS[usize::from(id.get() - 1)])
            }
            Evidence::Heap(storage) => &storage.data().values,
            Evidence::Empty
            | Evidence::SingleOperation(..)
            | Evidence::SingleEdge(..)
            | Evidence::SingleObligation(..)
            | Evidence::OpEdge16(..)
            | Evidence::OpObl16(..)
            | Evidence::EdgeObl16(..)
            | Evidence::OpEdgeObl16(..) => &[],
        }
    }
    #[inline]
    pub fn edges_slice(&self) -> &[EdgeId] {
        match &self.inner {
            Evidence::SingleEdge(entry) => std::slice::from_ref(entry),
            Evidence::OpEdge16(_, id)
            | Evidence::ValEdge16(_, id)
            | Evidence::EdgeObl16(id, _)
            | Evidence::OpValEdge16(_, _, id)
            | Evidence::OpEdgeObl16(_, id, _)
            | Evidence::ValEdgeObl16(_, id, _)
            | Evidence::OpValEdgeObl16(_, _, id, _) => {
                std::slice::from_ref(&STATIC_EDGE_IDS[usize::from(id.get() - 1)])
            }
            Evidence::Heap(storage) => &storage.data().edges,
            Evidence::Empty
            | Evidence::SingleOperation(..)
            | Evidence::SingleValue(..)
            | Evidence::SingleObligation(..)
            | Evidence::OpVal16(..)
            | Evidence::OpObl16(..)
            | Evidence::ValObl16(..)
            | Evidence::OpValObl16(..) => &[],
        }
    }
    #[inline]
    pub fn obligations_slice(&self) -> &[ObligationId] {
        match &self.inner {
            Evidence::SingleObligation(entry) => std::slice::from_ref(entry),
            Evidence::OpObl16(_, id)
            | Evidence::ValObl16(_, id)
            | Evidence::EdgeObl16(_, id)
            | Evidence::OpValObl16(_, _, id)
            | Evidence::OpEdgeObl16(_, _, id)
            | Evidence::ValEdgeObl16(_, _, id)
            | Evidence::OpValEdgeObl16(_, _, _, id) => {
                std::slice::from_ref(&STATIC_OBLIGATION_IDS[usize::from(id.get() - 1)])
            }
            Evidence::Heap(storage) => &storage.data().obligations,
            Evidence::Empty
            | Evidence::SingleOperation(..)
            | Evidence::SingleValue(..)
            | Evidence::SingleEdge(..)
            | Evidence::OpVal16(..)
            | Evidence::OpEdge16(..)
            | Evidence::ValEdge16(..)
            | Evidence::OpValEdge16(..) => &[],
        }
    }
    #[inline]
    pub fn work_slice(&self) -> &[WorkSettlement] {
        self.storage().map_or(&[], |storage| &storage.data().work)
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
    push_id!(push_operation, OperationId, operations, operations_slice);
    push_id!(push_value, ValueId, values, values_slice);
    push_id!(push_edge, EdgeId, edges, edges_slice);
    push_id!(
        push_obligation,
        ObligationId,
        obligations,
        obligations_slice
    );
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

#[cfg(test)]
mod packing_tests {
    use super::{
        EdgeId, ObligationId, OperationId, SelectedInstructionProvenance as Provenance,
        SelectedInstructionProvenanceData, ValueId,
    };

    #[test]
    fn every_small_shape_stays_inline_and_matches_shared_storage() {
        assert_eq!(std::mem::size_of::<Provenance>(), 16);
        assert_eq!(std::mem::align_of::<Provenance>(), 8);
        let operation = OperationId::new(1).unwrap();
        let value = ValueId::new(27).unwrap();
        let obligation = ObligationId::new(4096).unwrap();
        let edge = EdgeId::new(3000).unwrap();
        for mask in 0..16 {
            let mut actual = Provenance::default();
            let mut expected = SelectedInstructionProvenanceData::default();
            if mask & 1 != 0 {
                actual.push_operation(operation);
                expected.operations.push(operation);
            }
            if mask & 2 != 0 {
                actual.push_value(value);
                expected.values.push(value);
            }
            if mask & 4 != 0 {
                actual.push_obligation(obligation);
                expected.obligations.push(obligation);
            }
            if mask & 8 != 0 {
                actual.push_edge(edge);
                expected.edges.push(edge);
            }
            assert!(actual.storage().is_none());
            assert_eq!(actual.operations_slice(), expected.operations);
            assert_eq!(actual.values_slice(), expected.values);
            assert_eq!(actual.obligations_slice(), expected.obligations);
            assert_eq!(actual.edges_slice(), expected.edges);
            let mut shared = Provenance::from_data(expected);
            assert!(shared.storage().is_none());
            assert_eq!(shared, actual);
            shared.storage_mut();
            assert_eq!(actual, shared);
            assert_eq!(shared, actual);
            shared.compact();
            assert!(shared.storage().is_none());
            assert_eq!(actual, shared);
        }
    }

    #[test]
    fn wide_ids_stay_inline_alone_and_survive_shared_edits() {
        let operation = OperationId::new(4096).unwrap();
        let edge = EdgeId::new(1).unwrap();
        for raw in [4097, u64::MAX] {
            let value = ValueId::new(raw).unwrap();
            let obligation = ObligationId::new(raw).unwrap();
            let mut actual = Provenance::from_value(value);
            assert!(actual.storage().is_none());
            actual.push_operation(operation);
            assert!(actual.storage().is_some());
            assert_eq!(actual, Provenance::from_operation_value(operation, value));
            actual.extend_edges([edge]);
            actual.set_obligations(vec![obligation]);
            actual.compact();
            assert_eq!(actual.operations_slice(), [operation]);
            assert_eq!(actual.values_slice(), [value]);
            assert_eq!(actual.edges_slice(), [edge]);
            assert_eq!(actual.obligations_slice(), [obligation]);
            let mut reverse = Provenance::default();
            reverse.push_obligation(obligation);
            assert!(reverse.storage().is_none());
            reverse.push_edge(edge);
            reverse.extend_values([value]);
            reverse.set_operations(vec![operation]);
            assert_eq!(actual, reverse);
            actual.clear_values();
            actual.set_edges(vec![]);
            assert_eq!(
                actual,
                Provenance::from_operation_obligation(operation, obligation)
            );
            actual.clear_obligations();
            assert!(actual.storage().is_none());
            assert_eq!(actual, Provenance::from_operation(operation));

            let wide_edge = EdgeId::new(raw).unwrap();
            let wide_operation = OperationId::new(raw).unwrap();
            let pair = Provenance::from_operation_edge(wide_operation, wide_edge);
            assert!(pair.storage().is_some());
            assert_eq!(pair.edges_slice(), [wide_edge]);
            assert_eq!(pair.operations_slice(), [wide_operation]);
            let pair = Provenance::from_value_edge(value, wide_edge);
            assert!(pair.storage().is_some());
            assert_eq!(pair.values_slice(), [value]);
            assert_eq!(pair.edges_slice(), [wide_edge]);
        }
    }
}
