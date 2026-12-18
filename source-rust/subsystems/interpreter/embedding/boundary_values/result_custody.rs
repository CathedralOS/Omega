#![deny(clippy::wildcard_enum_match_arm)]
// Measures and charges retained cell and byte custody for a completed invocation result.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::TerminalExecutionResult;
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::{CompletedReturn, TerminalExecution};
use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::provider_storage::{
    ProviderStorageBinding, ProviderStorageSlot, ResidentStorageSlot,
};
use crate::storage::structural_storage::{StorageKey, cells};
use arena::{Handle, HandleSet};
use build_model::contracts::{EvaluationAccountingError, EvaluationResource};
use std::marker::PhantomData;

pub(crate) struct ResultCustody<'storage> {
    cells: u64,         // Starts at 1 for the returned root value itself.
    payload_bytes: u64, // Deduplicated retained byte payload across all reachable views.
    byte_backing_identities: crate::SortedIdSet<usize>, // Prevents double-charging aliased byte backings.
    allocations: HandleSet<ProviderStorageSlot>, // Deduplicates reachable provider allocations.
    residents: HandleSet<ResidentStorageSlot>,   // Deduplicates reachable resident storage slots.
    _storage_lifetime: PhantomData<&'storage ByteSequenceView>,
}

fn count_overflow() -> TerminalInterpretError {
    TerminalInterpretError::Storage(EvaluationAccountingError::CounterOverflow(
        EvaluationResource::ResultCustody,
    ))
}

impl<'storage> ResultCustody<'storage> {
    fn new() -> Self {
        Self {
            cells: 1,
            payload_bytes: 0,
            byte_backing_identities: crate::SortedIdSet::new(),
            allocations: HandleSet::new(),
            residents: HandleSet::new(),
            _storage_lifetime: PhantomData,
        }
    }

    pub(crate) fn add_cells(&mut self, count: usize) -> Result<(), TerminalInterpretError> {
        self.cells = self
            .cells
            .checked_add(u64::try_from(count).map_err(|_| count_overflow())?)
            .ok_or_else(count_overflow)?;
        Ok(())
    }

    pub(crate) fn rows<K: StorageKey, Value>(
        &mut self,
        rows: &impl std::borrow::Borrow<std::collections::BTreeMap<K, Value>>,
        root: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        self.add_cells(cells(rows, root).count())
    }

    fn rows_with<K: StorageKey + 'storage, Value: 'storage>(
        &mut self,
        rows: &'storage impl std::borrow::Borrow<std::collections::BTreeMap<K, Value>>,
        root: &StructuralRuntimePlace,
        mut visit: impl FnMut(&mut Self, &'storage Value) -> Result<(), TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        for (_, value) in cells(rows, root) {
            self.add_cells(1)?;
            visit(self, value)?;
        }
        Ok(())
    }

    pub(crate) fn bytes(
        &mut self,
        view: &'storage ByteSequenceView,
    ) -> Result<(), TerminalInterpretError> {
        let backing_identity = view.backing_identity();
        if self.byte_backing_identities.insert(backing_identity) {
            self.payload_bytes = self
                .payload_bytes
                .checked_add(
                    u64::try_from(view.retained_payload_bytes()).map_err(|_| count_overflow())?,
                )
                .ok_or_else(count_overflow)?;
        }
        Ok(())
    }

    pub(crate) fn binding(
        &mut self,
        binding: &'storage ByteSequenceBinding,
    ) -> Result<(), TerminalInterpretError> {
        match binding {
            ByteSequenceBinding::Immutable(view) => self.bytes(view)?,
            ByteSequenceBinding::Representation(view) => self.element_view(view)?,
            ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {}
        }
        Ok(())
    }

    pub(crate) fn element_view(
        &mut self,
        view: &'storage crate::storage::element_views::ElementView,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(bytes) = view.retained_bytes() {
            self.bytes(bytes)?;
        }
        Ok(())
    }

    pub(crate) fn reference(
        &mut self,
        reference: &'storage crate::storage::reference::ReferenceReferent,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(binding) = &reference.byte_owner {
            self.binding(binding)?;
        }
        if let Some(view) = &reference.collection_loan {
            self.element_view(view)?;
        }
        if let Some(loan) = &reference.primitive_loan {
            self.endpoint(&loan.storage.endpoint)?;
        }
        if let Some(region) = &reference.byte_region {
            self.endpoint(&region.endpoint)?;
        }
        Ok(())
    }

    fn endpoint(
        &mut self,
        endpoint: &'storage PrimitiveStorageEndpoint,
    ) -> Result<(), TerminalInterpretError> {
        match endpoint {
            PrimitiveStorageEndpoint::RepresentationByte(byte) => self.element_view(&byte.view)?,
            PrimitiveStorageEndpoint::ViewByte { bytes, .. } => self.bytes(bytes)?,
            PrimitiveStorageEndpoint::Projection { fragments, .. } => {
                for fragment in fragments {
                    self.endpoint(&fragment.storage.endpoint)?;
                }
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::Scalar(_)
            | PrimitiveStorageEndpoint::ScalarField(_)
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. } => {}
        }
        Ok(())
    }

    pub(crate) fn provider(
        &mut self,
        execution: &'storage TerminalExecution<'_>,
        binding: ProviderStorageBinding,
    ) -> Result<(), TerminalInterpretError> {
        if !self.allocations.contains(&binding.allocation) {
            if !matches!(
                execution
                    .provider_storage
                    .allocations
                    .get(binding.allocation),
                ProviderStorageSlot::Live { .. }
            ) {
                return Err(malformed());
            }
            self.allocations.insert(binding.allocation);
            self.add_cells(1)?;
        }
        if binding.resident != Handle::default() && !self.residents.contains(&binding.resident) {
            match execution.provider_storage.residents.get(binding.resident) {
                ResidentStorageSlot::Live { cells, .. } => {
                    self.residents.insert(binding.resident);
                    self.add_cells(cells.len().max(1))?;
                    for custody in cells {
                        custody.storage.measure_result_custody(execution, self)?;
                    }
                }
                ResidentStorageSlot::PlainElements { elements, .. } => {
                    self.residents.insert(binding.resident);
                    self.add_cells(elements.len().max(1))?;
                    for position in 0..elements.len() {
                        if let Some(element) = elements.element(position) {
                            execution.measure_result_storage(
                                &StructuralRuntimePlace::from(element),
                                self,
                            )?;
                        }
                    }
                }
                ResidentStorageSlot::Empty => return Err(malformed()),
            }
        }
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn charge_completed_result(
        &self,
        completed: &CompletedReturn,
    ) -> Result<(), TerminalInterpretError> {
        let Some(account) = &self.account else {
            return Ok(());
        };
        let mut custody = ResultCustody::new();
        match &completed.value {
            TerminalExecutionResult::Unit | TerminalExecutionResult::Scalar(_) => {}
            TerminalExecutionResult::ScalarCase(result) => {
                custody.add_cells(result.value().fields.len())?
            }
            TerminalExecutionResult::ScalarArray(result) => {
                custody.add_cells(result.value.elements().len())?
            }
            TerminalExecutionResult::Structural(result) => {
                // Returned byte-sequence and element-view descriptors carry their retained
                // backing directly on `completed`, so only general structural values walk
                // the interpreter's structural storage tables.
                if completed.byte_sequence.is_none() && completed.element_view.is_none() {
                    self.measure_result_storage(
                        &StructuralRuntimePlace::from(&result.value),
                        &mut custody,
                    )?;
                }
            }
        }
        if let Some(binding) = &completed.byte_sequence {
            custody.binding(binding)?;
        }
        if let Some(view) = &completed.element_view {
            custody.element_view(view)?;
        }
        account
            .charge_result_custody(custody.cells, custody.payload_bytes)
            .map_err(TerminalInterpretError::Storage)
    }

    fn measure_result_storage<'storage>(
        &'storage self,
        root: &StructuralRuntimePlace,
        custody: &mut ResultCustody<'storage>,
    ) -> Result<(), TerminalInterpretError> {
        custody.rows(&self.structural_scalar_fields, root)?;
        custody.rows(&self.structural_primitive_storage, root)?;
        custody.rows(&self.structural_cases, root)?;
        custody.rows(&self.structural_host_atoms, root)?;
        custody.rows(&self.original_storage_roots, root)?;
        custody.rows(&self.provider_storage.completed_profiles, root)?;
        custody.rows(&self.array_initialization.rows, root)?;
        custody.rows_with(&self.structural_byte_storage, root, |custody, storage| {
            storage.measure_result_custody(custody)
        })?;
        custody.rows_with(
            &self.structural_byte_sequence_fields,
            root,
            |custody, binding| custody.binding(binding),
        )?;
        custody.rows_with(
            &self.structural_byte_descriptors,
            root,
            |custody, binding| custody.binding(binding),
        )?;
        custody.rows_with(
            &self.structural_element_view_fields,
            root,
            |custody, view| custody.element_view(view),
        )?;
        custody.rows_with(&self.reference_referents, root, |custody, reference| {
            custody.reference(reference)
        })?;
        custody.rows_with(
            &self.provider_storage.descriptors,
            root,
            |custody, binding| custody.provider(self, *binding),
        )?;
        self.activation_storage
            .measure_result_custody(root, custody)
    }
}
