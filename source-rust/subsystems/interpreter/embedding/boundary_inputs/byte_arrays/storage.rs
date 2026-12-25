// Dual-mode byte-array backing (`Local` bytes vs. resident-promoted `Cells`)
// and byte-array read/write/snapshot dispatch across runtime, component, and frame homes.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalScalarValue};
use crate::engine::custody::fixed_index_step;
use crate::engine::execution::TerminalExecution;
use crate::engine::execution::frame_field_mut;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::primitive_storage::encoding::unsigned_byte_scalar;
use crate::storage::scalar_array::PackedScalarArrayValue;
#[cfg(test)]
use crate::storage::scalar_storage::TerminalScalarBacking;
use crate::storage::scalar_storage::{ScalarCell, TerminalScalarBackingHandle};
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, PlaceId, StructuralTypeId};
#[cfg(test)]
use std::rc::Rc;

#[derive(Clone)]
pub(crate) struct StructuralByteArrayStorage {
    pub(crate) structural_type: StructuralTypeId,
    backing: StructuralByteArrayBacking, // Starts `Local`; promotes to `Cells` on first resident-cell install.
    account: Option<EvaluationInvocationAccount>,
}

// We keep byte arrays as a compact contiguous `ByteSequenceView` until a host
// installs a resident `TerminalScalarBacking` cell, at which point we promote
// the whole array to per-element `PackedScalarArrayValue` cells.
#[derive(Clone)]
enum StructuralByteArrayBacking {
    Local(ByteSequenceView),
    Cells(PackedScalarArrayValue),
}

pub(crate) struct PreparedStructuralByteArrayReplacement {
    retained: StructuralByteArrayStorage,
    values: ByteSequenceView,
}

impl PreparedStructuralByteArrayReplacement {
    pub(crate) fn commit(mut self) -> Result<StructuralByteArrayStorage, TerminalInterpretError> {
        for (index, byte) in self.values.bytes().iter().enumerate() {
            self.retained.replace_byte(index, *byte)?;
        }
        Ok(self.retained)
    }
}

impl StructuralByteArrayStorage {
    pub(crate) fn new(
        structural_type: StructuralTypeId,
        bytes: ByteSequenceView,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Self {
        Self {
            structural_type,
            backing: StructuralByteArrayBacking::Local(bytes),
            account: account.cloned(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => bytes.len(),
            StructuralByteArrayBacking::Cells(cells) => cells.len(),
        }
    }

    pub(crate) fn local_view(&self) -> Option<&ByteSequenceView> {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => Some(bytes),
            _ => None,
        }
    }

    pub(crate) fn local_view_mut(&mut self) -> Option<&mut ByteSequenceView> {
        match &mut self.backing {
            StructuralByteArrayBacking::Local(bytes) => Some(bytes),
            _ => None,
        }
    }

    pub(crate) fn packed(&self) -> Option<&PackedScalarArrayValue> {
        match &self.backing {
            StructuralByteArrayBacking::Cells(cells) => Some(cells),
            _ => None,
        }
    }

    pub(crate) fn measure_result_custody<'storage>(
        &'storage self,
        custody: &mut crate::boundary::result_custody::ResultCustody<'storage>,
    ) -> Result<(), TerminalInterpretError> {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => custody.bytes(bytes),
            StructuralByteArrayBacking::Cells(cells) => custody.add_cells(cells.len()),
        }
    }

    pub(crate) fn has_residents(&self) -> bool {
        self.packed().is_some_and(|cells| {
            cells
                .cells()
                .iter()
                .any(|cell| matches!(cell, ScalarCell::Resident { .. }))
        })
    }

    pub(crate) fn prepare_replacement(
        &self,
        incoming: &Self,
    ) -> Result<Option<PreparedStructuralByteArrayReplacement>, TerminalInterpretError> {
        let Some((index, resident)) = self.packed().and_then(|cells| {
            cells
                .cells()
                .iter()
                .enumerate()
                .find(|(_, cell)| matches!(cell, ScalarCell::Resident { .. }))
        }) else {
            return Ok(None);
        };
        if self.structural_type != incoming.structural_type || self.len() != incoming.len() {
            return Err(malformed());
        }
        let resident = resident.clone();
        let mut retained = self.clone();
        let account = retained.account.clone();
        retained.prepare_resident_install(index, &resident, account.as_ref())?;
        Ok(Some(PreparedStructuralByteArrayReplacement {
            retained,
            values: incoming.copy_snapshot()?,
        }))
    }

    pub(crate) fn read_view(&self) -> Result<crate::TerminalByteRead<'_>, TerminalInterpretError> {
        self.read_window(0, self.len())
    }

    pub(crate) fn read_window(
        &self,
        start: usize,
        end: usize,
    ) -> Result<crate::TerminalByteRead<'_>, TerminalInterpretError> {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => Ok(crate::TerminalByteRead::contiguous(
                bytes.bytes().get(start..end).ok_or(malformed())?,
            )),
            StructuralByteArrayBacking::Cells(cells) => {
                crate::TerminalByteRead::cells(cells.cells().get(start..end).ok_or(malformed())?)
            }
        }
    }

    pub(crate) fn read(&self, index: usize) -> Result<u8, TerminalInterpretError> {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => {
                bytes.get(index).copied().ok_or(malformed())
            }
            StructuralByteArrayBacking::Cells(cells) => {
                scalar_byte(&cells.element(index)?.ok_or(malformed())?)
            }
        }
    }

    pub(crate) fn copy_snapshot(&self) -> Result<ByteSequenceView, TerminalInterpretError> {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => Ok(ByteSequenceView::new(
                ByteSequenceStorage::copy(bytes.bytes(), self.account.as_ref())?,
            )),
            StructuralByteArrayBacking::Cells(cells) => {
                Ok(ByteSequenceView::new(ByteSequenceStorage::from_values(
                    cells.len(),
                    (0..cells.len())
                        .map(|index| scalar_byte(&cells.element(index)?.ok_or(malformed())?)),
                    self.account.as_ref(),
                )?))
            }
        }
    }

    // Moving (`transfer == true`) preserves any resident host cells; copying
    // takes an independent byte snapshot so guest copies never alias residents.
    pub(crate) fn relocated(&self, transfer: bool) -> Result<Self, TerminalInterpretError> {
        if transfer {
            return Ok(self.clone());
        }
        Ok(Self::new(
            self.structural_type,
            self.copy_snapshot()?,
            self.account.as_ref(),
        ))
    }

    pub(crate) fn replace_byte(
        &mut self,
        index: usize,
        byte: u8,
    ) -> Result<(), TerminalInterpretError> {
        match &mut self.backing {
            StructuralByteArrayBacking::Local(bytes) => bytes.replace_byte(index, byte),
            StructuralByteArrayBacking::Cells(cells) => {
                cells.set_element(index, unsigned_byte_scalar(byte)?)
            }
        }
    }

    pub(crate) fn capture_scalar(
        &self,
        index: usize,
    ) -> Result<(TerminalScalarValue, Option<TerminalScalarBackingHandle>), TerminalInterpretError>
    {
        match &self.backing {
            StructuralByteArrayBacking::Local(bytes) => Ok((
                unsigned_byte_scalar(*bytes.get(index).ok_or(malformed())?)?,
                None,
            )),
            StructuralByteArrayBacking::Cells(cells) => {
                let cell = cells.cell(index).ok_or(malformed())?;
                Ok((
                    cell.read()?,
                    match cell {
                        ScalarCell::Local(_) => None,
                        ScalarCell::Resident { backing, .. } => Some(backing.clone()),
                    },
                ))
            }
        }
    }

    pub(crate) fn prepare_resident_install(
        &mut self,
        index: usize,
        resident: &ScalarCell,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), TerminalInterpretError> {
        match &mut self.backing {
            StructuralByteArrayBacking::Local(bytes) => {
                let mut cells = PackedScalarArrayValue::from_bytes(
                    self.structural_type,
                    bytes.bytes(),
                    account,
                )?;
                cells.prepare_resident_install(index, resident)?;
                self.backing = StructuralByteArrayBacking::Cells(cells);
                self.account = account.cloned();
                Ok(())
            }
            StructuralByteArrayBacking::Cells(cells) => {
                cells.prepare_resident_install(index, resident)
            }
        }
    }

    pub(crate) fn install_resident(
        &mut self,
        index: usize,
        resident: ScalarCell,
    ) -> Result<(), TerminalInterpretError> {
        let StructuralByteArrayBacking::Cells(cells) = &mut self.backing else {
            return Err(malformed());
        };
        cells.install_resident(index, resident)
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum ArrayStorageHome {
    Runtime, // Lives in `structural_byte_storage` or lazy `array_initialization` zeroed storage.
    Component, // Borrowed across a component boundary in `component_byte_arrays`.
    Frame {
        depth: usize, // Call-stack frame depth (current frame or a stored caller frame).
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ArrayStorage {
    pub(crate) referent: StructuralRuntimePlace,
    pub(crate) home: ArrayStorageHome,
}

impl From<StructuralRuntimePlace> for ArrayStorage {
    fn from(referent: StructuralRuntimePlace) -> Self {
        Self {
            referent,
            home: ArrayStorageHome::Runtime,
        }
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn checked_byte_array_extent(
        &self,
        storage: &ArrayStorage,
        ty: StructuralTypeId,
    ) -> Option<u64> {
        if storage.home == ArrayStorageHome::Component {
            let lender = self.component_byte_arrays.get(&storage.referent)?;
            return u64::try_from(lender.cells.cells().len()).ok();
        }
        super::byte_array_length(&self.structural_types(), ty)
    }

    pub(crate) fn stored_byte_array_read_view(
        &self,
        storage: &ArrayStorage,
        start: usize,
        end: usize,
    ) -> Result<crate::storage::byte_sequences::read::TerminalByteRead<'_>, TerminalInterpretError>
    {
        use crate::storage::byte_sequences::read::TerminalByteRead;
        match storage.home {
            ArrayStorageHome::Component => TerminalByteRead::cells(
                self.component_byte_arrays
                    .require(&storage.referent)?
                    .cells
                    .cells()
                    .get(start..end)
                    .ok_or(malformed())?,
            ),
            ArrayStorageHome::Runtime => {
                if let Some(bytes) = self.structural_byte_storage.get(&storage.referent) {
                    return bytes.read_window(start, end);
                }
                if start == 0 && end == 0 && self.initialized_empty_byte_array(&storage.referent)? {
                    return Ok(TerminalByteRead::contiguous(&[]));
                }
                if let Some((_, length)) = self
                    .array_initialization
                    .zero_byte_array(&self.structural_types(), &storage.referent)?
                {
                    if start > end || end > length {
                        return Err(malformed());
                    }
                    return Ok(TerminalByteRead::zeroed(end - start));
                }
                Err(malformed())
            }
            ArrayStorageHome::Frame { depth, place, .. } => {
                let (base, limit) = self.frame_byte_array_window(storage)?;
                let range = checked_frame_byte_slice(base, limit, start, end)?;
                let values = self.frame_array(depth, place).ok_or(malformed())?;
                TerminalByteRead::cells(values.cells().get(range).ok_or(malformed())?)
            }
        }
    }

    pub(crate) fn frame_array(
        &self,
        depth: usize,
        place: PlaceId,
    ) -> Option<&PackedScalarArrayValue> {
        if depth == self.call_stack.current() {
            self.scalar_array_values.backing(&place)
        } else {
            self.call_stack
                .get(depth)?
                .scalar_array_values
                .backing(&place)
        }
    }

    pub(crate) fn frame_byte_array_window(
        &self,
        storage: &ArrayStorage,
    ) -> Result<(usize, usize), TerminalInterpretError> {
        let ArrayStorageHome::Frame {
            depth,
            place,
            structural_type,
        } = storage.home
        else {
            return Err(malformed());
        };
        let array = self
            .frame_array(depth, place)
            .ok_or_else(|| malformed().in_reference_formation("frame byte array home"))?;
        let types = self.structural_types();
        let (scalar, count) = types
            .scalar_array_leaf_shape(structural_type)
            .ok_or_else(|| malformed().in_reference_formation("frame byte array scalar shape"))?;
        if array.structural_type != structural_type
            || u64::try_from(array.len()).ok() != Some(count)
            || !matches!(scalar, semantic_vocabulary::ScalarType::Integer(integer) if integer.bits() == Some(8) && !integer.is_address() && integer.sign() == IntegerSign::Unsigned)
        {
            return Err(malformed().in_reference_formation("frame byte array type or extent"));
        }
        let mut selected = structural_type;
        let mut offset = 0usize;
        for segment in &storage.referent.path {
            let (element, index, _) = fixed_index_step(&types, selected, segment)
                .map_err(|error| error.in_reference_formation("frame byte array projection"))?;
            let child_count = match types.declaration(&element)?.shape {
                terminal_psi::StructuralTypeShape::PrimitiveScalar(_) => 1,
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::Record { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::Sum { .. }
                | terminal_psi::StructuralTypeShape::Mixed { .. }
                | terminal_psi::StructuralTypeShape::TargetSum { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => {
                    types.scalar_array_leaf_shape(element).ok_or(malformed())?.1
                }
            };
            offset = offset
                .checked_add(
                    usize::try_from(index.checked_mul(child_count).ok_or(malformed())?)
                        .map_err(|_| malformed())?,
                )
                .ok_or(malformed())?;
            selected = element;
        }
        let length =
            usize::try_from(super::byte_array_length(&types, selected).ok_or_else(|| {
                malformed().in_reference_formation("frame byte array selected shape")
            })?)
            .map_err(|_| malformed())?;
        let end = offset
            .checked_add(length)
            .filter(|end| *end <= array.len())
            .ok_or(malformed())?;
        Ok((offset, end))
    }

    pub(crate) fn stored_byte_array_length(
        &self,
        storage: &ArrayStorage,
    ) -> Result<usize, TerminalInterpretError> {
        match storage.home {
            ArrayStorageHome::Component => Ok(self
                .component_byte_arrays
                .require(&storage.referent)?
                .cells
                .cells()
                .len()),
            ArrayStorageHome::Runtime => {
                if let Some(length) = self.runtime_byte_array_length(&storage.referent)? {
                    Ok(length)
                } else if self.initialized_empty_byte_array(&storage.referent)? {
                    Ok(0)
                } else {
                    Err(malformed().in_reference_formation("missing runtime byte array storage"))
                }
            }
            ArrayStorageHome::Frame { .. } => self
                .frame_byte_array_window(storage)
                .map(|(start, end)| end - start),
        }
    }

    pub(crate) fn stored_byte_array_read(
        &self,
        storage: &ArrayStorage,
        index: usize,
    ) -> Result<u8, TerminalInterpretError> {
        match storage.home {
            ArrayStorageHome::Component => scalar_byte(
                &self
                    .component_byte_arrays
                    .require(&storage.referent)?
                    .cells
                    .cells()
                    .get(index)
                    .ok_or(malformed())?
                    .read()?,
            ),
            ArrayStorageHome::Runtime => {
                if let Some(bytes) = self.structural_byte_storage.get(&storage.referent) {
                    bytes.read(index)
                } else if let Some((_, length)) = self
                    .array_initialization
                    .zero_byte_array(&self.structural_types(), &storage.referent)?
                {
                    (index < length).then_some(0).ok_or(malformed())
                } else {
                    Err(malformed())
                }
            }
            ArrayStorageHome::Frame { depth, place, .. } => {
                let (start, end) = self.frame_byte_array_window(storage)?;
                let absolute = start
                    .checked_add(index)
                    .filter(|index| *index < end)
                    .ok_or(malformed())?;
                let value = self
                    .frame_array(depth, place)
                    .ok_or(malformed())?
                    .element(absolute)?
                    .ok_or(malformed())?;
                scalar_byte(&value)
            }
        }
    }

    pub(crate) fn stored_byte_array_write(
        &mut self,
        storage: &ArrayStorage,
        index: usize,
        byte: u8,
    ) -> Result<(), TerminalInterpretError> {
        self.require_guest_storage_mutation(&storage.referent)?;
        let result = match storage.home {
            ArrayStorageHome::Component => self
                .component_byte_arrays
                .require(&storage.referent)?
                .cells
                .cells()
                .get(index)
                .ok_or(malformed())?
                .clone()
                .write(unsigned_byte_scalar(byte)?),
            ArrayStorageHome::Runtime => self
                .runtime_byte_array_mut(&storage.referent)?
                .ok_or(malformed())?
                .replace_byte(index, byte),
            ArrayStorageHome::Frame { depth, place, .. } => {
                let (start, end) = self.frame_byte_array_window(storage)?;
                let absolute = start
                    .checked_add(index)
                    .filter(|index| *index < end)
                    .ok_or(malformed())?;
                let array = frame_field_mut!(self, depth, scalar_array_values)
                    .backing_mut(&place)
                    .ok_or(malformed())?;
                let scalar_type =
                    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
                array.set_element(
                    absolute,
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    },
                )?;
                Ok(())
            }
        };
        if result.is_ok() {
            self.invalidate_stored_provenance(&storage.referent);
        }
        result
    }

    pub(crate) fn stored_byte_array_snapshot(
        &self,
        storage: &ArrayStorage,
        start: usize,
        end: usize,
    ) -> Result<ByteSequenceView, TerminalInterpretError> {
        let bytes = self.stored_byte_array_read_view(storage, start, end)?;
        Ok(ByteSequenceView::new(ByteSequenceStorage::from_values(
            bytes.len(),
            (0..bytes.len()).map(|index| bytes.read(index)),
            self.account.as_ref(),
        )?))
    }

    pub(crate) fn runtime_byte_array_length(
        &self,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<usize>, TerminalInterpretError> {
        if let Some(bytes) = self.structural_byte_storage.get(home) {
            return Ok(Some(bytes.len()));
        }
        Ok(self
            .array_initialization
            .zero_byte_array(&self.structural_types(), home)?
            .map(|(_, length)| length))
    }

    pub(crate) fn runtime_byte_array_mut(
        &mut self,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<&mut StructuralByteArrayStorage>, TerminalInterpretError> {
        if !self.structural_byte_storage.contains_key(home) {
            let Some((structural_type, length)) = self
                .array_initialization
                .zero_byte_array(&self.structural_types(), home)?
            else {
                return Ok(None);
            };
            let view =
                ByteSequenceView::new(ByteSequenceStorage::zeroed(length, self.account.as_ref())?);
            let storage =
                StructuralByteArrayStorage::new(structural_type, view, self.account.as_ref());
            self.structural_byte_storage.insert(home.clone(), storage)?;
        }
        Ok(self.structural_byte_storage.get_mut(home))
    }

    pub(crate) fn initialized_empty_byte_array(
        &self,
        home: &StructuralRuntimePlace,
    ) -> Result<bool, TerminalInterpretError> {
        self.array_initialization.initialized_byte_array(
            &self.structural_types(),
            &self.structural_byte_storage,
            home,
        )
    }
}

pub(crate) fn checked_frame_byte_slice(
    base: usize,
    limit: usize,
    start: usize,
    end: usize,
) -> Result<std::ops::Range<usize>, TerminalInterpretError> {
    let window_len = limit.checked_sub(base).ok_or(malformed())?;
    if start > end || end > window_len {
        return Err(malformed());
    }
    let slice_start = base.checked_add(start).ok_or(malformed())?;
    let slice_end = base.checked_add(end).ok_or(malformed())?;
    Ok(slice_start..slice_end)
}

pub(crate) fn scalar_byte(value: &TerminalScalarValue) -> Result<u8, TerminalInterpretError> {
    let TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(byte),
    } = value
    else {
        return Err(malformed());
    };
    if scalar_type.sign() != IntegerSign::Unsigned
        || scalar_type.bits() != Some(8)
        || scalar_type.is_address()
    {
        return Err(malformed());
    }
    u8::try_from(*byte).map_err(|_| malformed())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::effects::TerminalEffectRejection;
    use std::cell::RefCell;

    #[derive(Debug)]
    struct OriginalByte(RefCell<TerminalScalarValue>);
    impl TerminalScalarBacking for OriginalByte {
        fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
            Ok(self.0.borrow().clone())
        }
        fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
            *self.0.borrow_mut() = value;
            Ok(())
        }
    }

    #[test]
    fn native_promotion_and_whole_replacement_preserve_cells_but_guest_copies_do_not_alias() {
        let array_type = StructuralTypeId::new(1).unwrap();
        let make = |values: &[u8]| {
            StructuralByteArrayStorage::new(
                array_type,
                ByteSequenceView::new(ByteSequenceStorage::copy(values, None).unwrap()),
                None,
            )
        };
        let mut owner = make(&[7, 23]);
        let original = Rc::new(OriginalByte(RefCell::new(unsigned_byte_scalar(7).unwrap())));
        let backing = TerminalScalarBackingHandle::from_external_rc(original.clone());
        let resident =
            ScalarCell::resident(unsigned_byte_scalar(7).unwrap(), backing.clone()).unwrap();
        owner.prepare_resident_install(0, &resident, None).unwrap();
        assert!(
            owner.capture_scalar(0).unwrap().1.is_none(),
            "preflight grants no resident yet"
        );
        owner.install_resident(0, resident).unwrap();
        let snapshot = owner.copy_snapshot().unwrap();
        let incoming = make(&[31, 41]);
        let prepared = owner.prepare_replacement(&incoming).unwrap().unwrap();
        assert_eq!(
            original.0.borrow().clone(),
            unsigned_byte_scalar(7).unwrap(),
            "staging cannot publish writes"
        );
        let replaced = prepared.commit().unwrap();
        assert!(
            replaced
                .capture_scalar(0)
                .unwrap()
                .1
                .unwrap()
                .ptr_eq(&backing)
        );
        assert_eq!(
            original.0.borrow().clone(),
            unsigned_byte_scalar(31).unwrap()
        );
        assert_eq!(replaced.read(0).unwrap(), 31);
        assert_eq!(replaced.read(1).unwrap(), 41);
        assert_eq!(owner.read(0).unwrap(), 31);
        assert_eq!(owner.read(1).unwrap(), 23);
        assert_eq!(snapshot.bytes(), &[7, 23]);
        original.0.replace(unsigned_byte_scalar(47).unwrap());
        assert_eq!(replaced.read_view().unwrap().read(0).unwrap(), 47);
        assert_eq!(owner.read(0).unwrap(), 47);
        assert_eq!(snapshot.bytes(), &[7, 23]);
    }

    #[test]
    fn frame_byte_slice_rejects_inverted_window_overrun_and_overflow() {
        assert_eq!(checked_frame_byte_slice(4, 10, 1, 5), Ok(5..9));
        assert_eq!(checked_frame_byte_slice(4, 10, 6, 6), Ok(10..10));
        assert!(matches!(
            checked_frame_byte_slice(10, 4, 0, 0),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            checked_frame_byte_slice(4, 10, 3, 2),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            checked_frame_byte_slice(4, 10, 0, 7),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
}
