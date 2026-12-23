// Accounted byte-sequence views and operations (`ByteSequenceView` plus binding,
// concatenation, equality, predicate, read/write, subslice, and field-store
// submodules).
//
// A `ByteSequenceView` is a cheap, reference-counted slice (`window`) into an
// immutable `ByteSequenceBacking` whose payload bytes are charged to an
// `EvaluationInvocationAccount`. Mutating a byte via `replace_byte` updates
// the buffer in place when `Arc::get_mut` succeeds and otherwise copies the
// visible window into a fresh accounted allocation (copy-on-write). Published views
// carry their `descriptor_home` to authenticate reborrows. A detached snapshot
// has no home. A view may also carry its `original_array` (either a local fixed-array window for
// `upgrade_mutability`, or a cross-instance `Component` anchor carrying the
// first-element address for address observations).
//
// Scope boundary: `ByteSequenceView` represents an immutable or COW byte
// buffer window. Live mutable loans into arrays, fields, or frame owners are
// modeled one layer up in `binding::ByteSequenceBinding`.

pub(crate) mod binding;
pub(crate) mod concatenation;
pub(crate) mod equality;
pub(crate) mod field_index_store;
pub(crate) mod field_store;
pub(crate) mod operands;
pub(crate) mod predicate;
pub(crate) mod read;
pub(crate) mod storage;
pub(crate) mod store;
pub(crate) mod subslice;
pub(crate) mod write;

use std::ops::Range;
use std::sync::Arc;

#[derive(Clone)]
pub(crate) struct ByteSequenceView {
    backing: Arc<ByteSequenceBacking>, // Shared accounted byte buffer and its exposure namespace.
    window: Range<usize>, // Valid subslice within `backing.storage.bytes()`; always in bounds.
    descriptor_home: Option<crate::boundary::values::TerminalStructuralValue>, // Frame/storage descriptor home that owns this view when bound.
    original_array: Option<ArrayOrigin>, // Source fixed-byte-array window if this view was projected from one; cleared on mutation/snapshot.
}

#[derive(Clone)]
enum ArrayOrigin {
    Local(OriginalByteArrayWindow),
    /// This array lives in a different interpreter instance. Its frame
    /// coordinates can only be dereferenced there. Retain its actual first
    /// element address for address observations in the receiving instance.
    Component {
        first: Option<Arc<crate::storage::storage_addresses::ScalarStorageAddress>>,
        start: usize,
    },
}

#[derive(Clone)]
pub(crate) struct OriginalByteArrayWindow {
    pub(crate) array: crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage, // Backing byte-array storage coordinate.
    pub(crate) array_type: semantic_vocabulary::StructuralTypeId, // Declared fixed-array type of `array`.
    pub(crate) offset: usize, // Byte offset of this window's start within `array`.
    pub(crate) length: usize, // Byte length of this window; must match `ByteSequenceView::len()` when lent.
}

struct ByteSequenceBacking {
    storage: storage::ByteSequenceStorage, // Accounted byte buffer; releases live payload bytes on drop.
    exposure_namespace: Option<u64>, // Unique address-exposure namespace for non-array byte allocations; `None` if exhausted.
}

impl PartialEq for ByteSequenceView {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.backing, &other.backing) && self.window == other.window
    }
}

impl Eq for ByteSequenceView {}

impl ByteSequenceView {
    pub(crate) fn backing_identity(&self) -> usize {
        Arc::as_ptr(&self.backing) as usize
    }

    pub(crate) fn shares_backing(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.backing, &other.backing)
    }

    pub(crate) fn retained_payload_bytes(&self) -> usize {
        self.backing.storage.bytes().len()
    }

    pub(crate) fn new(storage: storage::ByteSequenceStorage) -> Self {
        let length = storage.bytes().len();
        Self {
            backing: Arc::new(ByteSequenceBacking {
                storage,
                exposure_namespace: crate::storage::structural_identities::new_exposure_namespace(),
            }),
            window: 0..length,
            descriptor_home: None,
            original_array: None,
        }
    }

    pub(crate) fn with_descriptor_home(
        mut self,
        home: crate::boundary::values::TerminalStructuralValue,
    ) -> Self {
        self.descriptor_home = Some(home);
        self
    }

    pub(crate) fn with_original_array(mut self, window: OriginalByteArrayWindow) -> Self {
        self.original_array = Some(ArrayOrigin::Local(window));
        self
    }

    pub(crate) fn original_array(&self) -> Option<&OriginalByteArrayWindow> {
        match self.original_array.as_ref() {
            Some(ArrayOrigin::Local(window)) => Some(window),
            _ => None,
        }
    }

    pub(crate) fn lend_array_to_component(
        &mut self,
        source: &mut crate::engine::execution::TerminalExecution<'_>,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        let Some(window) = self.original_array() else {
            return Ok(());
        };
        if self.len() != window.length {
            return Err(crate::boundary::errors::malformed());
        }
        let first = source.lent_array_window_address(window)?;
        self.original_array = Some(ArrayOrigin::Component {
            first: first.map(Arc::new),
            start: self.window.start,
        });
        Ok(())
    }

    pub(crate) fn component_array_address(
        &self,
        index: usize,
    ) -> Option<(
        &crate::storage::storage_addresses::ScalarStorageAddress,
        usize,
    )> {
        let ArrayOrigin::Component {
            first: Some(first),
            start,
        } = self.original_array.as_ref()?
        else {
            return None;
        };
        (index < self.len()).then_some(())?;
        Some((
            first,
            self.window.start.checked_sub(*start)?.checked_add(index)?,
        ))
    }

    pub(crate) fn owned_snapshot(&self) -> Self {
        let mut copy = self.detached_descriptor();
        copy.original_array = None;
        copy
    }

    /// Replacing an owner's contents preserves the destination descriptor.
    /// The source's identity and any borrowed array origin stay with the source.
    pub(crate) fn replace_contents(&mut self, mut source: Self) {
        source.descriptor_home = self.descriptor_home.take();
        source.original_array = None;
        *self = source;
    }

    pub(crate) fn original_byte_allocation(&self) -> Option<(u64, usize, usize)> {
        if self.original_array.is_some() {
            return None;
        }
        Some((
            self.backing.exposure_namespace?,
            self.backing.storage.bytes().len(),
            self.window.start,
        ))
    }

    pub(crate) fn descriptor_home(
        &self,
    ) -> Option<&crate::boundary::values::TerminalStructuralValue> {
        self.descriptor_home.as_ref()
    }

    pub(crate) fn detached_descriptor(&self) -> Self {
        let mut descriptor = self.clone();
        descriptor.descriptor_home = None;
        descriptor
    }

    pub(crate) fn matches_descriptor_home(
        &self,
        value: &crate::boundary::values::TerminalStructuralValue,
    ) -> bool {
        self.descriptor_home.as_ref() == Some(value)
    }

    pub(crate) fn matches_bound_descriptor_home(
        &self,
        binding: &crate::boundary::values::TerminalStructuralValue,
        selected: &crate::boundary::values::TerminalStructuralValue,
    ) -> bool {
        let same_home = |home: &crate::boundary::values::TerminalStructuralValue| {
            home.opaque_identity == selected.opaque_identity
                && home.path == selected.path
                && home.structural_type == selected.structural_type
        };
        same_home(binding) && self.descriptor_home.as_ref().is_some_and(same_home)
    }

    pub(crate) fn storage_address_coordinate(&self, index: usize) -> Option<(u64, u64)> {
        if index >= self.len() || self.original_array.is_some() {
            return None;
        }
        Some((
            self.backing.exposure_namespace?,
            u64::try_from(self.window.start.checked_add(index)?).ok()?,
        ))
    }

    pub(crate) fn len(&self) -> usize {
        self.window.end - self.window.start
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.backing.storage.bytes()[self.window.clone()]
    }

    pub(crate) fn into_account(
        self,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, crate::boundary::errors::TerminalInterpretError> {
        let same = match (self.backing.storage.account(), account) {
            (None, None) => true,
            (Some(previous), Some(current)) => previous.same_invocation(current),
            _ => false,
        };
        if same {
            return Ok(self);
        }
        Ok(Self::new(storage::ByteSequenceStorage::copy(
            self.bytes(),
            account,
        )?))
    }

    pub(crate) fn get(&self, index: usize) -> Option<&u8> {
        self.bytes().get(index)
    }

    pub(crate) fn replace_byte(
        &mut self,
        byte_index: usize,
        value: u8,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        if byte_index >= self.len() {
            return Err(crate::boundary::errors::malformed());
        }
        let storage_index = self
            .window
            .start
            .checked_add(byte_index)
            .ok_or(crate::boundary::errors::malformed())?;
        if let Some(bytes) = Arc::get_mut(&mut self.backing) {
            *bytes
                .storage
                .bytes_mut()
                .get_mut(storage_index)
                .ok_or(crate::boundary::errors::malformed())? = value;
        } else {
            let mut storage =
                storage::ByteSequenceStorage::copy(self.bytes(), self.backing.storage.account())?;
            storage.bytes_mut()[byte_index] = value;
            *self = Self::new(storage);
        }
        self.original_array = None;
        Ok(())
    }

    pub(crate) fn subslice(&self, start: usize, end: usize) -> Option<Self> {
        self.bytes().get(start..end)?;
        let original_array = match &self.original_array {
            Some(ArrayOrigin::Local(original)) => {
                Some(ArrayOrigin::Local(OriginalByteArrayWindow {
                    array: original.array.clone(),
                    array_type: original.array_type,
                    offset: original.offset.checked_add(start)?,
                    length: end - start,
                }))
            }
            origin => origin.clone(),
        };
        Some(Self {
            backing: Arc::clone(&self.backing),
            window: self.window.start.checked_add(start)?..self.window.start.checked_add(end)?,
            descriptor_home: None,
            original_array,
        })
    }
}

impl crate::engine::execution::TerminalExecution<'_> {
    /// Publish a newly minted byte value and its authenticated descriptor together.
    /// A rejected storage charge must leave the identity and both rows available.
    pub(crate) fn publish_immutable_bytes(
        &mut self,
        place: semantic_vocabulary::PlaceId,
        structural_type: semantic_vocabulary::StructuralTypeId,
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
        bytes: ByteSequenceView,
    ) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
        use crate::boundary::values::TerminalStructuralValue;
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            structural_type,
            qualifications,
        );
        let binding =
            binding::ByteSequenceBinding::Immutable(bytes.with_descriptor_home(value.clone()));
        let mut byte_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(place, binding)],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(place, value)],
        )?;
        self.byte_sequence_values.validate_append(&byte_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.byte_sequence_values.append(&mut byte_row)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }
}
