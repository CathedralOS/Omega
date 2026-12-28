// Layout-independent instruction encoding (`SelectedFormEncoding`), row spans
// (`SelectedFormEncodingRow`), and the deduplicated byte-and-footprint store
// (`SelectedFormEncodedRowStore`).
//
// One `SelectedFormEncoding` owns a single contiguous byte buffer and a deduplicated
// decoded-footprint table (`SharedFootprints`). Each `SelectedFormEncodingRow` points
// to its instruction bytes via an offset span (`SelectedFormEncodedByteSpan`) and to
// its decoded register/effect footprint via a 1-based handle
// (`SelectedFormDecodedFootprintHandle`, where `0` is absent). That layout avoids
// per-row heap allocations and lets cloned encodings share immutable footprints via
// `Arc`, detaching only mutated slots through `Arc::make_mut`. Once encoding finishes,
// `seal()` drops the open-addressed deduplication table (`SharedFootprints::interned`)
// so later stages keep only the flat `rows` array. Downstream layout and relaxation
// records refer back to their source encoding via `SelectedFormEncodingHandle`
// (`Weak<SelectedFormEncoding>`), which lets ordinary placement free the encoding
// before object emission while still checking handle agreement.

// Why sparse fixup and address payloads are boxed out of line:
// Every ordinary instruction row carries `SelectedFormEncodingState`,
// `SelectedFormMachineDisposition`, and `Option<Arc<ResolvedPhysicalAddress>>`.
// Boxing the rare fixup, rewrite, and address payloads keeps the common
// `SelectedFormEncodingRow` stride compact without changing value equality or cloning.
// Likewise, `SharedFootprints` uses an open-addressed table at <= 70% load with
// `FootprintBucket::Single(usize)` for the common non-colliding hash slot, promoting
// to `FootprintBucket::Many(Vec<usize>)` only on a 64-bit digest collision. Later
// stages share the encoding through `Arc` and compare it structurally; the encoding
// itself carries no content hash.

pub mod branch_encoding;
pub mod companion_code;
pub mod fixed_activation;
mod footprint_bucket;
pub mod hosted_entry;
pub mod image_addresses;
pub mod import_code;
pub mod instruction_bytes;
pub mod program_context;
pub use instruction_bytes::InstructionBytes;

use crate::SelectedFormInternalMachineFixup;
use post_allocation_machine::PostAllocationMachinePlanHandle;
use register_model::{RegisterUnitId, RegisterViewId};
use selected_instructions::{MachineAlternativeKey, MachineEncodedEffects, SelectedInstructionId};
use std::fmt;
use std::sync::{Arc, Weak};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFormEncoding {
    pub machine: PostAllocationMachinePlanHandle,
    pub rows: Vec<SelectedFormEncodingRow>,
    pub encoded: Arc<SelectedFormEncodedRowStore>,
    pub frame: Option<Arc<crate::TargetFrameLayoutPlan>>,
    pub counts: SelectedFormEncodingCounts,
}

impl SelectedFormEncoding {
    pub fn machine(&self) -> &PostAllocationMachinePlanHandle {
        &self.machine
    }

    pub fn rows(&self) -> &[SelectedFormEncodingRow] {
        &self.rows
    }

    pub fn encoded(&self) -> &SelectedFormEncodedRowStore {
        &self.encoded
    }

    pub const fn counts(&self) -> SelectedFormEncodingCounts {
        self.counts
    }
}

/// Names the encoding a later record was built from without keeping it
/// alive: ordinary placement releases the encoded program before it builds an
/// object, while layouts, exit contracts and relaxation records still say
/// which encoding they came from. Two handles agree when they name the same
/// encoding, or when both encodings are still alive and equal. A handle to a
/// released encoding agrees only with itself, so a check against another
/// encoding fails rather than passes.
#[derive(Clone)]
pub struct SelectedFormEncodingHandle(Weak<SelectedFormEncoding>);

impl SelectedFormEncodingHandle {
    pub fn of(encoding: &Arc<SelectedFormEncoding>) -> Self {
        Self(Arc::downgrade(encoding))
    }

    /// Whether this handle names `encoding`: the same encoding, or an equal
    /// one while the named encoding is still alive.
    pub fn names(&self, encoding: &SelectedFormEncoding) -> bool {
        std::ptr::eq(self.0.as_ptr(), encoding)
            || self.0.upgrade().is_some_and(|named| *named == *encoding)
    }
}

impl PartialEq for SelectedFormEncodingHandle {
    fn eq(&self, other: &Self) -> bool {
        Weak::ptr_eq(&self.0, &other.0)
            || match (self.0.upgrade(), other.0.upgrade()) {
                (Some(left), Some(right)) => left == right,
                _ => false,
            }
    }
}

impl Eq for SelectedFormEncodingHandle {}

impl fmt::Debug for SelectedFormEncodingHandle {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("SelectedFormEncodingHandle")
            .field(&self.0.as_ptr())
            .finish()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeferredControlEncodingReason {
    RequiresResolvedBranchLayout,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFormDecodedFootprint {
    pub register_reads: Vec<RegisterViewId>,
    pub register_writes: Vec<RegisterViewId>,
    pub implicit_defs: Vec<RegisterUnitId>,
    pub implicit_clobbers: Vec<RegisterUnitId>,
    pub encoded: MachineEncodedEffects,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SelectedFormEncodedByteSpan {
    pub offset: u32,
    pub byte_count: u32,
}

// :FootprintHandleOneBased
// `0` is the empty/absent sentinel; valid handles store `rows_index + 1` so `Default` is invalid.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SelectedFormDecodedFootprintHandle(u32);

/// One-based handle into `SelectedFormEncodedRowStore::addresses` (`0` is absent).
/// Keeps `SelectedFormEncodingRow` compact (4 bytes instead of an `Arc` pointer)
/// and eliminates per-instruction heap allocations and atomic refcount traffic.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SelectedFormAddressHandle(u32);

impl SelectedFormAddressHandle {
    #[inline]
    pub const fn is_some(self) -> bool {
        self.0 != 0
    }

    #[inline]
    pub const fn is_none(self) -> bool {
        self.0 == 0
    }

    #[inline]
    fn offset_by(self, base: u32) -> Self {
        if self.0 == 0 {
            self
        } else {
            Self(
                self.0
                    .checked_add(base)
                    .expect("encoded address store exceeds u32"),
            )
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SelectedFormEncodedRowStore {
    bytes: Vec<u8>, // Contiguous backing buffer indexed by `SelectedFormEncodedByteSpan`.
    footprints: SharedFootprints, // Deduplicated footprints indexed by `SelectedFormDecodedFootprintHandle`.
    addresses: Vec<ResolvedPhysicalAddress>, // Flat arena indexed by 1-based `SelectedFormAddressHandle`.
}

impl SelectedFormEncodedRowStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_row_capacity(row_count: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(row_count.saturating_mul(4)),
            footprints: SharedFootprints::with_initial_capacity(row_count.clamp(16, 4096)),
            addresses: Vec::with_capacity(row_count / 2),
        }
    }

    /// Release the deduplication index after encoding completes; lookups only read `rows`.
    pub fn seal(&mut self) {
        self.footprints.seal();
    }

    pub fn intern(
        &mut self,
        bytes: &[u8],
        footprint: SelectedFormDecodedFootprint,
    ) -> (
        SelectedFormEncodedByteSpan,
        SelectedFormDecodedFootprintHandle,
    ) {
        let span = SelectedFormEncodedByteSpan {
            offset: u32::try_from(self.bytes.len()).expect("encoded byte store exceeds u32"),
            byte_count: u32::try_from(bytes.len()).expect("encoded row exceeds u32"),
        };
        self.bytes.extend_from_slice(bytes);
        let index = self.footprints.intern(footprint);
        // :FootprintHandleOneBased
        let handle = SelectedFormDecodedFootprintHandle(
            u32::try_from(index + 1).expect("footprint handle exceeds u32"),
        );
        (span, handle)
    }

    /// Append `bytes` and intern a footprint described by borrowed slices,
    /// avoiding any heap allocation when an equal footprint is already interned.
    pub fn intern_parts(
        &mut self,
        bytes: &[u8],
        register_reads: &[RegisterViewId],
        register_writes: &[RegisterViewId],
        encoded: &MachineEncodedEffects,
    ) -> (
        SelectedFormEncodedByteSpan,
        SelectedFormDecodedFootprintHandle,
    ) {
        let span = SelectedFormEncodedByteSpan {
            offset: u32::try_from(self.bytes.len()).expect("encoded byte store exceeds u32"),
            byte_count: u32::try_from(bytes.len()).expect("encoded row exceeds u32"),
        };
        self.bytes.extend_from_slice(bytes);
        let index = self
            .footprints
            .intern_parts(register_reads, register_writes, encoded);
        // :FootprintHandleOneBased
        let handle = SelectedFormDecodedFootprintHandle(
            u32::try_from(index + 1).expect("footprint handle exceeds u32"),
        );
        (span, handle)
    }

    /// Intern a footprint described by borrowed slices without writing bytes,
    /// returning its 1-based handle for reuse across batch-encoded rows.
    pub fn intern_footprint_parts(
        &mut self,
        register_reads: &[RegisterViewId],
        register_writes: &[RegisterViewId],
        encoded: &MachineEncodedEffects,
    ) -> SelectedFormDecodedFootprintHandle {
        let index = self
            .footprints
            .intern_parts(register_reads, register_writes, encoded);
        // :FootprintHandleOneBased
        SelectedFormDecodedFootprintHandle(
            u32::try_from(index + 1).expect("footprint handle exceeds u32"),
        )
    }

    #[inline]
    pub fn bytes_buffer_mut(&mut self) -> &mut Vec<u8> {
        &mut self.bytes
    }

    #[inline]
    pub fn bytes_slice(&self) -> &[u8] {
        &self.bytes
    }

    #[inline]
    pub fn addresses_slice(&self) -> &[ResolvedPhysicalAddress] {
        &self.addresses
    }

    pub fn bytes(&self, span: SelectedFormEncodedByteSpan) -> &[u8] {
        let offset = span.offset as usize;
        let byte_count = span.byte_count as usize;
        offset
            .checked_add(byte_count)
            .and_then(|end| self.bytes.get(offset..end))
            .unwrap_or(&[])
    }

    pub fn bytes_mut(&mut self, span: SelectedFormEncodedByteSpan) -> &mut [u8] {
        let offset = span.offset as usize;
        let byte_count = span.byte_count as usize;
        match offset.checked_add(byte_count) {
            Some(end) => self.bytes.get_mut(offset..end).unwrap_or(&mut []),
            None => &mut [],
        }
    }

    pub fn footprint(
        &self,
        handle: SelectedFormDecodedFootprintHandle,
    ) -> Option<&SelectedFormDecodedFootprint> {
        self.footprints.get(Self::index(handle)?)
    }

    pub fn share_footprint(
        &self,
        handle: SelectedFormDecodedFootprintHandle,
    ) -> Option<Arc<SelectedFormDecodedFootprint>> {
        self.footprints.rows.get(Self::index(handle)?).cloned()
    }

    pub fn snapshot_footprints(&self) -> Arc<[Arc<SelectedFormDecodedFootprint>]> {
        Arc::from(self.footprints.rows.as_slice())
    }

    #[inline]
    pub fn footprint_index(handle: SelectedFormDecodedFootprintHandle) -> Option<usize> {
        Self::index(handle)
    }

    pub fn footprint_mut(
        &mut self,
        handle: SelectedFormDecodedFootprintHandle,
    ) -> Option<&mut SelectedFormDecodedFootprint> {
        let index = Self::index(handle)?;
        self.footprints.get_mut(index)
    }

    pub fn encoded(
        &self,
        row: &SelectedFormEncodingRow,
    ) -> Option<(&[u8], &SelectedFormDecodedFootprint)> {
        Some((self.bytes(row.code), self.footprint(row.footprint)?))
    }

    #[inline]
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn reserve_bytes(&mut self, additional: usize) {
        self.bytes.reserve(additional);
    }

    #[inline]
    pub fn address_len(&self) -> usize {
        self.addresses.len()
    }

    #[inline]
    pub fn reserve_addresses(&mut self, additional: usize) {
        self.addresses.reserve(additional);
    }

    #[inline]
    pub fn push_address(&mut self, address: ResolvedPhysicalAddress) -> SelectedFormAddressHandle {
        let index = self.addresses.len();
        self.addresses.push(address);
        SelectedFormAddressHandle(u32::try_from(index + 1).expect("address handle exceeds u32"))
    }

    #[inline]
    pub fn address(&self, handle: SelectedFormAddressHandle) -> Option<ResolvedPhysicalAddress> {
        let index = usize::try_from(handle.0.checked_sub(1)?).ok()?;
        self.addresses.get(index).copied()
    }

    pub fn address_mut(
        &mut self,
        handle: SelectedFormAddressHandle,
    ) -> Option<&mut ResolvedPhysicalAddress> {
        let index = usize::try_from(handle.0.checked_sub(1)?).ok()?;
        self.addresses.get_mut(index)
    }

    /// Merge only the deduplicated footprint table from `other`, returning the
    /// old-to-new handle mapping so callers can merge `bytes`, `addresses`, and
    /// `rows` in parallel across workers.
    pub fn merge_footprints_only(
        &mut self,
        other: &Self,
    ) -> Vec<SelectedFormDecodedFootprintHandle> {
        let mut handle_map = Vec::with_capacity(other.footprints.rows.len());
        for footprint in &other.footprints.rows {
            let index = self.footprints.intern_shared_ref(footprint);
            // :FootprintHandleOneBased
            handle_map.push(SelectedFormDecodedFootprintHandle(
                u32::try_from(index + 1).expect("footprint handle exceeds u32"),
            ));
        }
        handle_map
    }

    /// Start another streamed function while retaining the worker's footprint
    /// handles and the capacities of both function-local buffers.
    pub fn clear_bytes_and_addresses(&mut self) {
        self.bytes.clear();
        self.addresses.clear();
    }

    /// Share an immutable footprint with a compact function or body store.
    pub fn intern_shared_footprint(
        &mut self,
        footprint: &Arc<SelectedFormDecodedFootprint>,
    ) -> SelectedFormDecodedFootprintHandle {
        let index = self.footprints.intern_shared_ref(footprint);
        SelectedFormDecodedFootprintHandle(
            u32::try_from(index + 1).expect("footprint handle exceeds u32"),
        )
    }

    /// Copy one function's encoding for an audit. Its byte spans and address
    /// handles are already local. Only the footprints span worker history.
    pub fn snapshot_function(&self, rows: &mut [SelectedFormEncodingRow]) -> Self {
        let mut snapshot = Self {
            bytes: self.bytes.clone(),
            addresses: self.addresses.clone(),
            footprints: SharedFootprints::default(),
        };
        for row in rows {
            if let Some(index) = Self::index(row.footprint) {
                row.footprint = snapshot.intern_shared_footprint(&self.footprints.rows[index]);
            }
        }
        snapshot.seal();
        snapshot
    }

    /// Replace the contiguous byte and address backing buffers with merged
    /// buffers assembled in parallel across workers.
    pub fn replace_bytes_and_addresses(
        &mut self,
        bytes: Vec<u8>,
        addresses: Vec<ResolvedPhysicalAddress>,
    ) {
        self.bytes = bytes;
        self.addresses = addresses;
    }

    pub fn merge_store(
        &mut self,
        other: &Self,
    ) -> (u32, u32, Vec<SelectedFormDecodedFootprintHandle>) {
        let byte_base = u32::try_from(self.bytes.len()).expect("encoded byte store exceeds u32");
        let address_base =
            u32::try_from(self.addresses.len()).expect("encoded address store exceeds u32");
        self.bytes.extend_from_slice(&other.bytes);
        self.addresses.extend_from_slice(&other.addresses);
        let mut handle_map = Vec::with_capacity(other.footprints.rows.len());
        for footprint in &other.footprints.rows {
            let index = self.footprints.intern_shared_ref(footprint);
            // :FootprintHandleOneBased
            handle_map.push(SelectedFormDecodedFootprintHandle(
                u32::try_from(index + 1).expect("footprint handle exceeds u32"),
            ));
        }
        (byte_base, address_base, handle_map)
    }

    pub fn remap_rows(
        rows: &mut [SelectedFormEncodingRow],
        byte_base: u32,
        address_base: u32,
        handle_map: &[SelectedFormDecodedFootprintHandle],
    ) {
        for row in rows {
            if row.code.byte_count > 0 {
                row.code.offset = row
                    .code
                    .offset
                    .checked_add(byte_base)
                    .expect("encoded byte store exceeds u32");
            }
            if row.address.is_some() {
                row.address = row.address.offset_by(address_base);
            }
            if let Some(old_index) = Self::index(row.footprint)
                && let Some(&mapped) = handle_map.get(old_index)
            {
                row.footprint = mapped;
            }
        }
    }

    pub fn append_from(&mut self, other: &Self, rows: &mut [SelectedFormEncodingRow]) {
        let (byte_base, address_base, handle_map) = self.merge_store(other);
        Self::remap_rows(rows, byte_base, address_base, &handle_map);
    }

    fn index(handle: SelectedFormDecodedFootprintHandle) -> Option<usize> {
        // :FootprintHandleOneBased
        usize::try_from(handle.0.checked_sub(1)?).ok()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedFormEncodingState {
    Encoded,
    DeferredControl {
        reason: DeferredControlEncodingReason,
        alternatives: std::sync::Arc<crate::EncodedControlAlternatives>,
    },
    UnresolvedInternalMachineCall {
        fixup: std::sync::Arc<SelectedFormInternalMachineFixup>,
    },
    UnresolvedNormalizedForeignCall {
        fixup: std::sync::Arc<crate::SelectedFormNormalizedForeignCallFixup>,
    },
    UnresolvedImageAddress {
        fixup: std::sync::Arc<crate::SelectedFormImageAddressFixup>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedFormMachineDisposition {
    RetainedV1,
    Aarch64ElidedCompareI64ZeroV1 {
        consumer: SelectedInstructionId,
    },
    Aarch64FusedBranchNonZeroToCbnzV1 {
        compare: SelectedInstructionId,
        source_read: std::sync::Arc<post_allocation_machine::QualifiedPhysicalRead>,
    },
    Aarch64ElidedSameViewCopyI64V1 {
        consumer: SelectedInstructionId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedFormEncodingRow {
    pub instruction: SelectedInstructionId,
    pub alternative: MachineAlternativeKey,
    pub machine_disposition: SelectedFormMachineDisposition,
    pub state: SelectedFormEncodingState,
    pub address: SelectedFormAddressHandle,
    pub code: SelectedFormEncodedByteSpan,
    pub footprint: SelectedFormDecodedFootprintHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SelectedFormEncodingCounts {
    pub ordinary_encoded: u64,
    pub ordinary_deferred_control: u64,
    pub ordinary_encoded_call_templates: u64,
    pub ordinary_deferred_internal_control: u64,
    pub ordinary_internal_fixups: u64,
    pub ordinary_normalized_foreign_import_fixups: u64,
    pub ordinary_image_address_fixups: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResolvedPhysicalAddress {
    pub symbolic: post_allocation_machine::PhysicalAddressOperation,
    pub displacement: i64,
    pub frame_alignment_bytes: u16,
}

#[derive(Clone)]
enum FootprintBucket {
    Single(usize),
    Many(Vec<usize>),
}

impl FootprintBucket {
    #[inline]
    fn find(&self, mut matches_row: impl FnMut(usize) -> bool) -> Option<usize> {
        match self {
            Self::Single(footprint_row_index) => {
                matches_row(*footprint_row_index).then_some(*footprint_row_index)
            }
            Self::Many(indices) => indices
                .iter()
                .copied()
                .find(|&footprint_row_index| matches_row(footprint_row_index)),
        }
    }

    fn push(&mut self, index: usize) {
        match self {
            Self::Single(first) => {
                let first = *first;
                *self = Self::Many(vec![first, index]);
            }
            Self::Many(indices) => indices.push(index),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct DigestKey(u64);

impl arena::FnvKey for DigestKey {
    // XOR-fold the upper 32 bits into the low bits so power-of-two masking uses
    // the full 64-bit FNV-1a footprint digest without re-hashing it.
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }
}

#[derive(Clone, Default)]
pub(super) struct SharedFootprints {
    rows: Vec<Arc<SelectedFormDecodedFootprint>>, // Canonical dense table; survives `seal()`.
    interned: arena::FlatFnvMap<DigestKey, FootprintBucket>, // Open-addressed index; cleared by `seal()`.
}

impl SharedFootprints {
    pub(super) fn with_initial_capacity(min_rows: usize) -> Self {
        Self {
            rows: Vec::with_capacity(min_rows.min(4096)),
            interned: arena::FlatFnvMap::with_capacity(min_rows.min(4096)),
        }
    }

    pub(super) fn seal(&mut self) {
        self.interned = arena::FlatFnvMap::new();
    }

    pub(super) fn intern(&mut self, footprint: SelectedFormDecodedFootprint) -> usize {
        let digest = footprint_bucket::footprint_bucket(&footprint);
        self.intern_in_bucket(footprint, digest)
    }

    pub(super) fn intern_parts(
        &mut self,
        register_reads: &[RegisterViewId],
        register_writes: &[RegisterViewId],
        encoded: &MachineEncodedEffects,
    ) -> usize {
        let key = DigestKey(footprint_bucket::footprint_bucket_parts(
            register_reads,
            register_writes,
            encoded,
        ));
        if let Some(bucket) = self.interned.get_mut(key) {
            if let Some(existing) = bucket.find(|footprint_row_index| {
                let row = self.rows[footprint_row_index].as_ref();
                row.register_reads.as_slice() == register_reads
                    && row.register_writes.as_slice() == register_writes
                    && &row.encoded == encoded
            }) {
                return existing;
            }
            let index = self.rows.len();
            self.rows.push(Arc::new(SelectedFormDecodedFootprint {
                register_reads: register_reads.to_vec(),
                register_writes: register_writes.to_vec(),
                implicit_defs: encoded.implicit_unit_defs.clone(),
                implicit_clobbers: encoded.implicit_unit_clobbers.clone(),
                encoded: encoded.clone(),
            }));
            bucket.push(index);
            return index;
        }
        let index = self.rows.len();
        self.rows.push(Arc::new(SelectedFormDecodedFootprint {
            register_reads: register_reads.to_vec(),
            register_writes: register_writes.to_vec(),
            implicit_defs: encoded.implicit_unit_defs.clone(),
            implicit_clobbers: encoded.implicit_unit_clobbers.clone(),
            encoded: encoded.clone(),
        }));
        self.interned.insert(key, FootprintBucket::Single(index));
        index
    }

    pub(super) fn intern_shared_ref(
        &mut self,
        footprint: &Arc<SelectedFormDecodedFootprint>,
    ) -> usize {
        let key = DigestKey(footprint_bucket::footprint_bucket(footprint));
        if let Some(bucket) = self.interned.get_mut(key) {
            if let Some(existing) = bucket.find(|footprint_row_index| {
                Arc::ptr_eq(&self.rows[footprint_row_index], footprint)
                    || self.rows[footprint_row_index].as_ref() == footprint.as_ref()
            }) {
                return existing;
            }
            let index = self.rows.len();
            self.rows.push(Arc::clone(footprint));
            bucket.push(index);
            return index;
        }
        let index = self.rows.len();
        self.rows.push(Arc::clone(footprint));
        self.interned.insert(key, FootprintBucket::Single(index));
        index
    }

    fn intern_in_bucket(&mut self, footprint: SelectedFormDecodedFootprint, digest: u64) -> usize {
        let key = DigestKey(digest);
        if let Some(bucket) = self.interned.get_mut(key) {
            if let Some(existing) = bucket
                .find(|footprint_row_index| self.rows[footprint_row_index].as_ref() == &footprint)
            {
                return existing;
            }
            let index = self.rows.len();
            self.rows.push(Arc::new(footprint));
            bucket.push(index);
            return index;
        }
        let index = self.rows.len();
        self.rows.push(Arc::new(footprint));
        self.interned.insert(key, FootprintBucket::Single(index));
        index
    }

    #[cfg(test)]
    pub(super) fn detach_for_mut(&mut self, index: usize) -> Option<usize> {
        let existing = self.rows.get(index)?.clone();
        let fresh = self.rows.len();
        self.rows.push(Arc::new((*existing).clone()));
        Some(fresh)
    }

    pub(super) fn get(&self, index: usize) -> Option<&SelectedFormDecodedFootprint> {
        self.rows.get(index).map(AsRef::as_ref)
    }

    pub(super) fn get_mut(&mut self, index: usize) -> Option<&mut SelectedFormDecodedFootprint> {
        self.rows.get_mut(index).map(Arc::make_mut)
    }
}

impl PartialEq for SharedFootprints {
    fn eq(&self, other: &Self) -> bool {
        self.rows.len() == other.rows.len()
            && self
                .rows
                .iter()
                .zip(&other.rows)
                .all(|(left, right)| Arc::ptr_eq(left, right) || left == right)
    }
}

impl Eq for SharedFootprints {}

impl fmt::Debug for SharedFootprints {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.rows.fmt(formatter)
    }
}

#[cfg(test)]
mod footprint_tests;
