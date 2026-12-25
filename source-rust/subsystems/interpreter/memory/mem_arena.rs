//! Leaf-allocated byte-addressable Psi memory arena (`PsiMemArena`) with
//! `dirty_bytes` O(dirty) reset and growable zero-hard-cap backing storage.
//!
//! Pure scalar executions hold `LeafPsiMemArena` (an 8-byte `Option<Box<_>>`)
//! that remains `None`, paying zero heap allocation and zero reset work.
//! Memory-using executions lazily allocate a 16 KiB initial byte slab and 2 KiB
//! per-byte initialization bitset, growing dynamically when larger allocations
//! occur, and reset only `[0..dirty_bytes]` between invocations while retaining
//! heap capacities.

#![forbid(unsafe_code)]

/// Default initial byte slab size (16 KiB fast path; grows on demand with zero hard cap).
pub const INITIAL_SLAB_BYTES: usize = 16 * 1024;

/// Extent permission bits.
pub const EXT_PERM_READ: u8 = 1;
pub const EXT_PERM_WRITE: u8 = 2;
pub const EXT_PERM_EXEC: u8 = 4;
pub const EXT_PERM_FREE: u8 = 8;
pub const EXT_PERM_RW: u8 = EXT_PERM_READ | EXT_PERM_WRITE;
pub const EXT_PERM_RWF: u8 = EXT_PERM_READ | EXT_PERM_WRITE | EXT_PERM_FREE;

/// 1-based handle to a live or historical extent in [`PsiMemArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaExtentHandle(u32);

impl ArenaExtentHandle {
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    fn slot_index(self) -> Option<usize> {
        self.0.checked_sub(1).map(|raw_index| raw_index as usize)
    }
}

/// 1-based handle to a cross-frame borrow in [`PsiMemArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaRefHandle(u32);

impl ArenaRefHandle {
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    fn slot_index(self) -> Option<usize> {
        self.0.checked_sub(1).map(|raw_index| raw_index as usize)
    }
}

/// 1-based handle to a component byte or scalar loan in [`PsiMemArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArenaLoanHandle(u32);

impl ArenaLoanHandle {
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline]
    fn slot_index(self) -> Option<usize> {
        self.0.checked_sub(1).map(|raw_index| raw_index as usize)
    }
}

/// Fail-closed memory errors from [`PsiMemArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PsiMemError {
    OutOfBounds,
    Misaligned,
    UseAfterFree,
    DoubleFree,
    UninitializedRead,
    PermissionDenied,
    InvalidSplitOrMerge,
    AliasingConflict,
    DanglingRef,
    LoanEnded,
    LoanRangeViolation,
    InvalidHandle,
    CapacityOverflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExtentState {
    Live,
    Freed,
    Split,
}

#[derive(Debug, Clone, Copy)]
struct ArenaExtent {
    alloc_id: u32,
    base: usize,
    len: usize,
    lineage_id: u32,
    lineage_bits: u64, // Binary split path from root (LSB = most recent split); supports depths 0..=63.
    lineage_depth: u8,
    permissions: u8,
    state: ExtentState,
}

#[derive(Debug, Clone, Copy)]
struct ArenaRefSlot {
    extent: ArenaExtentHandle,
    offset: usize,
    len: usize,
    frame_depth: usize,
    mutable: bool,
    active: bool,
}

#[derive(Debug, Clone, Copy)]
struct ArenaLoanScope {
    extent: ArenaExtentHandle,
    offset: usize,
    len: usize,
    is_scalar: bool,
    min_value: u64,
    max_value: u64,
    active: bool,
}

/// Leaf-allocated wrapper around [`PsiMemArena`].
///
/// Pure scalar machines never allocate the backing slab or touch reset work.
#[derive(Debug, Default)]
pub struct LeafPsiMemArena {
    inner: Option<Box<PsiMemArena>>,
}

impl LeafPsiMemArena {
    #[inline]
    pub const fn new() -> Self {
        Self { inner: None }
    }

    #[inline]
    pub fn is_allocated(&self) -> bool {
        self.inner.is_some()
    }

    #[inline]
    pub fn get(&self) -> Option<&PsiMemArena> {
        self.inner.as_deref()
    }

    #[inline]
    pub fn get_or_init(&mut self) -> &mut PsiMemArena {
        self.inner
            .get_or_insert_with(|| Box::new(PsiMemArena::new()))
    }

    /// O(1) no-op when unallocated; otherwise O(`dirty_bytes`) reset keeping
    /// the slab's backing capacity hot for the next memory-using run.
    #[inline]
    pub fn reset(&mut self) {
        if let Some(arena) = self.inner.as_deref_mut() {
            arena.reset();
        }
    }
}

/// Growable byte-addressable memory arena with per-byte initialization tracking,
/// extent lineage authority, cross-frame borrow checking, component loans, and
/// `dirty_bytes` O(dirty) reset.
#[derive(Debug)]
pub struct PsiMemArena {
    dirty: bool,
    dirty_bytes: usize, // High-water mark of bytes touched since last reset; `reset` clears only `[0..dirty_bytes]`.
    slab_top: usize,    // Bump-allocation cursor within `slab`.
    next_alloc_id: u32,
    slab: Vec<u8>,
    init_bits: Vec<u64>, // Per-byte initialization bitset (1 bit per slab byte, 64 bytes per `u64` word).
    extents: Vec<ArenaExtent>, // Append-only within a run; 1-based `ArenaExtentHandle` indexes `slot - 1`.
    refs: Vec<ArenaRefSlot>, // Append-only within a run; 1-based `ArenaRefHandle` indexes `slot - 1`.
    loans: Vec<ArenaLoanScope>, // Append-only within a run; 1-based `ArenaLoanHandle` indexes `slot - 1`.
}

impl Default for PsiMemArena {
    fn default() -> Self {
        Self::new()
    }
}

impl PsiMemArena {
    pub fn new() -> Self {
        Self::with_initial_capacity(INITIAL_SLAB_BYTES)
    }

    pub fn with_initial_capacity(initial_slab_bytes: usize) -> Self {
        let slab_len = initial_slab_bytes.max(64);
        Self {
            dirty: false,
            dirty_bytes: 0,
            slab_top: 0,
            next_alloc_id: 1,
            slab: vec![0u8; slab_len],
            init_bits: vec![0u64; slab_len.div_ceil(64)],
            extents: Vec::new(),
            refs: Vec::new(),
            loans: Vec::new(),
        }
    }

    #[inline]
    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    #[inline]
    /// Exclusive high-water mark of nonempty writes since the last reset.
    pub fn dirty_bytes(&self) -> usize {
        self.dirty_bytes
    }

    #[inline]
    pub fn slab_len(&self) -> usize {
        self.slab.len()
    }

    #[inline]
    pub fn slab_top(&self) -> usize {
        self.slab_top
    }

    /// Resets only `[0..dirty_bytes]` in `slab` and `[0..ceil(dirty_bytes/64)]`
    /// in `init_bits`, leaving untouched tail bytes unvisited and retaining all
    /// vector capacities for subsequent runs.
    pub fn reset(&mut self) {
        if !self.dirty {
            return;
        }
        let dirty_end = self.dirty_bytes.min(self.slab.len());
        if dirty_end > 0 {
            self.slab[..dirty_end].fill(0);
            let dirty_words = dirty_end.div_ceil(64).min(self.init_bits.len());
            self.init_bits[..dirty_words].fill(0);
        }
        self.extents.clear();
        self.refs.clear();
        self.loans.clear();
        self.slab_top = 0;
        self.dirty_bytes = 0;
        self.next_alloc_id = 1;
        self.dirty = false;
    }

    fn ensure_slab_capacity(&mut self, required_end: usize) -> Result<(), PsiMemError> {
        if required_end <= self.slab.len() {
            return Ok(());
        }
        let next_len = self
            .slab
            .len()
            .saturating_mul(2)
            .max(required_end)
            .next_power_of_two();
        self.slab.resize(next_len, 0);
        self.init_bits.resize(next_len.div_ceil(64), 0);
        Ok(())
    }

    #[inline]
    fn mark_dirty_end(&mut self, end: usize) {
        self.dirty = true;
        if end > self.dirty_bytes {
            self.dirty_bytes = end;
        }
    }

    #[inline]
    fn mark_initialized(&mut self, abs_start: usize, len: usize) {
        if len == 0 {
            return;
        }
        let abs_end = abs_start + len;
        for byte_index in abs_start..abs_end {
            self.init_bits[byte_index >> 6] |= 1u64 << (byte_index & 63);
        }
        self.mark_dirty_end(abs_end);
    }

    #[inline]
    fn is_range_initialized(&self, abs_start: usize, len: usize) -> bool {
        let abs_end = abs_start + len;
        for byte_index in abs_start..abs_end {
            if (self.init_bits[byte_index >> 6] & (1u64 << (byte_index & 63))) == 0 {
                return false;
            }
        }
        true
    }

    fn push_extent(&mut self, extent: ArenaExtent) -> Result<ArenaExtentHandle, PsiMemError> {
        let next =
            u32::try_from(self.extents.len() + 1).map_err(|_| PsiMemError::CapacityOverflow)?;
        self.extents.push(extent);
        self.dirty = true;
        Ok(ArenaExtentHandle(next))
    }

    fn extent_ref(&self, handle: ArenaExtentHandle) -> Result<&ArenaExtent, PsiMemError> {
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        self.extents.get(index).ok_or(PsiMemError::InvalidHandle)
    }

    fn live_extent(&self, handle: ArenaExtentHandle) -> Result<ArenaExtent, PsiMemError> {
        let extent = *self.extent_ref(handle)?;
        match extent.state {
            ExtentState::Live => Ok(extent),
            ExtentState::Freed | ExtentState::Split => Err(PsiMemError::UseAfterFree),
        }
    }

    /// Issues a new root extent bump-allocated inside the arena's growable slab.
    pub fn issue_root(
        &mut self,
        byte_len: usize,
        align: usize,
        permissions: u8,
    ) -> Result<ArenaExtentHandle, PsiMemError> {
        if align == 0 || !align.is_power_of_two() {
            return Err(PsiMemError::Misaligned);
        }
        let aligned_base = align_up(self.slab_top, align).ok_or(PsiMemError::CapacityOverflow)?;
        let end = aligned_base
            .checked_add(byte_len)
            .ok_or(PsiMemError::CapacityOverflow)?;
        self.ensure_slab_capacity(end)?;
        let alloc_id = self.next_alloc_id;
        self.next_alloc_id = self
            .next_alloc_id
            .checked_add(1)
            .ok_or(PsiMemError::CapacityOverflow)?;
        self.slab_top = end;
        // Reservation changes metadata only. A successful store advances dirty_bytes.
        self.dirty = true;
        self.push_extent(ArenaExtent {
            alloc_id,
            base: aligned_base,
            len: byte_len,
            lineage_id: alloc_id,
            lineage_bits: 0,
            lineage_depth: 0,
            permissions,
            state: ExtentState::Live,
        })
    }

    /// Splits a live extent at `split_offset` into two sibling child extents.
    pub fn split_at(
        &mut self,
        handle: ArenaExtentHandle,
        split_offset: usize,
    ) -> Result<(ArenaExtentHandle, ArenaExtentHandle), PsiMemError> {
        let parent = self.live_extent(handle)?;
        if split_offset == 0 || split_offset >= parent.len || parent.lineage_depth >= 63 {
            return Err(PsiMemError::InvalidSplitOrMerge);
        }
        if self.has_active_borrows_or_loans(handle) {
            return Err(PsiMemError::AliasingConflict);
        }
        let parent_index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        self.extents[parent_index].state = ExtentState::Split;
        let child_depth = parent.lineage_depth + 1;
        let left_bits = parent.lineage_bits << 1;
        let right_bits = left_bits | 1;
        let left = self.push_extent(ArenaExtent {
            alloc_id: parent.alloc_id,
            base: parent.base,
            len: split_offset,
            lineage_id: parent.lineage_id,
            lineage_bits: left_bits,
            lineage_depth: child_depth,
            permissions: parent.permissions,
            state: ExtentState::Live,
        })?;
        let right = self.push_extent(ArenaExtent {
            alloc_id: parent.alloc_id,
            base: parent.base + split_offset,
            len: parent.len - split_offset,
            lineage_id: parent.lineage_id,
            lineage_bits: right_bits,
            lineage_depth: child_depth,
            permissions: parent.permissions,
            state: ExtentState::Live,
        })?;
        Ok((left, right))
    }

    /// Monotonically narrows permissions on a live extent.
    pub fn attenuate(
        &mut self,
        handle: ArenaExtentHandle,
        permission_mask: u8,
    ) -> Result<(), PsiMemError> {
        let parent = self.live_extent(handle)?;
        if (permission_mask & !parent.permissions) != 0 {
            return Err(PsiMemError::PermissionDenied);
        }
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        self.extents[index].permissions &= permission_mask;
        self.dirty = true;
        Ok(())
    }

    /// Recombines two adjacent live sibling extents produced by [`Self::split_at`].
    pub fn merge(
        &mut self,
        left_handle: ArenaExtentHandle,
        right_handle: ArenaExtentHandle,
    ) -> Result<ArenaExtentHandle, PsiMemError> {
        if left_handle == right_handle {
            return Err(PsiMemError::InvalidSplitOrMerge);
        }
        let left = self.live_extent(left_handle)?;
        let right = self.live_extent(right_handle)?;
        if left.alloc_id != right.alloc_id
            || left.lineage_id != right.lineage_id
            || left.lineage_depth == 0
            || left.lineage_depth != right.lineage_depth
            || (left.lineage_bits ^ right.lineage_bits) != 1
            || (left.lineage_bits & 1) != 0
            || left.base + left.len != right.base
            || left.permissions != right.permissions
        {
            return Err(PsiMemError::InvalidSplitOrMerge);
        }
        if self.has_active_borrows_or_loans(left_handle)
            || self.has_active_borrows_or_loans(right_handle)
        {
            return Err(PsiMemError::AliasingConflict);
        }
        let left_idx = left_handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        let right_idx = right_handle
            .slot_index()
            .ok_or(PsiMemError::InvalidHandle)?;
        self.extents[left_idx].state = ExtentState::Split;
        self.extents[right_idx].state = ExtentState::Split;
        self.push_extent(ArenaExtent {
            alloc_id: left.alloc_id,
            base: left.base,
            len: left.len + right.len,
            lineage_id: left.lineage_id,
            lineage_bits: left.lineage_bits >> 1,
            lineage_depth: left.lineage_depth - 1,
            permissions: left.permissions,
            state: ExtentState::Live,
        })
    }

    /// Frees a live extent with `EXT_PERM_FREE`, refusing double-free and
    /// active borrows/loans.
    pub fn free(&mut self, handle: ArenaExtentHandle) -> Result<(), PsiMemError> {
        let extent = *self.extent_ref(handle)?;
        match extent.state {
            ExtentState::Freed => return Err(PsiMemError::DoubleFree),
            ExtentState::Split => return Err(PsiMemError::UseAfterFree),
            ExtentState::Live => {}
        }
        if (extent.permissions & EXT_PERM_FREE) == 0 {
            return Err(PsiMemError::PermissionDenied);
        }
        if self.has_active_borrows_or_loans(handle) {
            return Err(PsiMemError::AliasingConflict);
        }
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        self.extents[index].state = ExtentState::Freed;
        self.dirty = true;
        Ok(())
    }

    fn check_access(
        &self,
        handle: ArenaExtentHandle,
        offset: usize,
        size: usize,
        align: usize,
        required_perm: u8,
    ) -> Result<usize, PsiMemError> {
        let extent = self.live_extent(handle)?;
        if (extent.permissions & required_perm) != required_perm {
            return Err(PsiMemError::PermissionDenied);
        }
        let end = offset.checked_add(size).ok_or(PsiMemError::OutOfBounds)?;
        if end > extent.len {
            return Err(PsiMemError::OutOfBounds);
        }
        let abs = extent
            .base
            .checked_add(offset)
            .ok_or(PsiMemError::OutOfBounds)?;
        if align > 1 && !abs.is_multiple_of(align) {
            return Err(PsiMemError::Misaligned);
        }
        Ok(abs)
    }

    pub fn store_bytes(
        &mut self,
        handle: ArenaExtentHandle,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), PsiMemError> {
        let abs = self.check_access(handle, offset, bytes.len(), 1, EXT_PERM_WRITE)?;
        self.slab[abs..abs + bytes.len()].copy_from_slice(bytes);
        self.mark_initialized(abs, bytes.len());
        Ok(())
    }

    pub fn load_bytes(
        &self,
        handle: ArenaExtentHandle,
        offset: usize,
        len: usize,
    ) -> Result<&[u8], PsiMemError> {
        let abs = self.check_access(handle, offset, len, 1, EXT_PERM_READ)?;
        if !self.is_range_initialized(abs, len) {
            return Err(PsiMemError::UninitializedRead);
        }
        Ok(&self.slab[abs..abs + len])
    }

    pub fn store_u8(
        &mut self,
        handle: ArenaExtentHandle,
        offset: usize,
        value: u8,
    ) -> Result<(), PsiMemError> {
        self.store_bytes(handle, offset, &[value])
    }

    pub fn load_u8(&self, handle: ArenaExtentHandle, offset: usize) -> Result<u8, PsiMemError> {
        Ok(self.load_bytes(handle, offset, 1)?[0])
    }

    pub fn store_u16(
        &mut self,
        handle: ArenaExtentHandle,
        offset: usize,
        value: u16,
    ) -> Result<(), PsiMemError> {
        let abs = self.check_access(handle, offset, 2, 2, EXT_PERM_WRITE)?;
        self.slab[abs..abs + 2].copy_from_slice(&value.to_le_bytes());
        self.mark_initialized(abs, 2);
        Ok(())
    }

    pub fn load_u16(&self, handle: ArenaExtentHandle, offset: usize) -> Result<u16, PsiMemError> {
        let abs = self.check_access(handle, offset, 2, 2, EXT_PERM_READ)?;
        if !self.is_range_initialized(abs, 2) {
            return Err(PsiMemError::UninitializedRead);
        }
        Ok(u16::from_le_bytes([self.slab[abs], self.slab[abs + 1]]))
    }

    pub fn store_u32(
        &mut self,
        handle: ArenaExtentHandle,
        offset: usize,
        value: u32,
    ) -> Result<(), PsiMemError> {
        let abs = self.check_access(handle, offset, 4, 4, EXT_PERM_WRITE)?;
        self.slab[abs..abs + 4].copy_from_slice(&value.to_le_bytes());
        self.mark_initialized(abs, 4);
        Ok(())
    }

    pub fn load_u32(&self, handle: ArenaExtentHandle, offset: usize) -> Result<u32, PsiMemError> {
        let abs = self.check_access(handle, offset, 4, 4, EXT_PERM_READ)?;
        if !self.is_range_initialized(abs, 4) {
            return Err(PsiMemError::UninitializedRead);
        }
        Ok(u32::from_le_bytes([
            self.slab[abs],
            self.slab[abs + 1],
            self.slab[abs + 2],
            self.slab[abs + 3],
        ]))
    }

    pub fn store_u64(
        &mut self,
        handle: ArenaExtentHandle,
        offset: usize,
        value: u64,
    ) -> Result<(), PsiMemError> {
        let abs = self.check_access(handle, offset, 8, 8, EXT_PERM_WRITE)?;
        self.slab[abs..abs + 8].copy_from_slice(&value.to_le_bytes());
        self.mark_initialized(abs, 8);
        Ok(())
    }

    pub fn load_u64(&self, handle: ArenaExtentHandle, offset: usize) -> Result<u64, PsiMemError> {
        let abs = self.check_access(handle, offset, 8, 8, EXT_PERM_READ)?;
        if !self.is_range_initialized(abs, 8) {
            return Err(PsiMemError::UninitializedRead);
        }
        Ok(u64::from_le_bytes([
            self.slab[abs],
            self.slab[abs + 1],
            self.slab[abs + 2],
            self.slab[abs + 3],
            self.slab[abs + 4],
            self.slab[abs + 5],
            self.slab[abs + 6],
            self.slab[abs + 7],
        ]))
    }

    /// Creates a cross-frame borrow checking bounds, permissions, and aliasing.
    pub fn create_ref(
        &mut self,
        extent: ArenaExtentHandle,
        offset: usize,
        len: usize,
        frame_depth: usize,
        mutable: bool,
    ) -> Result<ArenaRefHandle, PsiMemError> {
        let perm = if mutable { EXT_PERM_RW } else { EXT_PERM_READ };
        let _ = self.check_access(extent, offset, len, 1, perm)?;
        let new_end = offset + len;
        for existing in &self.refs {
            if !existing.active || existing.extent != extent {
                continue;
            }
            let existing_end = existing.offset + existing.len;
            let overlaps = offset < existing_end && existing.offset < new_end;
            if overlaps && (mutable || existing.mutable) {
                return Err(PsiMemError::AliasingConflict);
            }
        }
        let next = u32::try_from(self.refs.len() + 1).map_err(|_| PsiMemError::CapacityOverflow)?;
        self.refs.push(ArenaRefSlot {
            extent,
            offset,
            len,
            frame_depth,
            mutable,
            active: true,
        });
        self.dirty = true;
        Ok(ArenaRefHandle(next))
    }

    /// Fails closed if returning `handle` would escape a dying call frame.
    pub fn check_return_ref(
        &self,
        handle: ArenaRefHandle,
        returning_frame_depth: usize,
    ) -> Result<(), PsiMemError> {
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        let slot = self.refs.get(index).ok_or(PsiMemError::InvalidHandle)?;
        if !slot.active || slot.frame_depth >= returning_frame_depth {
            return Err(PsiMemError::DanglingRef);
        }
        Ok(())
    }

    /// Deactivates all borrows rooted in `frame_depth` when that frame exits.
    pub fn release_frame_refs(&mut self, frame_depth: usize) {
        for slot in &mut self.refs {
            if slot.active && slot.frame_depth >= frame_depth {
                slot.active = false;
            }
        }
    }

    /// Begins a component byte or bounded scalar loan on a live extent.
    pub fn begin_loan(
        &mut self,
        extent: ArenaExtentHandle,
        offset: usize,
        len: usize,
        scalar_range: Option<(u64, u64)>,
    ) -> Result<ArenaLoanHandle, PsiMemError> {
        let _ = self.check_access(extent, offset, len, 1, EXT_PERM_RW)?;
        let (is_scalar, min_value, max_value) = match scalar_range {
            Some((min_val, max_val)) if min_val <= max_val => (true, min_val, max_val),
            Some(_) => return Err(PsiMemError::LoanRangeViolation),
            None => (false, 0, u64::MAX),
        };
        let next =
            u32::try_from(self.loans.len() + 1).map_err(|_| PsiMemError::CapacityOverflow)?;
        self.loans.push(ArenaLoanScope {
            extent,
            offset,
            len,
            is_scalar,
            min_value,
            max_value,
            active: true,
        });
        self.dirty = true;
        Ok(ArenaLoanHandle(next))
    }

    pub fn write_scalar_loan(
        &mut self,
        handle: ArenaLoanHandle,
        value: u64,
    ) -> Result<(), PsiMemError> {
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        let loan = *self.loans.get(index).ok_or(PsiMemError::InvalidHandle)?;
        if !loan.active {
            return Err(PsiMemError::LoanEnded);
        }
        if !loan.is_scalar || value < loan.min_value || value > loan.max_value {
            return Err(PsiMemError::LoanRangeViolation);
        }
        match loan.len {
            1 => self.store_u8(
                loan.extent,
                loan.offset,
                u8::try_from(value).map_err(|_| PsiMemError::LoanRangeViolation)?,
            ),
            2 => self.store_u16(
                loan.extent,
                loan.offset,
                u16::try_from(value).map_err(|_| PsiMemError::LoanRangeViolation)?,
            ),
            4 => self.store_u32(
                loan.extent,
                loan.offset,
                u32::try_from(value).map_err(|_| PsiMemError::LoanRangeViolation)?,
            ),
            8 => self.store_u64(loan.extent, loan.offset, value),
            _ => Err(PsiMemError::Misaligned),
        }
    }

    pub fn end_loan(&mut self, handle: ArenaLoanHandle) -> Result<(), PsiMemError> {
        let index = handle.slot_index().ok_or(PsiMemError::InvalidHandle)?;
        let loan = self
            .loans
            .get_mut(index)
            .ok_or(PsiMemError::InvalidHandle)?;
        if !loan.active {
            return Err(PsiMemError::LoanEnded);
        }
        loan.active = false;
        Ok(())
    }

    fn has_active_borrows_or_loans(&self, handle: ArenaExtentHandle) -> bool {
        self.refs
            .iter()
            .any(|slot| slot.active && slot.extent == handle)
            || self
                .loans
                .iter()
                .any(|loan| loan.active && loan.extent == handle)
    }
}

// Caller (`issue_root`) must validate that `align` is a nonzero power of two.
#[inline]
const fn align_up(value: usize, align: usize) -> Option<usize> {
    let mask = align - 1;
    match value.checked_add(mask) {
        Some(rounded) => Some(rounded & !mask),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leaf_arena_stays_unallocated_for_pure_scalar_runs() {
        let mut leaf = LeafPsiMemArena::new();
        assert_eq!(
            std::mem::size_of::<LeafPsiMemArena>(),
            std::mem::size_of::<usize>()
        );
        assert!(!leaf.is_allocated());
        assert!(leaf.get().is_none());
        leaf.reset();
        assert!(!leaf.is_allocated());

        let arena = leaf.get_or_init();
        let ext = arena.issue_root(64, 8, EXT_PERM_RWF).unwrap();
        arena.store_u64(ext, 0, 0xDEAD_BEEF_CAFE_BABEu64).unwrap();
        assert_eq!(arena.load_u64(ext, 0).unwrap(), 0xDEAD_BEEF_CAFE_BABEu64);
        assert!(leaf.is_allocated());
        assert_eq!(leaf.get().unwrap().dirty_bytes(), 8);

        leaf.reset();
        let arena = leaf.get().unwrap();
        assert!(!arena.is_dirty());
        assert_eq!(arena.dirty_bytes(), 0);
        assert_eq!(arena.slab_top(), 0);
    }

    #[test]
    fn reservations_and_empty_writes_do_not_expand_the_reset_range() {
        let mut arena = PsiMemArena::new();
        let length = INITIAL_SLAB_BYTES * 2;
        let root = arena.issue_root(length, 8, EXT_PERM_RWF).unwrap();
        arena.store_bytes(root, length, &[]).unwrap();
        assert_eq!(arena.dirty_bytes(), 0);
        arena.reset();
        assert_eq!(arena.load_u64(root, 0), Err(PsiMemError::InvalidHandle));

        let fresh = arena.issue_root(length, 8, EXT_PERM_RWF).unwrap();
        arena.store_bytes(fresh, 63, &[1, 2]).unwrap();
        arena.store_u64(fresh, 0, 42).unwrap();
        assert_eq!(arena.dirty_bytes(), 65);
        arena.reset();
        assert_eq!(arena.slab[63..65], [0, 0]);
        let next = arena.issue_root(length, 8, EXT_PERM_RWF).unwrap();
        for offset in [63, 64] {
            assert_eq!(
                arena.load_bytes(next, offset, 1),
                Err(PsiMemError::UninitializedRead)
            );
        }
    }

    #[test]
    fn dirty_reset_zeroes_touched_bytes_and_grows_past_initial_slab_without_cap() {
        let mut arena = PsiMemArena::new();
        assert_eq!(arena.slab_len(), INITIAL_SLAB_BYTES);

        // Allocate beyond the 16 KiB initial fast-path slab to verify zero hard caps.
        let large_len = INITIAL_SLAB_BYTES + 4096;
        let large = arena.issue_root(large_len, 8, EXT_PERM_RWF).unwrap();
        arena.store_u64(large, INITIAL_SLAB_BYTES, 42).unwrap();
        assert_eq!(arena.load_u64(large, INITIAL_SLAB_BYTES).unwrap(), 42);
        assert!(arena.slab_len() >= large_len);
        let grown_cap = arena.slab_len();

        arena.reset();
        assert_eq!(arena.slab_len(), grown_cap);
        assert_eq!(arena.dirty_bytes(), 0);

        // Fresh extent at offset 0 must treat bytes as uninitialized after reset.
        let fresh = arena.issue_root(16, 8, EXT_PERM_RWF).unwrap();
        assert_eq!(
            arena.load_u64(fresh, 0),
            Err(PsiMemError::UninitializedRead)
        );
        arena.store_u64(fresh, 0, 99).unwrap();
        assert_eq!(arena.load_u64(fresh, 0), Ok(99));
    }

    #[test]
    fn extent_split_attenuate_merge_and_free_enforce_conservation() {
        let mut arena = PsiMemArena::new();
        let root = arena.issue_root(32, 8, EXT_PERM_RWF).unwrap();
        let (left, right) = arena.split_at(root, 16).unwrap();
        assert_eq!(arena.store_u64(root, 0, 1), Err(PsiMemError::UseAfterFree));

        arena.store_u64(left, 0, 11).unwrap();
        arena.store_u64(right, 0, 22).unwrap();
        // Mismatched permissions block merge until both sides match.
        arena.attenuate(left, EXT_PERM_RW).unwrap();
        assert_eq!(
            arena.attenuate(left, EXT_PERM_RWF),
            Err(PsiMemError::PermissionDenied)
        );
        assert_eq!(
            arena.merge(left, right),
            Err(PsiMemError::InvalidSplitOrMerge)
        );

        arena.attenuate(right, EXT_PERM_RW).unwrap();
        let merged = arena.merge(left, right).unwrap();
        assert_eq!(arena.load_u64(merged, 0), Ok(11));
        assert_eq!(arena.load_u64(merged, 16), Ok(22));
        // Free fails without EXT_PERM_FREE.
        assert_eq!(arena.free(merged), Err(PsiMemError::PermissionDenied));

        let freeable = arena.issue_root(8, 8, EXT_PERM_RWF).unwrap();
        arena.free(freeable).unwrap();
        assert_eq!(arena.free(freeable), Err(PsiMemError::DoubleFree));
    }

    #[test]
    fn refs_and_scalar_loans_enforce_aliasing_dangling_and_bounds() {
        let mut arena = PsiMemArena::new();
        let ext = arena.issue_root(32, 8, EXT_PERM_RWF).unwrap();

        let shared_a = arena.create_ref(ext, 0, 8, 1, false).unwrap();
        let _shared_b = arena.create_ref(ext, 0, 8, 1, false).unwrap();
        assert_eq!(
            arena.create_ref(ext, 0, 8, 1, true),
            Err(PsiMemError::AliasingConflict)
        );
        assert_eq!(
            arena.check_return_ref(shared_a, 1),
            Err(PsiMemError::DanglingRef)
        );
        assert_eq!(arena.check_return_ref(shared_a, 2), Ok(()));
        arena.release_frame_refs(1);

        let loan = arena.begin_loan(ext, 8, 8, Some((10, 20))).unwrap();
        assert_eq!(
            arena.write_scalar_loan(loan, 9),
            Err(PsiMemError::LoanRangeViolation)
        );
        arena.write_scalar_loan(loan, 15).unwrap();
        assert_eq!(arena.load_u64(ext, 8), Ok(15));
        arena.end_loan(loan).unwrap();
        assert_eq!(
            arena.write_scalar_loan(loan, 16),
            Err(PsiMemError::LoanEnded)
        );
    }

    #[test]
    #[ignore]
    fn leaf_psi_mem_arena_benchmark() {
        const RUNS: usize = 50_000;
        let mut eager_scalar_samples = Vec::with_capacity(5);
        let mut leaf_scalar_samples = Vec::with_capacity(5);
        let mut eager_mem_samples = Vec::with_capacity(5);
        let mut dirty_mem_samples = Vec::with_capacity(5);
        let mut checksum = 0u64;

        for _ in 0..5 {
            // 1. Pure scalar runs: eager 16 KiB slab alloc/zero vs LeafPsiMemArena (0 alloc, 0 zero).
            let start = std::time::Instant::now();
            let mut eager = PsiMemArena::new();
            for step in 0..RUNS {
                eager.slab.fill(0);
                eager.init_bits.fill(0);
                checksum ^= step as u64;
            }
            eager_scalar_samples.push(start.elapsed().as_micros());

            let start = std::time::Instant::now();
            let mut leaf = LeafPsiMemArena::new();
            for step in 0..RUNS {
                leaf.reset();
                checksum ^= step as u64;
            }
            leaf_scalar_samples.push(start.elapsed().as_micros());

            // 2. Small memory-using runs (64 B written per run): full 16 KiB zero vs O(dirty_bytes) reset.
            let start = std::time::Instant::now();
            let mut eager_mem = PsiMemArena::new();
            for step in 0..RUNS {
                let ext = eager_mem.issue_root(64, 8, EXT_PERM_RWF).unwrap();
                eager_mem.store_u64(ext, 0, step as u64).unwrap();
                checksum ^= eager_mem.load_u64(ext, 0).unwrap();
                eager_mem.slab.fill(0);
                eager_mem.init_bits.fill(0);
                eager_mem.extents.clear();
                eager_mem.slab_top = 0;
                eager_mem.dirty_bytes = 0;
                eager_mem.dirty = false;
            }
            eager_mem_samples.push(start.elapsed().as_micros());

            let start = std::time::Instant::now();
            let mut dirty_leaf = LeafPsiMemArena::new();
            for step in 0..RUNS {
                let arena = dirty_leaf.get_or_init();
                let ext = arena.issue_root(64, 8, EXT_PERM_RWF).unwrap();
                arena.store_u64(ext, 0, step as u64).unwrap();
                checksum ^= arena.load_u64(ext, 0).unwrap();
                dirty_leaf.reset();
            }
            dirty_mem_samples.push(start.elapsed().as_micros());
        }

        eager_scalar_samples.sort_unstable();
        leaf_scalar_samples.sort_unstable();
        eager_mem_samples.sort_unstable();
        dirty_mem_samples.sort_unstable();
        eprintln!(
            "leaf_psi_mem_arena_benchmark ({RUNS} runs): pure_scalar eager={}us leaf={}us ({:.1}x) | 64B_mem full_zero={}us dirty_reset={}us ({:.2}x) checksum={checksum}",
            eager_scalar_samples[2],
            leaf_scalar_samples[2],
            eager_scalar_samples[2] as f64 / leaf_scalar_samples[2].max(1) as f64,
            eager_mem_samples[2],
            dirty_mem_samples[2],
            eager_mem_samples[2] as f64 / dirty_mem_samples[2].max(1) as f64,
        );
    }
}
