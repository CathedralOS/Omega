/*
High-water-mark `dirty_end` byte-buffer reset helper (Mark 3 emission win).

Tracks the highest byte offset touched in a reusable byte buffer so repeated
emission cycles zero only `[0..dirty_end]` in O(dirty_end) rather than clearing
the full buffer capacity. `DirtyBuffer` grows transparently on demand (zero
hard caps), and `DirtyRangeState` mirrors Omega's slice-based `dirty_buffer.omg`
for caller-owned byte slices.
*/

/// High-water-mark state over a caller-owned reusable byte slice.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DirtyRangeState {
    pub len: usize,
    pub dirty_end: usize,
}

impl DirtyRangeState {
    #[inline]
    pub const fn new() -> Self {
        Self {
            len: 0,
            dirty_end: 0,
        }
    }

    #[inline]
    pub fn mark(&mut self, end_offset: usize) {
        if end_offset > self.dirty_end {
            self.dirty_end = end_offset;
        }
        if end_offset > self.len {
            self.len = end_offset;
        }
    }

    /// Bounds-checked copy into `buffer[offset..offset + source.len()]` that
    /// advances `dirty_end` and `len`.
    #[inline]
    pub fn write_bytes(&mut self, buffer: &mut [u8], offset: usize, source: &[u8]) -> bool {
        let Some(end) = offset.checked_add(source.len()) else {
            return false;
        };
        if end > buffer.len() {
            return false;
        }
        buffer[offset..end].copy_from_slice(source);
        self.mark(end);
        true
    }

    /// Zero only `[0..min(dirty_end, buffer.len())]`, reset `len` and
    /// `dirty_end` to 0, and return the exact number of bytes cleared.
    #[inline]
    pub fn reset(&mut self, buffer: &mut [u8]) -> usize {
        let limit = self.dirty_end.min(buffer.len());
        self.len = 0;
        self.dirty_end = 0;
        if limit > 0 {
            buffer[..limit].fill(0);
        }
        limit
    }
}

/// Growable reusable output byte buffer with O(dirty_end) reset.
#[derive(Debug, Clone, Default)]
pub struct DirtyBuffer {
    storage: Vec<u8>,
    state: DirtyRangeState,
}

impl DirtyBuffer {
    #[inline]
    pub const fn new() -> Self {
        Self {
            storage: Vec::new(),
            state: DirtyRangeState::new(),
        }
    }

    /// Pre-allocate `capacity` zeroed backing bytes (grows transparently if
    /// writes exceed `capacity`).
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            storage: vec![0u8; capacity],
            state: DirtyRangeState::new(),
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.state.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.state.len == 0
    }

    #[inline]
    pub const fn dirty_end(&self) -> usize {
        self.state.dirty_end
    }

    #[inline]
    pub fn backing_capacity(&self) -> usize {
        self.storage.len()
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.storage[..self.state.len]
    }

    #[inline]
    pub fn as_mut_bytes(&mut self) -> &mut [u8] {
        &mut self.storage[..self.state.len]
    }

    #[inline]
    pub fn ensure_backing(&mut self, required_len: usize) {
        if required_len > self.storage.len() {
            self.storage.resize(required_len, 0);
        }
    }

    #[inline]
    pub fn write_at(&mut self, offset: usize, bytes: &[u8]) {
        let end = offset
            .checked_add(bytes.len())
            .expect("DirtyBuffer offset overflow");
        self.ensure_backing(end);
        self.storage[offset..end].copy_from_slice(bytes);
        self.state.mark(end);
    }

    #[inline]
    pub fn push_bytes(&mut self, bytes: &[u8]) {
        self.write_at(self.state.len, bytes);
    }

    /// Zero only `[0..dirty_end]`, reset `len` and `dirty_end` to 0 while
    /// retaining backing storage, and return the exact number of bytes cleared.
    #[inline]
    pub fn reset_dirty(&mut self) -> usize {
        self.state.reset(&mut self.storage)
    }
}

#[cfg(test)]
mod tests {
    use super::{DirtyBuffer, DirtyRangeState};

    #[test]
    fn dirty_buffer_clears_only_touched_prefix_and_grows_without_cap() {
        let mut buffer = DirtyBuffer::with_capacity(64 * 1024);
        assert!(buffer.is_empty());
        assert_eq!(buffer.dirty_end(), 0);
        assert_eq!(buffer.reset_dirty(), 0);

        buffer.push_bytes(b"hello");
        buffer.write_at(128, &[0xAB; 16]);
        assert_eq!(buffer.len(), 144);
        assert_eq!(buffer.dirty_end(), 144);
        assert_eq!(&buffer.as_bytes()[..5], b"hello");
        assert_eq!(&buffer.as_bytes()[128..144], &[0xAB; 16]);

        let cleared = buffer.reset_dirty();
        assert_eq!(cleared, 144);
        assert!(buffer.is_empty());
        assert_eq!(buffer.dirty_end(), 0);
        assert_eq!(buffer.backing_capacity(), 64 * 1024);
        assert!(buffer.storage[..256].iter().all(|&byte| byte == 0));

        // Transparent growth beyond initial capacity.
        buffer.write_at(100 * 1024, &[0x55; 32]);
        assert_eq!(buffer.len(), 100 * 1024 + 32);
        assert_eq!(buffer.dirty_end(), 100 * 1024 + 32);
        assert_eq!(buffer.reset_dirty(), 100 * 1024 + 32);
    }

    #[test]
    fn dirty_range_state_rejects_out_of_bounds_writes() {
        let mut slice = [0u8; 16];
        let mut state = DirtyRangeState::new();
        assert!(!state.write_bytes(&mut slice, 12, &[1, 2, 3, 4, 5]));
        assert_eq!(state.dirty_end, 0);
        assert!(state.write_bytes(&mut slice, 4, &[9, 8, 7]));
        assert_eq!(state.len, 7);
        assert_eq!(state.dirty_end, 7);
        assert_eq!(state.reset(&mut slice), 7);
        assert_eq!(slice, [0u8; 16]);
    }
}
