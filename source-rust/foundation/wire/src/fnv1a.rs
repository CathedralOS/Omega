// Incremental 64-bit FNV-1a non-cryptographic hasher with framed and
// terminator-delimited field helpers for `wire`.

#[derive(Clone, Copy)]
pub struct Fnv1a(u64);

impl Fnv1a {
    pub const OFFSET_BASIS: u64 = 0xcbf29ce484222325;
    pub const PRIME: u64 = 0x100000001b3;

    pub const fn new() -> Self {
        Self(Self::OFFSET_BASIS)
    }

    pub const fn resume(state: u64) -> Self {
        Self(state)
    }

    #[inline]
    pub fn byte(&mut self, byte: u8) {
        self.0 ^= u64::from(byte);
        self.0 = self.0.wrapping_mul(Self::PRIME);
    }

    #[inline]
    pub fn flag(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    #[inline]
    pub fn bytes(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.byte(byte);
        }
    }

    #[inline]
    pub fn u16(&mut self, value: u16) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline]
    pub fn u32(&mut self, value: u32) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline]
    pub fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline]
    pub fn bytes_terminated(&mut self, bytes: &[u8], terminator: u8) {
        self.bytes(bytes);
        self.byte(terminator);
    }

    #[inline]
    pub fn bytes_framed(&mut self, bytes: &[u8]) {
        self.u64(bytes.len() as u64);
        self.bytes(bytes);
    }

    #[inline]
    pub fn string_terminated(&mut self, value: &str) {
        self.bytes(value.as_bytes());
        self.byte(0);
    }

    #[inline]
    pub fn string_framed(&mut self, value: &str) {
        self.u64(value.len() as u64);
        self.bytes(value.as_bytes());
    }

    // Widen to `u64` so 32-bit and 64-bit hosts hash identical lengths to the same digest.
    #[inline]
    pub fn usize(&mut self, value: usize) {
        self.u64(value as u64);
    }

    #[inline]
    pub const fn finish(self) -> u64 {
        self.0
    }

    // Remaps an accidental zero digest so callers that reserve `0` as an empty
    // or unhashed sentinel never collide with a valid hash.
    #[inline]
    pub const fn finish_or(self, fallback: u64) -> u64 {
        if self.0 == 0 { fallback } else { self.0 }
    }
}

impl Default for Fnv1a {
    fn default() -> Self {
        Self::new()
    }
}
