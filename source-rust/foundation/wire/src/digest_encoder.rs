// Domain-separated BLAKE3 input framing and lowercase hex formatting for
// `wire`.

// The domain prefix is fed raw at construction without a length prefix, so
// callers must choose prefix-free or NUL-terminated domain tags (e.g. `b"record\0"`).
#[derive(Clone)]
pub struct DomainDigestEncoder(crate::crypto::blake3::Hasher);

impl DomainDigestEncoder {
    #[inline]
    pub fn new(domain: &[u8]) -> Self {
        let mut digest = crate::crypto::blake3::Hasher::new();
        if !domain.is_empty() {
            digest.update(domain);
        }
        Self(digest)
    }

    #[inline]
    pub fn finish(self) -> [u8; 32] {
        self.0.finalize().into()
    }

    #[inline]
    pub fn byte(&mut self, value: u8) {
        self.0.update(&[value]);
    }

    #[inline]
    pub fn len(&mut self, field_length: usize) {
        self.0.update(&(field_length as u64).to_le_bytes());
    }

    #[inline]
    pub fn u16(&mut self, value: u16) {
        self.0.update(&value.to_le_bytes());
    }

    #[inline]
    pub fn u32(&mut self, value: u32) {
        self.0.update(&value.to_le_bytes());
    }

    #[inline]
    pub fn u64(&mut self, value: u64) {
        self.0.update(&value.to_le_bytes());
    }

    #[inline]
    pub fn i64(&mut self, value: i64) {
        self.0.update(&value.to_le_bytes());
    }

    /// Appends a field whose width or boundary is already defined by the format.
    #[inline]
    pub fn raw(&mut self, bytes: &[u8]) {
        if !bytes.is_empty() {
            self.0.update(bytes);
        }
    }

    /// Appends a little-endian `u64` byte length followed by the field.
    #[inline]
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        if !bytes.is_empty() {
            self.0.update(bytes);
        }
    }

    #[inline]
    pub fn string(&mut self, value: &str) {
        self.bytes(value.as_bytes());
    }

    pub fn strings<S: AsRef<str>>(&mut self, strings: &[S]) {
        self.len(strings.len());
        for string in strings {
            self.string(string.as_ref());
        }
    }

    #[inline]
    pub fn optional_string(&mut self, value: Option<&str>) {
        match value {
            Some(value) => {
                self.byte(1);
                self.string(value);
            }
            None => self.byte(0),
        }
    }

    #[inline]
    pub fn bool(&mut self, value: bool) {
        self.byte(u8::from(value));
    }

    #[inline]
    pub fn content(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
        let mut digest = Self::new(domain);
        digest.u64(bytes.len() as u64);
        digest.raw(bytes);
        digest.finish()
    }
}

#[inline]
pub fn content_identity(content: &[u8]) -> [u8; 32] {
    crate::crypto::blake3::hash(content).into()
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = vec![0u8; bytes.len() * 2];
    for (pair, &byte) in encoded.as_chunks_mut::<2>().0.iter_mut().zip(bytes) {
        pair[0] = DIGITS[(byte >> 4) as usize];
        pair[1] = DIGITS[(byte & 0xf) as usize];
    }
    String::from_utf8(encoded).expect("lowercase ASCII hex digits are valid UTF-8")
}
