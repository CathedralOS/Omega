// Low-level little-endian `Writer` and `Reader` primitives, bounded collection
// decoders, and canonical round-trip verification for declaration codecs.

use crate::CodecError;
use arena::NumericId;

const MAX_CONTENT_IDENTITY_BYTES: usize = 1 << 20;

#[derive(Clone, Copy, Default)]
enum EncodingRole {
    #[default]
    ClosedPublication,
    CheckingIdentity,
    ProofLedgerDigest,
}

enum ClosedTypeSink {
    Inline(crate::EncodedIntegerTypes),
    // Lazily allocated only when `Writer::nested()` is called so normal writers
    // pay zero heap allocation, refcount, or RefCell borrow overhead.
    Shared(std::rc::Rc<std::cell::RefCell<crate::EncodedIntegerTypes>>),
}

impl Default for ClosedTypeSink {
    fn default() -> Self {
        Self::Inline(crate::EncodedIntegerTypes::default())
    }
}

impl ClosedTypeSink {
    #[inline]
    fn record(&mut self, integer: semantic_vocabulary::IntegerType) -> Result<(), CodecError> {
        match self {
            Self::Inline(types) => types.record(integer),
            Self::Shared(types) => types.borrow_mut().record(integer),
        }
    }

    #[inline]
    fn merge(&mut self, incoming: crate::EncodedIntegerTypes) {
        match self {
            Self::Inline(types) => types.merge(incoming),
            Self::Shared(types) => types.borrow_mut().merge(incoming),
        }
    }

    fn share(&mut self) -> std::rc::Rc<std::cell::RefCell<crate::EncodedIntegerTypes>> {
        match self {
            Self::Shared(shared) => std::rc::Rc::clone(shared),
            Self::Inline(types) => {
                let shared = std::rc::Rc::new(std::cell::RefCell::new(std::mem::take(types)));
                let clone = std::rc::Rc::clone(&shared);
                *self = Self::Shared(shared);
                clone
            }
        }
    }

    fn into_inner(self) -> crate::EncodedIntegerTypes {
        match self {
            Self::Inline(types) => types,
            Self::Shared(shared) => std::rc::Rc::try_unwrap(shared)
                .map(std::cell::RefCell::into_inner)
                .unwrap_or_else(|shared| shared.borrow().clone()),
        }
    }
}

#[derive(Default)]
pub struct Writer {
    bytes: Vec<u8>,
    role: EncodingRole, // Distinguishes closed artifact publication from internal checking keys.
    closed_types: ClosedTypeSink,
}

impl Writer {
    /// Checking keys identify rigid widths; they do not publish executable code.
    pub fn checking_identity() -> Self {
        Self {
            role: EncodingRole::CheckingIdentity,
            ..Self::default()
        }
    }

    /// Checking-identity writer reusing an existing backing buffer.
    pub fn checking_identity_with_bytes(mut bytes: Vec<u8>) -> Self {
        bytes.clear();
        Self {
            bytes,
            role: EncodingRole::CheckingIdentity,
            closed_types: ClosedTypeSink::default(),
        }
    }

    /// Proof-ledger digest writer reusing an existing backing buffer while
    /// masking nominal machine contract commitments to `[1; 32]`.
    pub fn proof_ledger_digest_with_bytes(mut bytes: Vec<u8>) -> Self {
        bytes.clear();
        Self {
            bytes,
            role: EncodingRole::ProofLedgerDigest,
            closed_types: ClosedTypeSink::default(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(capacity),
            role: EncodingRole::ClosedPublication,
            closed_types: ClosedTypeSink::default(),
        }
    }

    pub fn with_bytes(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            ..Self::default()
        }
    }

    #[inline]
    pub(crate) fn is_checking_identity(&self) -> bool {
        matches!(
            self.role,
            EncodingRole::CheckingIdentity | EncodingRole::ProofLedgerDigest
        )
    }

    #[inline]
    pub fn masks_declaration_contract(&self) -> bool {
        matches!(self.role, EncodingRole::ProofLedgerDigest)
    }

    /// Local canonical keys keep their real bytes and share the closure
    /// traversal with the enclosing module or record.
    pub fn nested(&mut self) -> Self {
        Self {
            bytes: Vec::new(),
            role: self.role,
            closed_types: ClosedTypeSink::Shared(self.closed_types.share()),
        }
    }

    #[inline]
    pub fn require_integer_width(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        if self.is_checking_identity()
            && matches!(
                integer.width(),
                Some(semantic_vocabulary::IntegerWidth::Parameter(_))
            )
        {
            return Ok(());
        }
        self.closed_types.record(integer)
    }

    /// Returns the bytes and the fixed integer types recorded while writing them.
    pub fn finish_with_integer_types(self) -> (Vec<u8>, crate::EncodedIntegerTypes) {
        (self.bytes, self.closed_types.into_inner())
    }

    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    #[inline]
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.bytes.reserve(additional);
    }

    #[inline]
    pub fn reserve_exact(&mut self, additional: usize) {
        self.bytes.reserve_exact(additional);
    }

    #[inline]
    pub fn append_encoded(&mut self, bytes: &[u8], types: crate::EncodedIntegerTypes) {
        self.bytes.extend_from_slice(bytes);
        self.closed_types.merge(types);
    }

    #[inline(always)]
    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    #[inline(always)]
    pub fn u8_and_u32(&mut self, tag: u8, value: u32) {
        let le = value.to_le_bytes();
        self.bytes
            .extend_from_slice(&[tag, le[0], le[1], le[2], le[3]]);
    }

    #[inline(always)]
    pub fn u8_and_u64(&mut self, tag: u8, value: u64) {
        let le = value.to_le_bytes();
        self.bytes
            .extend_from_slice(&[tag, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7]]);
    }

    #[inline(always)]
    pub fn u8_and_id(&mut self, tag: u8, id: impl NumericId) {
        self.u8_and_u64(tag, id.get());
    }

    #[inline(always)]
    pub fn u8_and_u128(&mut self, tag: u8, value: u128) {
        let le = value.to_le_bytes();
        let mut buffer = [0u8; 17];
        buffer[0] = tag;
        buffer[1..17].copy_from_slice(&le);
        self.bytes.extend_from_slice(&buffer);
    }

    #[inline(always)]
    pub fn boolean(&mut self, value: bool) {
        self.u8(u8::from(value));
    }

    #[inline(always)]
    pub fn u16(&mut self, value: u16) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn u32(&mut self, value: u32) {
        self.bytes(&value.to_le_bytes());
    }

    /// Reserves a 4-byte little-endian `u32` slot in the output buffer and
    /// returns its starting byte offset for [`Self::patch_u32`].
    #[inline(always)]
    pub fn reserve_u32(&mut self) -> usize {
        let offset = self.bytes.len();
        self.bytes.extend_from_slice(&0_u32.to_le_bytes());
        offset
    }

    /// Overwrites a 4-byte slot previously reserved by [`Self::reserve_u32`].
    #[inline(always)]
    pub fn patch_u32(&mut self, offset: usize, value: u32) {
        self.bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn id(&mut self, id: impl NumericId) {
        self.bytes(&id.get().to_le_bytes());
    }

    pub fn len(&mut self, label: &'static str, len: usize) -> Result<(), CodecError> {
        self.u32(u32::try_from(len).map_err(|_| CodecError::CollectionTooLong(label))?);
        Ok(())
    }

    pub fn string(&mut self, label: &'static str, value: &str) -> Result<(), CodecError> {
        if value.len() > MAX_CONTENT_IDENTITY_BYTES {
            return Err(CodecError::StringTooLong(label));
        }
        self.reserve(4 + value.len());
        self.len(label, value.len())?;
        self.bytes(value.as_bytes());
        Ok(())
    }

    pub fn strings<S: AsRef<str>>(
        &mut self,
        label: &'static str,
        values: &[S],
    ) -> Result<(), CodecError> {
        let payload_bytes = values.iter().fold(4usize, |total, value| {
            total
                .saturating_add(4)
                .saturating_add(value.as_ref().len().min(MAX_CONTENT_IDENTITY_BYTES))
        });
        self.reserve(payload_bytes);
        self.len(label, values.len())?;
        for value in values {
            let value = value.as_ref();
            if value.len() > MAX_CONTENT_IDENTITY_BYTES {
                return Err(CodecError::StringTooLong(label));
            }
            self.len(label, value.len())?;
            self.bytes(value.as_bytes());
        }
        Ok(())
    }

    pub fn ids<I: NumericId>(
        &mut self,
        label: &'static str,
        values: &[I],
    ) -> Result<(), CodecError> {
        self.reserve(4usize.saturating_add(values.len().saturating_mul(8)));
        self.len(label, values.len())?;
        for value in values {
            self.id(*value);
        }
        Ok(())
    }

    pub fn counted<T>(
        &mut self,
        label: &'static str,
        values: &[T],
        encode: fn(&mut Writer, &T) -> Result<(), CodecError>,
    ) -> Result<(), CodecError> {
        self.len(label, values.len())?;
        for value in values {
            encode(self, value)?;
        }
        Ok(())
    }
}

pub struct Reader<'bytes> {
    bytes: &'bytes [u8],
    offset: usize, // Cursor into `bytes`; always `<= bytes.len()`.
    closed_types: crate::EncodedIntegerTypes, // Fixed integer widths observed while decoding.
}

impl<'bytes> Reader<'bytes> {
    pub fn new(bytes: &'bytes [u8]) -> Self {
        Self {
            bytes,
            offset: 0,
            closed_types: crate::EncodedIntegerTypes::default(),
        }
    }

    pub fn record_integer_type(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        self.closed_types.record(integer)
    }

    pub fn finish_integer_types(self) -> crate::EncodedIntegerTypes {
        self.closed_types
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.bytes.len() - self.offset
    }

    #[inline]
    pub fn take(&mut self, len: usize) -> Result<&'bytes [u8], CodecError> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or(CodecError::UnexpectedEnd)?;
        let bytes = self
            .bytes
            .get(self.offset..end)
            .ok_or(CodecError::UnexpectedEnd)?;
        self.offset = end;
        Ok(bytes)
    }

    #[inline]
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], CodecError> {
        self.take(N)?
            .try_into()
            .map_err(|_| CodecError::UnexpectedEnd)
    }

    #[inline]
    pub fn u8(&mut self) -> Result<u8, CodecError> {
        Ok(self.array::<1>()?[0])
    }

    #[inline]
    pub fn u16(&mut self) -> Result<u16, CodecError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn u32(&mut self) -> Result<u32, CodecError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn u64(&mut self) -> Result<u64, CodecError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn count(&mut self) -> Result<u32, CodecError> {
        self.u32()
    }

    #[inline]
    pub fn boolean(&mut self) -> Result<bool, CodecError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            value => Err(CodecError::InvalidBoolean(value)),
        }
    }

    pub fn str_slice(&mut self, label: &'static str) -> Result<&'bytes str, CodecError> {
        let len = usize::try_from(self.count()?).map_err(|_| CodecError::StringTooLong(label))?;
        if len == 0 {
            return Ok("");
        }
        if len > MAX_CONTENT_IDENTITY_BYTES {
            return Err(CodecError::StringTooLong(label));
        }
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes).map_err(|_| CodecError::InvalidUtf8(label))
    }

    pub fn string(&mut self, label: &'static str) -> Result<String, CodecError> {
        self.str_slice(label).map(str::to_owned)
    }

    pub fn arc_str(&mut self, label: &'static str) -> Result<std::sync::Arc<str>, CodecError> {
        self.str_slice(label).map(std::sync::Arc::from)
    }

    pub fn strings(&mut self, label: &'static str) -> Result<Vec<String>, CodecError> {
        let count = bounded_count(self, 4)?;
        if count == 0 {
            return Ok(Vec::new());
        }
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| CodecError::CollectionTooLong(label))?;
        for _ in 0..count {
            values.push(self.string(label)?);
        }
        Ok(values)
    }

    pub fn arc_strings(
        &mut self,
        label: &'static str,
    ) -> Result<Vec<std::sync::Arc<str>>, CodecError> {
        let count = bounded_count(self, 4)?;
        if count == 0 {
            return Ok(Vec::new());
        }
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| CodecError::CollectionTooLong(label))?;
        for _ in 0..count {
            values.push(self.arc_str(label)?);
        }
        Ok(values)
    }

    #[inline]
    pub fn id<T: NumericId>(&mut self, label: &'static str) -> Result<T, CodecError> {
        let raw = self.u64()?;
        T::new(raw).ok_or(CodecError::ZeroIdentity(label))
    }
}

pub fn encode_optional_id<I: NumericId>(writer: &mut Writer, id: Option<I>) {
    match id {
        None => writer.u8(0),
        Some(id) => {
            writer.u8(1);
            writer.id(id);
        }
    }
}

// Caps element counts against remaining input bytes before allocating so a
// forged length prefix cannot trigger an OOM allocation on a short buffer.
pub fn bounded_count(
    reader: &mut Reader<'_>,
    min_element_bytes: usize,
) -> Result<usize, CodecError> {
    debug_assert!(
        min_element_bytes > 0,
        "every encoded element occupies at least one byte"
    );
    let count = reader.count()?;
    let count = usize::try_from(count).map_err(|_| CodecError::UnexpectedEnd)?;
    if count > reader.remaining() / min_element_bytes {
        return Err(CodecError::UnexpectedEnd);
    }
    Ok(count)
}

pub fn decode_counted<T>(
    reader: &mut Reader<'_>,
    mut decode: impl FnMut(&mut Reader<'_>) -> Result<T, CodecError>,
) -> Result<Vec<T>, CodecError> {
    let count = bounded_count(reader, 1)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
    for _ in 0..count {
        values.push(decode(reader)?);
    }
    Ok(values)
}

pub fn decode_ids<I: NumericId>(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<Vec<I>, CodecError> {
    let count = bounded_count(reader, 8)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 8)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong(label))?;
    for chunk in raw_bytes.as_chunks::<8>().0 {
        let raw = u64::from_le_bytes(*chunk);
        values.push(I::new(raw).ok_or(CodecError::ZeroIdentity(label))?);
    }
    Ok(values)
}

pub fn strictly_increasing<T: Ord>(values: impl IntoIterator<Item = T>) -> bool {
    values.into_iter().is_sorted_by(|left, right| left < right)
}

pub fn require_increasing<T: Ord>(
    values: impl IntoIterator<Item = T>,
    label: &'static str,
) -> Result<(), CodecError> {
    if strictly_increasing(values) {
        Ok(())
    } else {
        Err(CodecError::NonCanonicalOrder(label))
    }
}

pub fn decode_bytes(reader: &mut Reader<'_>) -> Result<Vec<u8>, CodecError> {
    let len = bounded_count(reader, 1)?;
    if len == 0 {
        return Ok(Vec::new());
    }
    Ok(reader.take(len)?.to_vec())
}

pub fn decode_optional_id<I: NumericId>(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<Option<I>, CodecError> {
    match reader.u8()? {
        0 => Ok(None),
        1 => Ok(Some(reader.id(label)?)),
        tag => Err(CodecError::InvalidTag("OptionalSemanticId", tag)),
    }
}

// Enforces unique wire representation by rejecting trailing bytes and
// re-encoding the decoded value to confirm byte-for-byte identity.
pub fn decode_canonical<T>(
    bytes: &[u8],
    decode: impl FnOnce(&mut Reader<'_>) -> Result<T, CodecError>,
    encode: impl FnOnce(&T) -> Result<Vec<u8>, CodecError>,
) -> Result<T, CodecError> {
    let mut reader = Reader::new(bytes);
    let value = decode(&mut reader)?;
    if reader.remaining() != 0 {
        return Err(CodecError::TrailingBytes(reader.remaining()));
    }
    if encode(&value)? != bytes {
        return Err(CodecError::NonCanonicalEncoding);
    }
    Ok(value)
}
