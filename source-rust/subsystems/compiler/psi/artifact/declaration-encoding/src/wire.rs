// Low-level little-endian `Writer` and `Reader` primitives, bounded collection
// decoders, and canonical round-trip verification for declaration codecs.

use crate::CodecError;
use crate::id_widths::{IdFamily, IdWidths};
use arena::NumericId;

pub const MAX_CONTENT_IDENTITY_BYTES: usize = 1 << 20;

#[derive(Clone, Copy, Default)]
enum IdWidthMode {
    #[default]
    Fixed,
    Measure(IdWidths),
    Emit(IdWidths),
}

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
    id_widths: IdWidthMode,
}

impl Writer {
    /// Dry-run writer that records the maximum value of every semantic ID
    /// family into an [`IdWidths`] directory without allocating output bytes.
    pub fn measuring() -> Self {
        Self {
            bytes: Vec::new(),
            role: EncodingRole::ClosedPublication,
            closed_types: ClosedTypeSink::default(),
            id_widths: IdWidthMode::Measure(IdWidths::default()),
        }
    }

    /// Returns the measured [`IdWidths`] directory from a [`Self::measuring`] writer.
    pub fn finish_measured_widths(self) -> IdWidths {
        match self.id_widths {
            IdWidthMode::Measure(widths) | IdWidthMode::Emit(widths) => widths,
            IdWidthMode::Fixed => IdWidths::default(),
        }
    }

    /// Enables uniform narrowed ID emission for subsequent writes on this writer.
    #[inline]
    pub fn set_id_widths(&mut self, widths: IdWidths) {
        self.id_widths = IdWidthMode::Emit(widths);
    }

    /// Restores fixed 8-byte little-endian ID emission on this writer.
    #[inline]
    pub fn clear_id_widths(&mut self) {
        self.id_widths = IdWidthMode::Fixed;
    }

    #[inline(always)]
    pub fn has_id_widths(&self) -> bool {
        !matches!(self.id_widths, IdWidthMode::Fixed)
    }

    #[inline(always)]
    fn is_measuring(&self) -> bool {
        matches!(self.id_widths, IdWidthMode::Measure(_))
    }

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
            id_widths: IdWidthMode::Fixed,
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
            id_widths: IdWidthMode::Fixed,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(capacity),
            role: EncodingRole::ClosedPublication,
            closed_types: ClosedTypeSink::default(),
            id_widths: IdWidthMode::Fixed,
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
            id_widths: IdWidthMode::Fixed,
        }
    }

    #[inline]
    pub fn require_integer_width(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        if self.is_measuring() {
            return Ok(());
        }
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
        if !self.is_measuring() {
            self.bytes.extend_from_slice(bytes);
        }
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        if !self.is_measuring() {
            self.bytes.reserve(additional);
        }
    }

    #[inline]
    pub fn reserve_exact(&mut self, additional: usize) {
        if !self.is_measuring() {
            self.bytes.reserve_exact(additional);
        }
    }

    #[inline]
    pub fn append_encoded(&mut self, bytes: &[u8], types: crate::EncodedIntegerTypes) {
        if !self.is_measuring() {
            self.bytes.extend_from_slice(bytes);
            self.closed_types.merge(types);
        }
    }

    #[inline(always)]
    pub fn u8(&mut self, value: u8) {
        if !self.is_measuring() {
            self.bytes.push(value);
        }
    }

    #[inline(always)]
    pub fn u8_and_u32(&mut self, tag: u8, value: u32) {
        if !self.is_measuring() {
            let le = value.to_le_bytes();
            self.bytes
                .extend_from_slice(&[tag, le[0], le[1], le[2], le[3]]);
        }
    }

    #[inline(always)]
    pub fn u8_and_u64(&mut self, tag: u8, value: u64) {
        if !self.is_measuring() {
            let le = value.to_le_bytes();
            self.bytes
                .extend_from_slice(&[tag, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7]]);
        }
    }

    #[inline(always)]
    pub fn u8_and_id(&mut self, tag: u8, id: impl NumericId + 'static) {
        self.u8(tag);
        self.id(id);
    }

    #[inline(always)]
    pub fn u8_and_u128(&mut self, tag: u8, value: u128) {
        if !self.is_measuring() {
            let le = value.to_le_bytes();
            let mut buffer = [0u8; 17];
            buffer[0] = tag;
            buffer[1..17].copy_from_slice(&le);
            self.bytes.extend_from_slice(&buffer);
        }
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
        if self.is_measuring() {
            return 0;
        }
        let offset = self.bytes.len();
        self.bytes.extend_from_slice(&0_u32.to_le_bytes());
        offset
    }

    /// Overwrites a 4-byte slot previously reserved by [`Self::reserve_u32`].
    #[inline(always)]
    pub fn patch_u32(&mut self, offset: usize, value: u32) {
        if !self.is_measuring() {
            self.bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
    }

    #[inline(always)]
    pub fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }

    #[inline(always)]
    pub fn id_in_family(&mut self, family: IdFamily, value: u64) {
        match &mut self.id_widths {
            IdWidthMode::Fixed => self.bytes(&value.to_le_bytes()),
            IdWidthMode::Measure(widths) => widths.observe(family, value),
            IdWidthMode::Emit(widths) => {
                let width = widths.byte_width(family);
                debug_assert!(value.leading_zeros() as usize >= 64 - 8 * width);
                self.bytes.extend_from_slice(&value.to_le_bytes()[..width]);
            }
        }
    }

    #[inline(always)]
    pub fn id(&mut self, id: impl NumericId + 'static) {
        let raw = id.get();
        if let Some(family) = IdFamily::of_id(id) {
            self.id_in_family(family, raw);
        } else {
            self.bytes(&raw.to_le_bytes());
        }
    }

    #[inline(always)]
    pub fn qualification_set(&mut self, value: semantic_vocabulary::ScalarQualificationSetId) {
        self.id_in_family(IdFamily::Qualification, value.get());
    }

    #[inline(always)]
    pub fn optional_zero_id(&mut self, family: IdFamily, value: u64) {
        self.id_in_family(family, value);
    }

    #[inline(always)]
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

    pub fn ids<I: NumericId + 'static>(
        &mut self,
        label: &'static str,
        values: &[I],
    ) -> Result<(), CodecError> {
        let element_width = match self.id_widths {
            IdWidthMode::Emit(widths) => {
                IdFamily::of::<I>().map_or(8, |family| widths.byte_width(family))
            }
            IdWidthMode::Fixed | IdWidthMode::Measure(_) => 8,
        };
        self.reserve(4usize.saturating_add(values.len().saturating_mul(element_width)));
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
    rest: &'bytes [u8], // Unread tail slice of `bytes`; `offset() = bytes.len() - rest.len()`.
    closed_types: crate::EncodedIntegerTypes, // Fixed integer widths observed while decoding.
    track_integer_types: bool, // False for companion decoders that validate widths without building the catalog.
    id_widths: Option<(IdWidths, IdWidths)>, // (declared, observed) when reading narrowed columns.
}

impl<'bytes> Reader<'bytes> {
    #[inline(always)]
    pub fn new(bytes: &'bytes [u8]) -> Self {
        Self {
            bytes,
            rest: bytes,
            closed_types: crate::EncodedIntegerTypes::default(),
            track_integer_types: true,
            id_widths: None,
        }
    }

    #[inline(always)]
    pub fn new_untracked(bytes: &'bytes [u8]) -> Self {
        Self {
            bytes,
            rest: bytes,
            closed_types: crate::EncodedIntegerTypes::default(),
            track_integer_types: false,
            id_widths: None,
        }
    }

    #[inline(always)]
    pub fn has_id_widths(&self) -> bool {
        self.id_widths.is_some()
    }

    #[inline]
    pub fn open_id_widths(&mut self) -> Result<IdWidths, CodecError> {
        let declared = IdWidths::read_directory(self)?;
        self.id_widths = Some((declared, IdWidths::default()));
        Ok(declared)
    }

    #[inline]
    pub fn set_id_widths(&mut self, declared: IdWidths) {
        self.id_widths = Some((declared, IdWidths::default()));
    }

    #[inline]
    pub fn take_id_widths(&mut self) -> Option<(IdWidths, IdWidths)> {
        self.id_widths.take()
    }

    #[inline]
    pub fn finish_id_widths(&mut self) -> Result<(), CodecError> {
        let Some((declared, observed)) = self.id_widths.take() else {
            return Ok(());
        };
        if declared != observed {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(())
    }

    #[inline(always)]
    pub fn read_in_family(&mut self, family: IdFamily) -> Result<u64, CodecError> {
        if let Some((declared, mut observed)) = self.id_widths {
            let value = declared.read_value(self, &mut observed, family)?;
            self.id_widths = Some((declared, observed));
            Ok(value)
        } else {
            self.u64()
        }
    }

    #[inline(always)]
    pub fn id_byte_width<I: 'static>(&self) -> usize {
        if let Some((declared, _)) = self.id_widths
            && let Some(family) = IdFamily::of::<I>()
        {
            declared.byte_width(family)
        } else {
            8
        }
    }

    #[inline(always)]
    pub fn tracks_integer_types(&self) -> bool {
        self.track_integer_types
    }

    #[inline(always)]
    pub fn record_integer_type(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        if self.track_integer_types {
            return self.closed_types.record(integer);
        }
        match integer.width() {
            None | Some(semantic_vocabulary::IntegerWidth::Bits(1..=128)) => Ok(()),
            Some(
                semantic_vocabulary::IntegerWidth::Bits(_)
                | semantic_vocabulary::IntegerWidth::Parameter(_),
            ) => Self::record_integer_type_cold(integer),
        }
    }

    #[cold]
    #[inline(never)]
    fn record_integer_type_cold(
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        semantic_vocabulary::ClosedIntegerType::try_from(integer)
            .map(|_| ())
            .map_err(CodecError::IntegerWidthClosure)
    }

    pub fn finish_integer_types(self) -> crate::EncodedIntegerTypes {
        self.closed_types
    }

    #[inline(always)]
    pub fn offset(&self) -> usize {
        self.bytes.len() - self.rest.len()
    }

    #[inline(always)]
    pub fn remaining(&self) -> usize {
        self.rest.len()
    }

    #[inline(always)]
    pub fn take(&mut self, len: usize) -> Result<&'bytes [u8], CodecError> {
        let Some((head, tail)) = self.rest.split_at_checked(len) else {
            return Err(CodecError::UnexpectedEnd);
        };
        self.rest = tail;
        Ok(head)
    }

    #[inline(always)]
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], CodecError> {
        let Some((head, tail)) = self.rest.split_first_chunk::<N>() else {
            return Err(CodecError::UnexpectedEnd);
        };
        self.rest = tail;
        Ok(*head)
    }

    #[inline(always)]
    pub fn peek_chunk<const N: usize>(&self) -> Option<&'bytes [u8; N]> {
        self.rest.first_chunk::<N>()
    }

    #[inline(always)]
    pub fn remaining_slice(&self) -> &'bytes [u8] {
        self.rest
    }

    #[inline(always)]
    pub fn skip(&mut self, len: usize) {
        self.rest = &self.rest[len..];
    }

    #[inline(always)]
    pub fn u8(&mut self) -> Result<u8, CodecError> {
        let Some((&byte, tail)) = self.rest.split_first() else {
            return Err(CodecError::UnexpectedEnd);
        };
        self.rest = tail;
        Ok(byte)
    }

    #[inline(always)]
    pub fn u16(&mut self) -> Result<u16, CodecError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    #[inline(always)]
    pub fn u32(&mut self) -> Result<u32, CodecError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    #[inline(always)]
    pub fn u64(&mut self) -> Result<u64, CodecError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    #[inline(always)]
    pub fn count(&mut self) -> Result<u32, CodecError> {
        self.u32()
    }

    #[inline(always)]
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

    fn read_counted_strings<T>(
        &mut self,
        label: &'static str,
        mut decode_entry: impl FnMut(&mut Self, &'static str) -> Result<T, CodecError>,
    ) -> Result<Vec<T>, CodecError> {
        let count = bounded_count(self, 4)?;
        if count == 0 {
            return Ok(Vec::new());
        }
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| CodecError::CollectionTooLong(label))?;
        for _ in 0..count {
            values.push(decode_entry(self, label)?);
        }
        Ok(values)
    }

    pub fn strings(&mut self, label: &'static str) -> Result<Vec<String>, CodecError> {
        self.read_counted_strings(label, Self::string)
    }

    pub fn arc_strings(
        &mut self,
        label: &'static str,
    ) -> Result<Vec<std::sync::Arc<str>>, CodecError> {
        self.read_counted_strings(label, Self::arc_str)
    }

    #[inline(always)]
    pub fn consume_zeros<const N: usize>(&mut self) -> bool {
        if let Some((head, tail)) = self.rest.split_first_chunk::<N>()
            && *head == [0u8; N]
        {
            self.rest = tail;
            return true;
        }
        false
    }

    #[inline(always)]
    pub fn id<T: NumericId + 'static>(&mut self, label: &'static str) -> Result<T, CodecError> {
        let raw = if let Some(family) = IdFamily::of::<T>() {
            self.read_in_family(family)?
        } else {
            self.u64()?
        };
        T::new(raw).ok_or(CodecError::ZeroIdentity(label))
    }

    #[inline(always)]
    pub fn qualification_set(
        &mut self,
    ) -> Result<semantic_vocabulary::ScalarQualificationSetId, CodecError> {
        Ok(semantic_vocabulary::ScalarQualificationSetId::new(
            self.read_in_family(IdFamily::Qualification)?,
        ))
    }

    #[inline(always)]
    pub fn optional_zero_id(&mut self, family: IdFamily) -> Result<u64, CodecError> {
        self.read_in_family(family)
    }
}

#[inline(always)]
pub fn encode_optional_id<I: NumericId + 'static>(writer: &mut Writer, id: Option<I>) {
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
#[inline(always)]
pub fn bounded_count(
    reader: &mut Reader<'_>,
    min_element_bytes: usize,
) -> Result<usize, CodecError> {
    debug_assert!(
        min_element_bytes > 0,
        "every encoded element occupies at least one byte"
    );
    let effective_min = if reader.has_id_widths() {
        1
    } else {
        min_element_bytes
    };
    let count = reader.count()?;
    if count == 0 {
        return Ok(0);
    }
    let count = usize::try_from(count).map_err(|_| CodecError::UnexpectedEnd)?;
    match count.checked_mul(effective_min) {
        Some(needed) if needed <= reader.remaining() => Ok(count),
        Some(_) | None => Err(CodecError::UnexpectedEnd),
    }
}

#[inline]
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

#[inline(always)]
pub fn decode_ids<I: NumericId + 'static>(
    reader: &mut Reader<'_>,
    label: &'static str,
) -> Result<Vec<I>, CodecError> {
    let width = reader.id_byte_width::<I>();
    let count = bounded_count(reader, width)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    if !reader.has_id_widths() {
        let raw_bytes = reader.take(count * 8)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| CodecError::CollectionTooLong(label))?;
        for chunk in raw_bytes.as_chunks::<8>().0 {
            let raw = u64::from_le_bytes(*chunk);
            values.push(I::new(raw).ok_or(CodecError::ZeroIdentity(label))?);
        }
        return Ok(values);
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong(label))?;
    for _ in 0..count {
        values.push(reader.id(label)?);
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

#[inline]
pub fn decode_bytes(reader: &mut Reader<'_>) -> Result<Vec<u8>, CodecError> {
    let len = bounded_count(reader, 1)?;
    if len == 0 {
        return Ok(Vec::new());
    }
    Ok(reader.take(len)?.to_vec())
}

#[inline(always)]
pub fn decode_optional_id<I: NumericId + 'static>(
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
