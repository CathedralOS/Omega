// Self-contained pure-Rust lossless binary codec and fast LZ4-style block
// compressor for cold `MachineTables` columns (`places`, `roots`,
// `crash_summaries`, `omission_scope_exits`, `restated_ensures`,
// `cpu_obligations`) held across optimization and Pass 2.
//
// Scope boundary: this module owns serialization, block compression, and
// fail-closed decoding of cold checking tables only; it carries no proof
// judgment or optimization semantics.

use arena::{IdTable, NumericId};
use language_core::cpu_features::{CpuFeature, CpuFeaturePolicy};
use semantic_vocabulary::{
    BlockId, CrashCause, MachineId, OperationId, PlaceId, Proposition, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard};

use super::bindings::Segment;
use super::{CheckingRows, CrashSummaryTable, ExactPlaceId, MachineTables, PlaceRows};

const STREAM_MODE_RAW: u8 = 0;
const STREAM_MODE_LZ: u8 = 1;
const MAX_DECOMPRESSED_BYTES: usize = 128 * 1024 * 1024;
const MAX_SECTION_ELEMENTS: usize = 4 * 1024 * 1024;
const LZ_HASH_BITS: u32 = 12;
const LZ_HASH_SIZE: usize = 1 << LZ_HASH_BITS;
const LZ_MIN_MATCH: usize = 4;
const LZ_MAX_OFFSET: usize = u16::MAX as usize;
const LZ_LAST_LITERALS: usize = 5;
const LZ_MIN_INPUT_FOR_MATCH: usize = 12;

const SECTION_PLACES: u8 = 1 << 0;
const SECTION_ROOTS: u8 = 1 << 1;
const SECTION_CRASH_SUMMARIES: u8 = 1 << 2;
const SECTION_OMISSION_EXITS: u8 = 1 << 3;
const SECTION_RESTATED_ENSURES: u8 = 1 << 4;
const SECTION_CPU_OBLIGATIONS: u8 = 1 << 5;
const KNOWN_SECTION_MASK: u8 = SECTION_PLACES
    | SECTION_ROOTS
    | SECTION_CRASH_SUMMARIES
    | SECTION_OMISSION_EXITS
    | SECTION_RESTATED_ENSURES
    | SECTION_CPU_OBLIGATIONS;

/// Decode failure from a corrupt, truncated, or structurally invalid
/// [`ColdMachineTablesBlob`]. Callers fail closed on every variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ColdCodecError {
    Truncated,
    InvalidMode,
    InvalidVarint,
    InvalidTag,
    InvalidIdentity,
    SizeLimitExceeded,
    InvalidBackReference,
    LengthMismatch,
    TrailingBytes,
    CorruptPlaceGraph,
    CorruptRecord,
}

impl std::fmt::Display for ColdCodecError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let message = match self {
            Self::Truncated => "cold machine tables blob ended unexpectedly",
            Self::InvalidMode => "cold machine tables blob had an unknown compression mode",
            Self::InvalidVarint => "cold machine tables blob had an invalid varint",
            Self::InvalidTag => "cold machine tables blob had an unknown variant tag",
            Self::InvalidIdentity => "cold machine tables blob had a zero or out-of-range identity",
            Self::SizeLimitExceeded => "cold machine tables blob exceeded its decode size limit",
            Self::InvalidBackReference => {
                "cold machine tables blob had an invalid LZ back-reference"
            }
            Self::LengthMismatch => "cold machine tables blob decoded length did not match header",
            Self::TrailingBytes => "cold machine tables blob had unexpected trailing bytes",
            Self::CorruptPlaceGraph => "cold machine tables blob had an invalid place graph",
            Self::CorruptRecord => "cold machine tables blob had an invalid embedded record",
        };
        formatter.write_str(message)
    }
}

impl std::error::Error for ColdCodecError {}

/// Compressed cold `MachineTables` columns held across optimization until
/// Pass 2 selectively restores only rechecked machines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColdMachineTablesBlob {
    bytes: Box<[u8]>,
}

const _: () = assert!(std::mem::size_of::<Option<ColdMachineTablesBlob>>() == 16);

impl ColdMachineTablesBlob {
    /// Compressed payload length in bytes.
    #[inline]
    pub fn compressed_len(&self) -> usize {
        self.bytes.len()
    }

    /// Re-allocates the compressed slice on the calling thread (coordinator) so
    /// worker thread-local allocator arenas can release pages after each wave.
    pub fn rehome_on_coordinator(&mut self) {
        if !self.bytes.is_empty() {
            self.bytes = self.bytes.to_vec().into_boxed_slice();
        }
    }

    #[cfg(test)]
    pub(super) fn from_raw_bytes_for_test(bytes: Vec<u8>) -> Self {
        Self {
            bytes: bytes.into_boxed_slice(),
        }
    }

    #[cfg(test)]
    pub(super) fn as_bytes_for_test(&self) -> &[u8] {
        &self.bytes
    }
}

pub(super) struct ColdWriter {
    bytes: Vec<u8>,
}

impl ColdWriter {
    fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    #[inline]
    pub(super) fn write_u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    #[inline]
    pub(super) fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    pub(super) fn write_u64(&mut self, mut value: u64) {
        while value >= 0x80 {
            self.bytes.push((value as u8 & 0x7F) | 0x80);
            value >>= 7;
        }
        self.bytes.push(value as u8);
    }

    pub(super) fn write_bytes(&mut self, slice: &[u8]) {
        let byte_len = u32::try_from(slice.len()).expect("cold table slice fits in u32");
        self.write_u32(byte_len);
        self.bytes.extend_from_slice(slice);
    }

    pub(super) fn write_segment(&mut self, segment: Segment) {
        match segment {
            Segment::Field(field) => {
                self.write_u8(0);
                self.write_u64(field.get());
            }
            Segment::Case(case_id) => {
                self.write_u8(1);
                self.write_u64(case_id.get());
            }
            Segment::FixedIndex(index) => {
                self.write_u8(2);
                self.write_u64(index);
            }
            Segment::FixedRange { start, end } => {
                self.write_u8(3);
                self.write_u64(start);
                self.write_u64(end);
            }
            Segment::RuntimeIndex { selector } => {
                self.write_u8(4);
                self.write_u64(selector.get());
            }
            Segment::Extent => self.write_u8(5),
            Segment::RepresentationView {
                structural_type,
                stored_scalar,
            } => {
                self.write_u8(6);
                self.write_u64(structural_type.get());
                match stored_scalar {
                    None => self.write_u8(0),
                    Some(scalar) => {
                        self.write_u8(1);
                        let encoded = record_storage::encode(
                            &scalar,
                            record_storage::RecordLimits::default(),
                        )
                        .expect("scalar type encodes cleanly");
                        self.write_bytes(&encoded);
                    }
                }
            }
            Segment::Referent => self.write_u8(7),
            Segment::AnyElement => self.write_u8(8),
            Segment::UnknownContents => self.write_u8(9),
        }
    }
}

pub(super) struct ColdReader<'input> {
    bytes: &'input [u8],
    position: usize,
}

impl<'input> ColdReader<'input> {
    fn new(bytes: &'input [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    #[inline]
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.position)
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.position == self.bytes.len()
    }

    #[inline]
    pub(super) fn read_u8(&mut self) -> Result<u8, ColdCodecError> {
        let byte = *self
            .bytes
            .get(self.position)
            .ok_or(ColdCodecError::Truncated)?;
        self.position += 1;
        Ok(byte)
    }

    #[inline]
    pub(super) fn read_u16_le(&mut self) -> Result<u16, ColdCodecError> {
        let slice = self.read_exact(2)?;
        Ok(u16::from_le_bytes([slice[0], slice[1]]))
    }

    #[inline]
    pub(super) fn read_exact(&mut self, count: usize) -> Result<&'input [u8], ColdCodecError> {
        let end = self
            .position
            .checked_add(count)
            .ok_or(ColdCodecError::Truncated)?;
        let slice = self
            .bytes
            .get(self.position..end)
            .ok_or(ColdCodecError::Truncated)?;
        self.position = end;
        Ok(slice)
    }

    #[inline]
    pub(super) fn read_u64(&mut self) -> Result<u64, ColdCodecError> {
        let mut result = 0u64;
        let mut shift = 0u32;
        for byte_index in 0..10 {
            let byte = self.read_u8()?;
            if byte_index == 9 && byte > 1 {
                return Err(ColdCodecError::InvalidVarint);
            }
            result |= u64::from(byte & 0x7F) << shift;
            if (byte & 0x80) == 0 {
                return Ok(result);
            }
            shift += 7;
        }
        Err(ColdCodecError::InvalidVarint)
    }

    #[inline]
    pub(super) fn read_u32(&mut self) -> Result<u32, ColdCodecError> {
        let value = self.read_u64()?;
        u32::try_from(value).map_err(|_| ColdCodecError::InvalidVarint)
    }

    #[inline]
    pub(super) fn read_count(&mut self) -> Result<usize, ColdCodecError> {
        let count =
            usize::try_from(self.read_u32()?).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
        if count > MAX_SECTION_ELEMENTS {
            return Err(ColdCodecError::SizeLimitExceeded);
        }
        Ok(count)
    }

    pub(super) fn read_bytes(&mut self) -> Result<&'input [u8], ColdCodecError> {
        let length =
            usize::try_from(self.read_u32()?).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
        if length > MAX_DECOMPRESSED_BYTES {
            return Err(ColdCodecError::SizeLimitExceeded);
        }
        self.read_exact(length)
    }

    #[inline]
    pub(super) fn read_id<Id: NumericId>(&mut self) -> Result<Id, ColdCodecError> {
        let raw = self.read_u64()?;
        Id::new(raw).ok_or(ColdCodecError::InvalidIdentity)
    }

    pub(super) fn read_segment(&mut self) -> Result<Segment, ColdCodecError> {
        match self.read_u8()? {
            0 => Ok(Segment::Field(self.read_id::<StructuralFieldId>()?)),
            1 => Ok(Segment::Case(self.read_id::<StructuralCaseId>()?)),
            2 => Ok(Segment::FixedIndex(self.read_u64()?)),
            3 => {
                let start = self.read_u64()?;
                let end = self.read_u64()?;
                Ok(Segment::FixedRange { start, end })
            }
            4 => Ok(Segment::RuntimeIndex {
                selector: self.read_id::<ValueId>()?,
            }),
            5 => Ok(Segment::Extent),
            6 => {
                let structural_type = self.read_id::<StructuralTypeId>()?;
                let stored_scalar = match self.read_u8()? {
                    0 => None,
                    1 => {
                        let encoded = self.read_bytes()?;
                        let scalar: ScalarType = record_storage::decode(
                            encoded,
                            record_storage::RecordLimits::default(),
                        )
                        .map_err(|_| ColdCodecError::CorruptRecord)?;
                        Some(scalar)
                    }
                    _ => return Err(ColdCodecError::InvalidTag),
                };
                Ok(Segment::RepresentationView {
                    structural_type,
                    stored_scalar,
                })
            }
            7 => Ok(Segment::Referent),
            8 => Ok(Segment::AnyElement),
            9 => Ok(Segment::UnknownContents),
            _ => Err(ColdCodecError::InvalidTag),
        }
    }
}

#[inline]
fn hash_four_bytes(input: &[u8], position: usize) -> usize {
    let word = u32::from_le_bytes([
        input[position],
        input[position + 1],
        input[position + 2],
        input[position + 3],
    ]);
    (word.wrapping_mul(2_654_435_761) >> (32 - LZ_HASH_BITS)) as usize
}

#[inline]
fn write_extra_length(output: &mut Vec<u8>, mut extra: usize) {
    while extra >= 255 {
        output.push(255);
        extra -= 255;
    }
    output.push(extra as u8);
}

#[inline]
fn write_header(output: &mut Vec<u8>, mode: u8, uncompressed_len: usize) {
    output.push(mode);
    let mut length = u64::try_from(uncompressed_len).expect("cold blob fits in u64");
    while length >= 0x80 {
        output.push((length as u8 & 0x7F) | 0x80);
        length >>= 7;
    }
    output.push(length as u8);
}

/// Fast pure-Rust LZ4-style block compressor. Falls back to raw storage
/// (`STREAM_MODE_RAW`) whenever the block is incompressible so output never
/// expands past the small frame header.
pub(super) fn lz_compress(input: &[u8]) -> Box<[u8]> {
    if input.len() < LZ_MIN_INPUT_FOR_MATCH {
        let mut raw = Vec::with_capacity(input.len() + 6);
        write_header(&mut raw, STREAM_MODE_RAW, input.len());
        raw.extend_from_slice(input);
        return raw.into_boxed_slice();
    }

    let mut compressed = Vec::with_capacity(input.len().min(4096) + 16);
    write_header(&mut compressed, STREAM_MODE_LZ, input.len());

    let mut hash_table = [u32::MAX; LZ_HASH_SIZE];
    let match_limit = input.len() - LZ_LAST_LITERALS;
    let hash_limit = input.len() - LZ_MIN_MATCH - LZ_LAST_LITERALS;
    let mut anchor = 0usize;
    let mut cursor = 0usize;

    while cursor <= hash_limit {
        let mut candidate = u32::MAX;
        let mut match_pos = cursor;
        let mut search_pos = cursor;
        let mut step = 1usize;
        let mut search_step_counter = 1usize << 6;

        loop {
            if search_pos > hash_limit {
                break;
            }
            let bucket = hash_four_bytes(input, search_pos);
            let prior = hash_table[bucket];
            hash_table[bucket] = search_pos as u32;
            if prior != u32::MAX {
                let prior_index = prior as usize;
                let distance = search_pos - prior_index;
                if (1..=LZ_MAX_OFFSET).contains(&distance)
                    && input[prior_index..prior_index + 4] == input[search_pos..search_pos + 4]
                {
                    candidate = prior;
                    match_pos = search_pos;
                    break;
                }
            }
            search_pos += step;
            search_step_counter += 1;
            step = search_step_counter >> 6;
        }

        if candidate == u32::MAX {
            break;
        }

        let candidate_index = candidate as usize;
        let offset = match_pos - candidate_index;
        let mut match_length = LZ_MIN_MATCH;
        while match_pos + match_length + 8 <= match_limit
            && input[candidate_index + match_length..candidate_index + match_length + 8]
                == input[match_pos + match_length..match_pos + match_length + 8]
        {
            match_length += 8;
        }
        while match_pos + match_length < match_limit
            && input[candidate_index + match_length] == input[match_pos + match_length]
        {
            match_length += 1;
        }

        let literal_length = match_pos - anchor;
        let literal_nibble = literal_length.min(15) as u8;
        let match_extra = match_length - LZ_MIN_MATCH;
        let match_nibble = match_extra.min(15) as u8;
        compressed.push((literal_nibble << 4) | match_nibble);
        if literal_length >= 15 {
            write_extra_length(&mut compressed, literal_length - 15);
        }
        compressed.extend_from_slice(&input[anchor..match_pos]);
        compressed.extend_from_slice(&(offset as u16).to_le_bytes());
        if match_extra >= 15 {
            write_extra_length(&mut compressed, match_extra - 15);
        }

        cursor = match_pos + match_length;
        anchor = cursor;
        if cursor <= hash_limit {
            let previous = cursor - 2;
            let bucket = hash_four_bytes(input, previous);
            hash_table[bucket] = previous as u32;
        }
        if compressed.len() >= input.len() {
            let mut raw = Vec::with_capacity(input.len() + 6);
            write_header(&mut raw, STREAM_MODE_RAW, input.len());
            raw.extend_from_slice(input);
            return raw.into_boxed_slice();
        }
    }

    let trailing_literals = input.len() - anchor;
    let trailing_nibble = trailing_literals.min(15) as u8;
    compressed.push(trailing_nibble << 4);
    if trailing_literals >= 15 {
        write_extra_length(&mut compressed, trailing_literals - 15);
    }
    compressed.extend_from_slice(&input[anchor..]);

    if compressed.len() >= input.len() + 5 {
        let mut raw = Vec::with_capacity(input.len() + 6);
        write_header(&mut raw, STREAM_MODE_RAW, input.len());
        raw.extend_from_slice(input);
        return raw.into_boxed_slice();
    }
    compressed.into_boxed_slice()
}

/// Fail-closed pure-Rust block decompressor paired with [`lz_compress`].
pub(super) fn lz_decompress(encoded: &[u8]) -> Result<Vec<u8>, ColdCodecError> {
    let mut reader = ColdReader::new(encoded);
    let mode = reader.read_u8()?;
    let expected_len =
        usize::try_from(reader.read_u32()?).map_err(|_| ColdCodecError::SizeLimitExceeded)?;
    if expected_len > MAX_DECOMPRESSED_BYTES {
        return Err(ColdCodecError::SizeLimitExceeded);
    }

    match mode {
        STREAM_MODE_RAW => {
            if reader.remaining() != expected_len {
                return Err(ColdCodecError::LengthMismatch);
            }
            let payload = reader.read_exact(expected_len)?;
            Ok(payload.to_vec())
        }
        STREAM_MODE_LZ => {
            let initial_capacity = expected_len.min(64 * 1024);
            let mut output = Vec::with_capacity(initial_capacity);
            while !reader.is_empty() {
                let token = reader.read_u8()?;
                let mut literal_length = usize::from(token >> 4);
                if literal_length == 15 {
                    loop {
                        let extra = reader.read_u8()?;
                        literal_length = literal_length
                            .checked_add(usize::from(extra))
                            .ok_or(ColdCodecError::SizeLimitExceeded)?;
                        if literal_length > expected_len.saturating_sub(output.len()) {
                            return Err(ColdCodecError::LengthMismatch);
                        }
                        if extra != 255 {
                            break;
                        }
                    }
                }
                if literal_length > expected_len.saturating_sub(output.len()) {
                    return Err(ColdCodecError::LengthMismatch);
                }
                let literals = reader.read_exact(literal_length)?;
                output.extend_from_slice(literals);
                if reader.is_empty() {
                    break;
                }

                let offset = usize::from(reader.read_u16_le()?);
                if offset == 0 || offset > output.len() {
                    return Err(ColdCodecError::InvalidBackReference);
                }

                let mut match_length = LZ_MIN_MATCH + usize::from(token & 0x0F);
                if (token & 0x0F) == 15 {
                    loop {
                        let extra = reader.read_u8()?;
                        match_length = match_length
                            .checked_add(usize::from(extra))
                            .ok_or(ColdCodecError::SizeLimitExceeded)?;
                        if match_length > expected_len.saturating_sub(output.len()) {
                            return Err(ColdCodecError::LengthMismatch);
                        }
                        if extra != 255 {
                            break;
                        }
                    }
                }
                if match_length > expected_len.saturating_sub(output.len()) {
                    return Err(ColdCodecError::LengthMismatch);
                }

                let copy_start = output.len() - offset;
                if offset >= match_length {
                    output.extend_from_within(copy_start..copy_start + match_length);
                } else {
                    output.reserve(match_length);
                    for step in 0..match_length {
                        let byte = output[copy_start + step];
                        output.push(byte);
                    }
                }
            }
            if output.len() != expected_len {
                return Err(ColdCodecError::LengthMismatch);
            }
            Ok(output)
        }
        _ => Err(ColdCodecError::InvalidMode),
    }
}

fn encode_roots(writer: &mut ColdWriter, roots: &CheckingRows<PlaceId, ExactPlaceId>) {
    writer.write_u64(roots.first_raw());
    let count = u32::try_from(roots.len()).expect("roots table fits in u32");
    writer.write_u32(count);
    for exact in roots.values() {
        writer.write_u64(exact.get());
    }
}

fn decode_roots(
    reader: &mut ColdReader<'_>,
) -> Result<CheckingRows<PlaceId, ExactPlaceId>, ColdCodecError> {
    let first_raw = reader.read_u64()?;
    let count = reader.read_count()?;
    if count == 0 {
        return Ok(CheckingRows::default());
    }
    if first_raw == 0 {
        return Err(ColdCodecError::InvalidIdentity);
    }
    let mut rows = Vec::with_capacity(count.min(reader.remaining()));
    for offset in 0..count {
        let raw_id = first_raw
            .checked_add(offset as u64)
            .ok_or(ColdCodecError::InvalidIdentity)?;
        let root_id = PlaceId::new(raw_id).ok_or(ColdCodecError::InvalidIdentity)?;
        let exact = reader.read_id::<ExactPlaceId>()?;
        rows.push((root_id, exact));
    }
    let table = IdTable::from_rows(rows).map_err(|_| ColdCodecError::InvalidIdentity)?;
    Ok(CheckingRows::from(table))
}

fn encode_crash_summaries(writer: &mut ColdWriter, summaries: &CrashSummaryTable) {
    let entries = summaries.entries();
    let entry_count = u32::try_from(entries.len()).expect("crash summary count fits in u32");
    writer.write_u32(entry_count);
    for (machine_id, routes) in entries {
        writer.write_u64(machine_id.get());
        let route_count = u32::try_from(routes.len()).expect("crash route count fits in u32");
        writer.write_u32(route_count);
        for bucket in routes {
            let cause_tag = match bucket.cause {
                CrashCause::Trap => 0u8,
                CrashCause::Abort => 1u8,
            };
            writer.write_u8(cause_tag);
            let alternative_count =
                u32::try_from(bucket.alternatives.len()).expect("crash guards fit in u32");
            writer.write_u32(alternative_count);
            for guard in &bucket.alternatives {
                match guard {
                    CrashRouteGuard::Truth => writer.write_u8(0),
                    CrashRouteGuard::Predicate(predicate) => {
                        writer.write_u8(1);
                        let encoded = record_storage::encode(
                            predicate.proposition(),
                            record_storage::RecordLimits::default(),
                        )
                        .expect("crash route proposition encodes cleanly");
                        writer.write_bytes(&encoded);
                    }
                }
            }
        }
    }
}

fn decode_crash_summaries(
    reader: &mut ColdReader<'_>,
) -> Result<CrashSummaryTable, ColdCodecError> {
    let entry_count = reader.read_count()?;
    let mut table = CrashSummaryTable::default();
    for _ in 0..entry_count {
        let machine_id = reader.read_id::<MachineId>()?;
        let route_count = reader.read_count()?;
        let mut routes = Vec::with_capacity(route_count.min(reader.remaining()));
        for _ in 0..route_count {
            let cause = match reader.read_u8()? {
                0 => CrashCause::Trap,
                1 => CrashCause::Abort,
                _ => return Err(ColdCodecError::InvalidTag),
            };
            let alternative_count = reader.read_count()?;
            let mut alternatives = Vec::with_capacity(alternative_count.min(reader.remaining()));
            for _ in 0..alternative_count {
                let guard = match reader.read_u8()? {
                    0 => CrashRouteGuard::Truth,
                    1 => {
                        let encoded = read_proposition(reader)?;
                        CrashRouteGuard::Predicate(CrashPredicateTerm::new(encoded))
                    }
                    _ => return Err(ColdCodecError::InvalidTag),
                };
                alternatives.push(guard);
            }
            routes.push(CrashRouteBucket {
                cause,
                alternatives,
            });
        }
        table.upsert(machine_id, routes);
    }
    Ok(table)
}

fn read_proposition(reader: &mut ColdReader<'_>) -> Result<Proposition, ColdCodecError> {
    let encoded = reader.read_bytes()?;
    record_storage::decode(encoded, record_storage::RecordLimits::default())
        .map_err(|_| ColdCodecError::CorruptRecord)
}

/// Compresses and clears the cold `MachineTables` columns (`places`, `roots`,
/// `crash_summaries`, `omission_scope_exits`, `restated_ensures`,
/// `cpu_obligations`) that optimization and Pass-2 pure reuse never read.
/// Returns `None` when every cold column is already empty.
pub(super) fn extract_cold_tables(tables: &mut MachineTables) -> Option<ColdMachineTablesBlob> {
    let mut section_mask = 0u8;
    if !tables.places.is_empty() {
        section_mask |= SECTION_PLACES;
    }
    if !tables.roots.is_empty() {
        section_mask |= SECTION_ROOTS;
    }
    if !tables.crash_summaries.is_empty() {
        section_mask |= SECTION_CRASH_SUMMARIES;
    }
    if !tables.omission_scope_exits.is_empty() {
        section_mask |= SECTION_OMISSION_EXITS;
    }
    if !tables.restated_ensures.is_empty() {
        section_mask |= SECTION_RESTATED_ENSURES;
    }
    if !tables.cpu_obligations.is_empty() {
        section_mask |= SECTION_CPU_OBLIGATIONS;
    }
    if section_mask == 0 {
        return None;
    }

    let mut writer = ColdWriter::new();
    writer.write_u8(section_mask);

    if (section_mask & SECTION_PLACES) != 0 {
        tables.places.encode_cold(&mut writer);
    }
    if (section_mask & SECTION_ROOTS) != 0 {
        encode_roots(&mut writer, &tables.roots);
    }
    if (section_mask & SECTION_CRASH_SUMMARIES) != 0 {
        encode_crash_summaries(&mut writer, &tables.crash_summaries);
    }
    if (section_mask & SECTION_OMISSION_EXITS) != 0 {
        let count = u32::try_from(tables.omission_scope_exits.len())
            .expect("omission scope exits fit in u32");
        writer.write_u32(count);
        for &(block_id, place_id) in &tables.omission_scope_exits {
            writer.write_u64(block_id.get());
            writer.write_u64(place_id.get());
        }
    }
    if (section_mask & SECTION_RESTATED_ENSURES) != 0 {
        let count =
            u32::try_from(tables.restated_ensures.len()).expect("restated ensures fit in u32");
        writer.write_u32(count);
        for &(written_index, unfolded_index) in &tables.restated_ensures {
            writer.write_u32(written_index);
            writer.write_u32(unfolded_index);
        }
    }
    if (section_mask & SECTION_CPU_OBLIGATIONS) != 0 {
        let count =
            u32::try_from(tables.cpu_obligations.len()).expect("cpu obligations fit in u32");
        writer.write_u32(count);
        for &(operation_id, feature, policy) in &tables.cpu_obligations {
            writer.write_u64(operation_id.get());
            let (architecture_tag, feature_tag) = feature.tags();
            writer.write_u8(architecture_tag);
            writer.write_u8(feature_tag);
            let policy_tag = match policy {
                CpuFeaturePolicy::Runtime => 0u8,
                CpuFeaturePolicy::Guaranteed => 1u8,
                CpuFeaturePolicy::Disabled => 2u8,
            };
            writer.write_u8(policy_tag);
        }
    }

    tables.places = PlaceRows::default();
    tables.roots = CheckingRows::default();
    tables.crash_summaries = CrashSummaryTable::default();
    tables.omission_scope_exits = Vec::new();
    tables.restated_ensures = Vec::new();
    tables.cpu_obligations = Vec::new();

    Some(ColdMachineTablesBlob {
        bytes: lz_compress(&writer.bytes),
    })
}

/// Restores the cold `MachineTables` columns from a compressed
/// [`ColdMachineTablesBlob`], failing closed on any decode or structural error
/// without mutating `tables` partially.
pub(super) fn restore_cold_tables(
    tables: &mut MachineTables,
    blob: &ColdMachineTablesBlob,
) -> Result<(), ColdCodecError> {
    let raw = lz_decompress(&blob.bytes)?;
    let mut reader = ColdReader::new(&raw);
    let section_mask = reader.read_u8()?;
    if (section_mask & !KNOWN_SECTION_MASK) != 0 {
        return Err(ColdCodecError::InvalidTag);
    }

    let places = if (section_mask & SECTION_PLACES) != 0 {
        PlaceRows::decode_cold(&mut reader)?
    } else {
        PlaceRows::default()
    };
    let roots = if (section_mask & SECTION_ROOTS) != 0 {
        decode_roots(&mut reader)?
    } else {
        CheckingRows::default()
    };
    let crash_summaries = if (section_mask & SECTION_CRASH_SUMMARIES) != 0 {
        decode_crash_summaries(&mut reader)?
    } else {
        CrashSummaryTable::default()
    };
    let omission_scope_exits = if (section_mask & SECTION_OMISSION_EXITS) != 0 {
        let count = reader.read_count()?;
        let mut rows = Vec::with_capacity(count.min(reader.remaining()));
        for _ in 0..count {
            let block_id = reader.read_id::<BlockId>()?;
            let place_id = reader.read_id::<PlaceId>()?;
            rows.push((block_id, place_id));
        }
        rows
    } else {
        Vec::new()
    };
    let restated_ensures = if (section_mask & SECTION_RESTATED_ENSURES) != 0 {
        let count = reader.read_count()?;
        let mut rows = Vec::with_capacity(count.min(reader.remaining()));
        for _ in 0..count {
            let written_index = reader.read_u32()?;
            let unfolded_index = reader.read_u32()?;
            rows.push((written_index, unfolded_index));
        }
        rows
    } else {
        Vec::new()
    };
    let cpu_obligations = if (section_mask & SECTION_CPU_OBLIGATIONS) != 0 {
        let count = reader.read_count()?;
        let mut rows = Vec::with_capacity(count.min(reader.remaining()));
        for _ in 0..count {
            let operation_id = reader.read_id::<OperationId>()?;
            let architecture_tag = reader.read_u8()?;
            let feature_tag = reader.read_u8()?;
            let feature = CpuFeature::from_tags(architecture_tag, feature_tag)
                .ok_or(ColdCodecError::InvalidTag)?;
            let policy = match reader.read_u8()? {
                0 => CpuFeaturePolicy::Runtime,
                1 => CpuFeaturePolicy::Guaranteed,
                2 => CpuFeaturePolicy::Disabled,
                _ => return Err(ColdCodecError::InvalidTag),
            };
            rows.push((operation_id, feature, policy));
        }
        rows
    } else {
        Vec::new()
    };

    if !reader.is_empty() {
        return Err(ColdCodecError::TrailingBytes);
    }

    tables.places = places;
    tables.roots = roots;
    tables.crash_summaries = crash_summaries;
    tables.omission_scope_exits = omission_scope_exits;
    tables.restated_ensures = restated_ensures;
    tables.cpu_obligations = cpu_obligations;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::{Children, PlaceOrigin, PlaceRow, intern_projection};
    use crate::edges::{Destination, Disposition, EdgeRow, Fate};
    use language_core::cpu_features::X86TargetFeature;
    use semantic_vocabulary::BooleanWidth;
    use semantic_vocabulary::ObligationId;
    use std::hash::BuildHasher;
    use terminal_psi::SlabRange;

    fn sample_machine_tables() -> MachineTables {
        let mut tables = MachineTables::default();
        let machine_id = MachineId::new(1).unwrap();
        let root_place_one = PlaceId::new(1).unwrap();
        let root_place_two = PlaceId::new(2).unwrap();
        let root_exact_one = tables.places.push(PlaceRow {
            origin: PlaceOrigin::Root(root_place_one),
            children: Children::Empty,
        });
        let root_exact_two = tables.places.push(PlaceRow {
            origin: PlaceOrigin::Root(root_place_two),
            children: Children::Empty,
        });
        let field_a = StructuralFieldId::new(1).unwrap();
        let field_b = StructuralFieldId::new(2).unwrap();
        let case_one = StructuralCaseId::new(3).unwrap();
        let type_one = StructuralTypeId::new(7).unwrap();
        let selector_one = ValueId::new(5).unwrap();

        let projected_a = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_one,
            Segment::Field(field_a),
        )
        .unwrap();
        let projected_case = intern_projection(
            machine_id,
            &mut tables.places,
            projected_a,
            Segment::Case(case_one),
        )
        .unwrap();
        for index in 0..32u64 {
            let element = intern_projection(
                machine_id,
                &mut tables.places,
                projected_case,
                Segment::FixedIndex(index),
            )
            .unwrap();
            let _ = intern_projection(
                machine_id,
                &mut tables.places,
                element,
                Segment::Field(field_b),
            )
            .unwrap();
        }
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::FixedRange { start: 2, end: 8 },
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::RuntimeIndex {
                selector: selector_one,
            },
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::Extent,
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::RepresentationView {
                structural_type: type_one,
                stored_scalar: Some(ScalarType::BooleanBits(BooleanWidth::BYTE)),
            },
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::Referent,
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::AnyElement,
        )
        .unwrap();
        let _ = intern_projection(
            machine_id,
            &mut tables.places,
            root_exact_two,
            Segment::UnknownContents,
        )
        .unwrap();
        tables.places.compact();

        tables.roots.push(root_exact_one);
        tables.roots.push(root_exact_two);

        for block_raw in 1..=24u64 {
            let source = BlockId::new(block_raw).unwrap();
            let destination = match block_raw % 3 {
                0 => Destination::Return,
                1 => Destination::Block(BlockId::new(block_raw + 1).unwrap()),
                _ => Destination::NoNormal,
            };
            let dispositions = SlabRange::from(vec![
                Disposition {
                    obligation: ObligationId::new(block_raw).unwrap(),
                    fate: Fate::Continues {
                        home: root_exact_one,
                    },
                },
                Disposition {
                    obligation: ObligationId::new(block_raw + 100).unwrap(),
                    fate: match block_raw % 4 {
                        0 => Fate::Consumed,
                        1 => Fate::CleanedUp,
                        2 => Fate::Discarded,
                        _ => Fate::Abandoned,
                    },
                },
            ]);
            tables.edges.push(EdgeRow {
                source,
                destination,
                dispositions,
            });
        }

        tables.crash_summaries.upsert(
            MachineId::new(4).unwrap(),
            vec![
                CrashRouteBucket {
                    cause: CrashCause::Trap,
                    alternatives: vec![
                        CrashRouteGuard::Truth,
                        CrashRouteGuard::Predicate(CrashPredicateTerm::new(Proposition::Falsehood)),
                    ],
                },
                CrashRouteBucket {
                    cause: CrashCause::Abort,
                    alternatives: vec![CrashRouteGuard::Truth],
                },
            ],
        );
        tables.omission_scope_exits = vec![
            (BlockId::new(2).unwrap(), root_place_one),
            (BlockId::new(9).unwrap(), root_place_two),
        ];
        tables.restated_ensures = vec![(0, 3), (1, 4)];
        tables.cpu_obligations = vec![
            (
                OperationId::new(10).unwrap(),
                CpuFeature::X86_64(X86TargetFeature::Avx2),
                CpuFeaturePolicy::Runtime,
            ),
            (
                OperationId::new(11).unwrap(),
                CpuFeature::X86_64(X86TargetFeature::Sse2),
                CpuFeaturePolicy::Guaranteed,
            ),
        ];
        tables
    }

    #[test]
    fn cold_tables_codec_round_trips_losslessly_and_compresses() {
        let original = sample_machine_tables();
        let mut working = original.clone();
        let blob = working
            .extract_cold_tables()
            .expect("non-empty cold tables compress");

        assert!(working.places.is_empty());
        assert!(working.roots.is_empty());
        // `edges` stays live so optimization's `Graph::new` can inspect CFG dominance.
        assert_eq!(working.edges.as_slice(), original.edges.as_slice());
        assert!(working.crash_summaries.is_empty());
        assert!(working.omission_scope_exits.is_empty());
        assert!(working.restated_ensures.is_empty());
        assert!(working.cpu_obligations.is_empty());

        assert!(
            blob.compressed_len() > 0 && blob.compressed_len() < 1500,
            "expected compact compressed blob, got {} bytes",
            blob.compressed_len()
        );

        let mut rehomed = blob.clone();
        rehomed.rehome_on_coordinator();
        assert_eq!(rehomed, blob);

        working
            .restore_cold_tables(&rehomed)
            .expect("restoring cold tables succeeds");

        let hasher = arena::BuildIndexHasher;
        assert_eq!(working.places, original.places);
        assert_eq!(
            hasher.hash_one(&working.places),
            hasher.hash_one(&original.places)
        );
        assert_eq!(working.roots.as_slice(), original.roots.as_slice());
        assert_eq!(working.roots.first_raw(), original.roots.first_raw());
        assert_eq!(working.edges.as_slice(), original.edges.as_slice());
        assert_eq!(working.edges.first_raw(), original.edges.first_raw());
        assert_eq!(
            hasher.hash_one(&working.crash_summaries),
            hasher.hash_one(&original.crash_summaries)
        );
        assert_eq!(
            working.crash_summaries.entries(),
            original.crash_summaries.entries()
        );
        assert_eq!(working.omission_scope_exits, original.omission_scope_exits);
        assert_eq!(working.restated_ensures, original.restated_ensures);
        assert_eq!(working.cpu_obligations, original.cpu_obligations);
    }

    #[test]
    fn empty_cold_tables_produce_no_blob() {
        let mut empty = MachineTables::default();
        assert!(empty.extract_cold_tables().is_none());
    }

    #[test]
    fn lz_block_codec_handles_rle_incompressible_and_corrupt_inputs() {
        // Overlapping RLE run (`offset == 1` and `offset == 3`).
        let mut rle = vec![0xAAu8; 4096];
        for index in 0..1024 {
            rle.push((index % 3) as u8);
        }
        let compressed_rle = lz_compress(&rle);
        assert!(
            compressed_rle.len() < rle.len() / 8,
            "expected strong RLE compression, got {} for {} bytes",
            compressed_rle.len(),
            rle.len()
        );
        assert_eq!(lz_decompress(&compressed_rle).unwrap(), rle);

        // Pseudo-random incompressible bytes fall back to raw mode cleanly.
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let incompressible: Vec<u8> = (0..512)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect();
        let compressed_random = lz_compress(&incompressible);
        assert_eq!(lz_decompress(&compressed_random).unwrap(), incompressible);

        // Corrupt blobs must fail closed without panicking.
        assert!(lz_decompress(&[]).is_err());
        assert!(lz_decompress(&[0xFF, 0x04, 1, 2, 3, 4]).is_err());
        assert!(lz_decompress(&[STREAM_MODE_RAW, 10, 1, 2, 3]).is_err());
        // Zero back-reference offset in LZ stream.
        assert!(lz_decompress(&[STREAM_MODE_LZ, 8, 0x40, 1, 2, 3, 4, 0, 0]).is_err());
        // Back-reference beyond output length.
        assert!(lz_decompress(&[STREAM_MODE_LZ, 8, 0x40, 1, 2, 3, 4, 9, 0]).is_err());
        // Truncated valid compressed stream.
        for truncate_len in 0..compressed_rle.len() {
            assert!(
                lz_decompress(&compressed_rle[..truncate_len]).is_err(),
                "truncated stream at length {truncate_len} must fail closed"
            );
        }
    }

    #[test]
    fn corrupt_cold_blob_fails_closed_without_mutating_tables() {
        let mut working = sample_machine_tables();
        let blob = working.extract_cold_tables().expect("blob");
        let raw_bytes = blob.as_bytes_for_test();

        // Corrupting the header mode or truncating must fail closed cleanly.
        let mut bad_mode = raw_bytes.to_vec();
        bad_mode[0] = 0x7F;
        let mut target = MachineTables::default();
        assert_eq!(
            target.restore_cold_tables(&ColdMachineTablesBlob::from_raw_bytes_for_test(bad_mode)),
            Err(ColdCodecError::InvalidMode)
        );
        assert!(target.places.is_empty());

        // Corrupt section mask inside raw-mode payload must fail closed.
        let bad_section = ColdMachineTablesBlob::from_raw_bytes_for_test(vec![
            STREAM_MODE_RAW,
            1,
            0x80, // Unknown section bit.
        ]);
        assert_eq!(
            target.restore_cold_tables(&bad_section),
            Err(ColdCodecError::InvalidTag)
        );

        // Corrupt zero root ID inside places section must fail closed.
        let bad_place = ColdMachineTablesBlob::from_raw_bytes_for_test(vec![
            STREAM_MODE_RAW,
            7,
            SECTION_PLACES,
            0, // compact place mode
            1, // node_count = 1
            0, // label_count = 0
            0, // child_count = 0
            0, // parent = 0 (root)
            0, // root PlaceId = 0 (INVALID)
        ]);
        assert!(target.restore_cold_tables(&bad_place).is_err());
    }
}
