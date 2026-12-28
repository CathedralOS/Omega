//! Canonical page-local dictionary for repeated structural byte sequences.
//! Each page is independent. Page order, match selection and length codes
//! depend only on the input, including when several workers encode a table.
use crate::{CodecError, LoadAccount, Reader, Writer};

const INLINE: usize = 128;
const LITERAL_EXCESS: usize = 272;
const COPY_EXCESS: usize = 275;
const DISTANCE: usize = 278;
const UNIFORM: usize = 302;
const PAGE: usize = 1 << 20;
const MAX_COPY: usize = 256;
mod interval;
use interval::{Decoder, Encoder, ProbScratch};
const INVALID: CodecError = CodecError::NonCanonicalEncoding;
const EMPTY_BUCKET: [u32; 4] = [0; 4];

type PageScratch = (
    Vec<[u32; 4]>,
    u32,
    ProbScratch,
    Vec<(u32, u16, u32)>,
    Vec<u8>,
);

thread_local! {
    static PAGE_SCRATCH: std::cell::RefCell<Option<PageScratch>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = PAGE_SCRATCH.try_with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            scratch.take();
        }
    });
}

fn new_page_scratch() -> PageScratch {
    (
        Vec::new(),
        0,
        interval::new_prob_scratch(),
        Vec::new(),
        Vec::new(),
    )
}

fn with_page_scratch<ResultValue>(
    run: impl FnOnce(&mut PageScratch) -> ResultValue,
) -> ResultValue {
    struct ScratchGuard {
        scratch: Option<PageScratch>,
    }

    impl Drop for ScratchGuard {
        fn drop(&mut self) {
            if let Some(scratch) = self.scratch.take() {
                let _ = PAGE_SCRATCH.try_with(|slot| {
                    if let Ok(mut borrowed) = slot.try_borrow_mut() {
                        *borrowed = Some(scratch);
                    }
                });
            }
        }
    }

    let scratch = PAGE_SCRATCH
        .try_with(|slot| {
            slot.try_borrow_mut()
                .ok()
                .and_then(|mut borrowed| borrowed.take())
        })
        .ok()
        .flatten()
        .unwrap_or_else(new_page_scratch);
    let mut guard = ScratchGuard {
        scratch: Some(scratch),
    };
    let scratch_ref = guard.scratch.as_mut().unwrap_or_else(|| unreachable!());
    run(scratch_ref)
}

struct FlatDict<'table> {
    table: &'table mut [[u32; 4]],
    base: u32,
}

impl<'table> FlatDict<'table> {
    fn prepare(
        table: &'table mut Vec<[u32; 4]>,
        next_base: &mut u32,
        dict_len: usize,
        page_len: usize,
    ) -> Self {
        let stride = u32::try_from(page_len).unwrap_or(u32::MAX).max(1);
        if table.len() < dict_len {
            table.resize(dict_len, EMPTY_BUCKET);
        }
        if *next_base > u32::MAX - stride {
            table.fill(EMPTY_BUCKET);
            *next_base = 0;
        }
        let base = *next_base;
        *next_base += stride;
        Self {
            table: &mut table[..dict_len],
            base,
        }
    }

    #[inline]
    fn base(&self) -> u32 {
        self.base
    }

    #[inline]
    fn get(&self, key: usize) -> &[u32; 4] {
        &self.table[key]
    }

    #[inline]
    fn get_and_push(&mut self, key: usize, value: u32) -> [u32; 4] {
        let bucket = &mut self.table[key];
        let previous = *bucket;
        *bucket = [value, previous[0], previous[1], previous[2]];
        previous
    }

    #[inline]
    fn push(&mut self, key: usize, value: u32) {
        let entries = &mut self.table[key];
        *entries = [value, entries[0], entries[1], entries[2]];
    }
}

pub(crate) fn put(writer: &mut Writer, mut value: u64) {
    while value >= 128 {
        writer.u8(value as u8 | 128);
        value >>= 7;
    }
    writer.u8(value as u8);
}

pub(crate) fn get(reader: &mut Reader<'_>) -> Result<u64, CodecError> {
    let mut value = 0;
    for shift in (0..64).step_by(7) {
        let byte = reader.u8()?;
        if (shift == 63 && byte > 1) || (shift != 0 && byte == 0) {
            return Err(INVALID);
        }
        value |= u64::from(byte & 127) << shift;
        if byte < 128 {
            return Ok(value);
        }
    }
    Err(INVALID)
}

fn size(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
    usize::try_from(get(reader)?).map_err(|_| INVALID)
}

pub(crate) fn write(writer: &mut Writer, bytes: &[u8]) -> Result<(), CodecError> {
    write_tables(writer, &[bytes]);
    Ok(())
}

/// Schedule pages across column boundaries. The dictionary and interval
/// model restart on each page. Only the table length and the order of the
/// resulting page streams enter the wire image.
pub(crate) fn write_tables(writer: &mut Writer, tables: &[&[u8]]) {
    let pages: Vec<&[u8]> = tables
        .iter()
        .filter(|table| table.len() > INLINE)
        .flat_map(|table| table.chunks(PAGE))
        .collect();
    let total_bytes: usize = pages.iter().map(|page| page.len()).sum();
    if pages.len() <= 1
        || total_bytes < 64 * 1024
        || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1
    {
        with_page_scratch(|scratch| {
            for table in tables {
                put(writer, table.len() as u64);
                if table.len() <= INLINE {
                    writer.bytes(table);
                } else {
                    for page in table.chunks(PAGE) {
                        encode_page_with_scratch(writer, page, scratch);
                    }
                }
            }
        });
        return;
    }
    let mut packed = terminal_semantics::ordered_work::map_batches(pages, |page| {
        with_page_scratch(|scratch| {
            let mut buffer = Writer::default();
            encode_page_with_scratch(&mut buffer, page, scratch);
            buffer.finish()
        })
    })
    .into_iter();
    for table in tables {
        put(writer, table.len() as u64);
        if table.len() <= INLINE {
            writer.bytes(table);
        } else {
            for page in packed.by_ref().take(table.len().div_ceil(PAGE)) {
                writer.bytes(&page);
            }
        }
    }
    debug_assert_eq!(packed.len(), 0);
}

/// Streams uncompressed table bytes into independent `PAGE`-sized (`1 MiB`)
/// compressed pages without holding the full uncompressed table in RAM.
/// Output written by [`Self::finish_into`] or [`finish_streaming_tables`] is
/// bit-for-bit identical to [`write_tables`].
pub(crate) struct StreamingPackedColumn {
    total_len: usize,
    pending: Vec<u8>,
    compressed: Vec<u8>,
}

impl Default for StreamingPackedColumn {
    fn default() -> Self {
        Self::new()
    }
}

impl StreamingPackedColumn {
    pub(crate) fn new() -> Self {
        Self {
            total_len: 0,
            pending: Vec::new(),
            compressed: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn push_bytes(&mut self, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        self.total_len = self
            .total_len
            .checked_add(bytes.len())
            .expect("packed table byte length overflow");
        self.pending.extend_from_slice(bytes);
        if self.pending.len() >= PAGE {
            self.flush_full_pages();
        }
    }

    pub(crate) fn flush_full_pages(&mut self) {
        let full_pages = self.pending.len() / PAGE;
        if full_pages == 0 {
            return;
        }
        let consumed = full_pages * PAGE;
        if full_pages == 1
            || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1
        {
            with_page_scratch(|scratch| {
                let mut writer = Writer::with_bytes(std::mem::take(&mut self.compressed));
                let (pages, _) = self.pending[..consumed].as_chunks::<PAGE>();
                for page in pages {
                    encode_page_with_scratch(&mut writer, page, scratch);
                }
                self.compressed = writer.finish();
            });
        } else {
            let (raw_pages, _) = self.pending[..consumed].as_chunks::<PAGE>();
            let pages: Vec<&[u8]> = raw_pages.iter().map(|page| page.as_slice()).collect();
            let packed = terminal_semantics::ordered_work::map_batches(pages, |page| {
                with_page_scratch(|scratch| {
                    let mut buffer = Writer::default();
                    encode_page_with_scratch(&mut buffer, page, scratch);
                    buffer.finish()
                })
            });
            for page in packed {
                self.compressed.extend_from_slice(&page);
            }
        }
        let remainder = self.pending.len() - consumed;
        if remainder > 0 {
            self.pending.copy_within(consumed.., 0);
        }
        self.pending.truncate(remainder);
    }

    fn take_tail_pages(&mut self) -> Option<Vec<Vec<u8>>> {
        if self.total_len <= INLINE {
            return None;
        }
        let mut pages = Vec::new();
        for chunk in self.pending.chunks(PAGE) {
            pages.push(chunk.to_vec());
        }
        self.pending.clear();
        self.pending.shrink_to_fit();
        Some(pages)
    }
}

/// Finalizes an array of `StreamingPackedColumn`s into `writer` in canonical
/// order, compressing any remaining tail pages in parallel. Output is
/// bit-for-bit identical to [`write_tables`].
pub(crate) fn finish_streaming_tables<const COLUMNS: usize>(
    writer: &mut Writer,
    mut columns: [StreamingPackedColumn; COLUMNS],
) {
    let mut tail_page_counts = [0usize; COLUMNS];
    let mut tail_pages: Vec<Vec<u8>> = Vec::new();
    for (index, column) in columns.iter_mut().enumerate() {
        if let Some(pages) = column.take_tail_pages() {
            tail_page_counts[index] = pages.len();
            tail_pages.extend(pages);
        }
    }
    let total_tail_bytes: usize = tail_pages.iter().map(Vec::len).sum();
    let parallel = tail_pages.len() > 1
        && total_tail_bytes >= 64 * 1024
        && std::thread::available_parallelism().map_or(1, |count| count.get()) > 1;
    let mut encoded_tails = if parallel {
        terminal_semantics::ordered_work::map_batches(tail_pages, |page| {
            with_page_scratch(|scratch| {
                let mut buffer = Writer::default();
                encode_page_with_scratch(&mut buffer, &page, scratch);
                buffer.finish()
            })
        })
        .into_iter()
    } else {
        with_page_scratch(|scratch| {
            tail_pages
                .into_iter()
                .map(|page| {
                    let mut buffer = Writer::default();
                    encode_page_with_scratch(&mut buffer, &page, scratch);
                    buffer.finish()
                })
                .collect::<Vec<_>>()
                .into_iter()
        })
    };
    for (index, column) in columns.into_iter().enumerate() {
        put(writer, column.total_len as u64);
        if column.total_len <= INLINE {
            debug_assert!(column.compressed.is_empty());
            debug_assert_eq!(column.pending.len(), column.total_len);
            writer.bytes(&column.pending);
        } else {
            writer.bytes(&column.compressed);
            for encoded in encoded_tails.by_ref().take(tail_page_counts[index]) {
                writer.bytes(&encoded);
            }
        }
    }
    debug_assert_eq!(encoded_tails.len(), 0);
}

#[allow(unsafe_code)]
mod pages;

pub(crate) enum Table<'input> {
    Inline(&'input [u8]),
    Compressed(pages::Pages),
}

impl std::ops::Deref for Table<'_> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Inline(bytes) => bytes,
            Self::Compressed(pages) => pages.bytes(),
        }
    }
}

/// A borrowed Format 330 table. Inline bytes are already the row stream.
/// Compressed pages point into the original input in dictionary order.
/// Only the framing has been checked. These slices confer no execution authority.
pub enum EncodedPsiTable<'input> {
    Inline(&'input [u8]),
    Compressed {
        length: usize,
        pages: Vec<&'input [u8]>,
    },
}

pub(crate) fn read<'input>(
    reader: &mut Reader<'input>,
    account: &mut LoadAccount,
) -> Result<Table<'input>, CodecError> {
    EncodedPsiTable::frame(reader, account)?.expand()
}

fn decode_and_verify_page(
    source: &[u8],
    destination: &mut [u8],
    scratch: &mut PageScratch,
) -> Result<(), CodecError> {
    decode_page(source, destination, &mut scratch.3, &mut scratch.2)?;
    // Verify canonical LZ match selection, literal boundaries, and recent-offset
    // encoding directly without re-running the adaptive interval encoder.
    // Exact final interval endpoint and shortest varints were already checked in `decode_page`.
    verify_canonical_lz(destination, &scratch.3, &mut scratch.0, &mut scratch.1)
}

impl<'input> EncodedPsiTable<'input> {
    pub(crate) fn frame(
        reader: &mut Reader<'input>,
        account: &mut LoadAccount,
    ) -> Result<Self, CodecError> {
        let length = size(reader)?;
        account.charge_bytes("expand Psi table", length)?;
        if length <= INLINE {
            return Ok(Self::Inline(reader.take(length)?));
        }
        // Require the bytes for each page before growing the directory.
        let mut pages = Vec::new();
        for index in 0..length.div_ceil(PAGE) {
            let count = (length - index * PAGE).min(PAGE);
            let packed = size(reader)?;
            if packed < count.div_ceil(MAX_COPY).max(4) {
                return Err(INVALID);
            }
            pages.push(reader.take(packed)?);
        }
        Ok(Self::Compressed { length, pages })
    }

    pub(crate) fn expand(self) -> Result<Table<'input>, CodecError> {
        let (length, pages) = match self {
            Self::Inline(bytes) => return Ok(Table::Inline(bytes)),
            Self::Compressed { length, pages } => (length, pages),
        };
        let mut output = pages::Pages::new(length)?;
        if pages.len() == 1
            || std::thread::available_parallelism().map_or(1, |count| count.get()) <= 1
        {
            with_page_scratch(|scratch| {
                for (source, destination) in
                    pages.into_iter().zip(output.bytes_mut().chunks_mut(PAGE))
                {
                    decode_and_verify_page(source, destination, scratch)?;
                }
                Ok::<(), CodecError>(())
            })?;
        } else {
            let work = pages
                .into_iter()
                .zip(output.bytes_mut().chunks_mut(PAGE))
                .collect();
            for result in
                terminal_semantics::ordered_work::map_batches(work, |(source, destination)| {
                    with_page_scratch(|scratch| {
                        decode_and_verify_page(source, destination, scratch)
                    })
                })
            {
                result?;
            }
        }
        Ok(Table::Compressed(output))
    }
}

// Every candidate is probed only when the full first word is present.
// Most probes miss. Keep the limit and tail loop off that path.
#[inline]
fn common(bytes: &[u8], position: usize, distance: usize) -> usize {
    let difference = word(bytes, position) ^ word(bytes, position - distance);
    if difference != 0 {
        return difference.trailing_zeros() as usize / 8;
    }
    matching_tail(bytes, position, distance)
}

fn matching_tail(bytes: &[u8], position: usize, distance: usize) -> usize {
    let limit = MAX_COPY.min(bytes.len() - position);
    let mut length = 8;
    while length + 8 <= limit {
        let offset = position + length;
        let difference = word(bytes, offset) ^ word(bytes, offset - distance);
        if difference != 0 {
            return length + difference.trailing_zeros() as usize / 8;
        }
        length += 8;
    }
    while length < limit && bytes[position + length] == bytes[position + length - distance] {
        length += 1;
    }
    length
}

#[inline]
fn word(bytes: &[u8], position: usize) -> u64 {
    u64::from_le_bytes(bytes[position..position + 8].try_into().unwrap())
}

#[inline]
fn u32_at(bytes: &[u8], position: usize) -> u32 {
    u32::from_le_bytes(bytes[position..position + 4].try_into().unwrap())
}

#[inline]
fn slots(value: u64, bits: u32) -> [usize; 2] {
    let hash = |key: u64| (key.wrapping_mul(0x9e3779b97f4a7c15) >> (64 - bits)) as usize;
    [hash(value & 0xffff_ffff), hash(value) + (1 << bits)]
}

fn scan_lz_sequences<Error>(
    bytes: &[u8],
    flat_table: &mut Vec<[u32; 4]>,
    next_base: &mut u32,
    mut emit: impl FnMut(usize, usize, usize, usize, usize) -> Result<(), Error>,
) -> Result<(), Error> {
    let bits = bytes
        .len()
        .next_power_of_two()
        .trailing_zeros()
        .clamp(4, 17);
    let dict_len = 2usize << bits;
    let mut dictionary = FlatDict::prepare(flat_table, next_base, dict_len, bytes.len());
    let base = dictionary.base();
    let mut position = 0;
    let mut literal = 0;
    let mut recent = [1usize, 2, 3, 4];
    while position + 8 <= bytes.len() {
        let current_word = word(bytes, position);
        let current_prefix = current_word as u32;
        let current_entry = base + position as u32 + 1;
        let keys = slots(current_word, bits);
        let mut distance = 1;
        let mut length = 0;
        let mut best_is_recent = false;
        for candidate in recent {
            if position >= candidate {
                let matched_prefix = if length < 4 {
                    u32_at(bytes, position - candidate) == current_prefix
                } else {
                    let min_len = length + 1;
                    position + min_len <= bytes.len()
                        && bytes[position + min_len - 1]
                            == bytes[position + min_len - 1 - candidate]
                        && u32_at(bytes, position - candidate) == current_prefix
                };
                if matched_prefix {
                    let matched = common(bytes, position, candidate);
                    if matched > length {
                        distance = candidate;
                        length = matched;
                        best_is_recent = true;
                        if length == MAX_COPY {
                            break;
                        }
                    }
                }
            }
        }
        for key in keys {
            if length < MAX_COPY {
                let entries = dictionary.get_and_push(key, current_entry);
                for &entry in entries.iter() {
                    if entry <= base || length == MAX_COPY {
                        break;
                    }
                    let candidate = (current_entry - entry) as usize;
                    let min_len = if length >= 4 {
                        length + 1 + usize::from(best_is_recent)
                    } else {
                        4
                    };
                    let matched_prefix = if min_len == 4 {
                        u32_at(bytes, position - candidate) == current_prefix
                    } else {
                        position + min_len <= bytes.len()
                            && bytes[position + min_len - 1]
                                == bytes[position + min_len - 1 - candidate]
                            && u32_at(bytes, position - candidate) == current_prefix
                    };
                    if matched_prefix {
                        let matched = common(bytes, position, candidate);
                        if matched >= min_len {
                            distance = candidate;
                            length = matched;
                            best_is_recent = false;
                        }
                    }
                }
            } else {
                dictionary.push(key, current_entry);
            }
        }
        if length < 4
            || (length < 32 && position + 9 <= bytes.len() && {
                let next_word = word(bytes, position + 1);
                let next_prefix = next_word as u32;
                let needed = length + 2;
                position + 1 + needed <= bytes.len()
                    && slots(next_word, bits).iter().any(|&key| {
                        dictionary
                            .get(key)
                            .iter()
                            .copied()
                            .take_while(|&entry| entry > base)
                            .any(|entry| {
                                let candidate = (current_entry + 1 - entry) as usize;
                                bytes[position + needed] == bytes[position + needed - candidate]
                                    && u32_at(bytes, position + 1 - candidate) == next_prefix
                                    && common(bytes, position + 1, candidate) > length + 1
                            })
                    })
            })
        {
            position += 1;
            continue;
        }
        let index = recent.iter().position(|&offset| offset == distance);
        let code = index.unwrap_or(distance + 3);
        recent[..=index.unwrap_or(3)].rotate_right(1);
        recent[0] = distance;
        emit(literal, position - literal, length, distance, code)?;
        position += length;
        literal = position;
        if position + 7 <= bytes.len() {
            for key in slots(word(bytes, position - 1), bits) {
                dictionary.push(key, base + position as u32);
            }
        }
    }
    if literal < bytes.len() {
        emit(literal, bytes.len() - literal, 0, 0, 0)?;
    }
    Ok(())
}

fn verify_canonical_lz(
    bytes: &[u8],
    tokens: &[(u32, u16, u32)],
    flat_table: &mut Vec<[u32; 4]>,
    next_base: &mut u32,
) -> Result<(), CodecError> {
    let mut token_index = 0usize;
    scan_lz_sequences(
        bytes,
        flat_table,
        next_base,
        |_literal_start, literal_len, match_len, match_distance, _code| {
            let Some(&expected) = tokens.get(token_index) else {
                return Err(INVALID);
            };
            if expected != (literal_len as u32, match_len as u16, match_distance as u32) {
                return Err(INVALID);
            }
            token_index += 1;
            Ok(())
        },
    )?;
    if token_index != tokens.len() {
        return Err(INVALID);
    }
    Ok(())
}

#[cfg(test)]
fn encode_page(writer: &mut Writer, bytes: &[u8]) {
    let mut scratch = new_page_scratch();
    encode_page_with_scratch(writer, bytes, &mut scratch);
}

fn encode_page_with_scratch(writer: &mut Writer, bytes: &[u8], scratch: &mut PageScratch) {
    let capacity_hint = (bytes.len() / 3).max(64);
    let mut codes = Encoder::new(&mut scratch.2, &mut scratch.4, capacity_hint);
    let mut last = 0;
    let Ok(()) = scan_lz_sequences::<std::convert::Infallible>(
        bytes,
        &mut scratch.0,
        &mut scratch.1,
        |literal_start, literal_len, match_len, _distance, code| {
            sequence(
                &mut codes,
                &mut last,
                bytes,
                literal_start,
                &bytes[literal_start..literal_start + literal_len],
                match_len,
                code,
            );
            Ok(())
        },
    );
    let codes = codes.finish();
    put(writer, codes.len() as u64);
    writer.bytes(codes);
}

// Once a long run has advanced more than 128 input bytes per emitted
// byte, code the token at equal odds. Even a repeated maximum copy then
// spends a byte on its token. The decoder excludes its four lookahead bytes.
#[inline]
fn token_context(last: usize, position: usize, emitted: usize) -> usize {
    if position / 128 > emitted {
        UNIFORM
    } else {
        256 + last
    }
}

fn sequence(
    writer: &mut Encoder<'_>,
    last: &mut usize,
    bytes: &[u8],
    start: usize,
    literals: &[u8],
    length: usize,
    distance: usize,
) {
    let extra = length.saturating_sub(4);
    let token = ((literals.len().min(15) << 4) | extra.min(15)) as u8;
    writer.byte(token_context(*last, start, writer.emitted()), token);
    *last = usize::from(token & 15);
    if literals.len() >= 15 {
        writer.number(LITERAL_EXCESS, literals.len() - 15);
    }
    let mut previous = if start == 0 { 0 } else { bytes[start - 1] };
    for &byte in literals {
        writer.byte(usize::from(previous), byte);
        previous = byte;
    }
    if length > 0 {
        if extra >= 15 {
            writer.number(COPY_EXCESS, extra - 15);
        }
        writer.number(DISTANCE + 3 * (extra.min(7)), distance);
    }
}

fn decode_page(
    bytes: &[u8],
    output: &mut [u8],
    tokens: &mut Vec<(u32, u16, u32)>,
    probability_scratch: &mut ProbScratch,
) -> Result<(), CodecError> {
    let count = output.len();
    let mut position = 0usize;
    tokens.clear();
    let mut reader = Decoder::new(bytes, probability_scratch)?;
    let mut recent = [1usize, 2, 3, 4];
    let mut remaining = count;
    let mut last = 0;
    while remaining > 0 {
        let token = reader.byte(token_context(last, count - remaining, reader.emitted()))?;
        last = usize::from(token & 15);
        let mut literals = usize::from(token >> 4);
        if literals == 15 {
            literals += reader.number(LITERAL_EXCESS)?;
        }
        remaining = remaining.checked_sub(literals).ok_or(INVALID)?;
        let mut previous = if position == 0 {
            0
        } else {
            output[position - 1]
        };
        for _ in 0..literals {
            let decoded = reader.byte(usize::from(previous))?;
            output[position] = decoded;
            position += 1;
            previous = decoded;
        }
        if remaining == 0 {
            if last != 0 {
                return Err(INVALID);
            }
            tokens.push((literals as u32, 0, 0));
            break;
        }
        let mut length = 4 + last;
        if last == 15 {
            length += reader.number(COPY_EXCESS)?;
        }
        remaining = remaining.checked_sub(length).ok_or(INVALID)?;
        let offset = reader.number(DISTANCE + 3 * last.min(7))?;
        let distance = if offset < 4 {
            recent[offset]
        } else {
            offset - 3
        };
        if offset >= 4 && recent.contains(&distance) {
            return Err(INVALID);
        }
        recent[..=offset.min(3)].rotate_right(1);
        recent[0] = distance;
        if distance == 0 || distance > position || length > MAX_COPY {
            return Err(INVALID);
        }
        tokens.push((literals as u32, length as u16, distance as u32));
        let source = position - distance;
        if distance >= length {
            output.copy_within(source..source + length, position);
            position += length;
        } else if distance == 1 {
            let fill = output[source];
            output[position..position + length].fill(fill);
            position += length;
        } else {
            let mut copied = 0;
            while copied < length {
                let chunk = (length - copied).min(distance + copied);
                output.copy_within(source..source + chunk, position);
                position += chunk;
                copied += chunk;
            }
        }
    }
    if !reader.verify_exact_finish() {
        return Err(INVALID);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_tables_borrow_the_input_and_consume_only_their_extent() {
        let bytes = [3, 42, 43, 44, 17];
        let mut reader = Reader::new(&bytes);
        let mut account = LoadAccount::open(Default::default(), bytes.len()).unwrap();
        let table = read(&mut reader, &mut account).unwrap();
        assert!(std::ptr::eq(&*table, &bytes[1..4]));
        assert_eq!(reader.u8().unwrap(), 17);
    }

    fn expand(bytes: &[u8]) -> Result<Table<'_>, CodecError> {
        let mut reader = Reader::new(bytes);
        let mut account = LoadAccount::open(Default::default(), bytes.len())?;
        let result = read(&mut reader, &mut account)?;
        if reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(reader.remaining()));
        }
        Ok(result)
    }

    fn encode_custom_tokens(
        bytes: &[u8],
        sequence_tokens: &[(usize, usize, usize, usize)],
    ) -> Vec<u8> {
        let mut scratch = interval::new_prob_scratch();
        let mut encode_buf = Vec::new();
        let mut codes = Encoder::new(&mut scratch, &mut encode_buf, bytes.len().max(32));
        let mut last = 0;
        let mut position = 0;
        for &(literal_len, match_len, distance_code, advance) in sequence_tokens {
            sequence(
                &mut codes,
                &mut last,
                bytes,
                position,
                &bytes[position..position + literal_len],
                match_len,
                distance_code,
            );
            position += literal_len + advance;
        }
        let encoded = codes.finish();
        let mut writer = Writer::default();
        put(&mut writer, bytes.len() as u64);
        put(&mut writer, encoded.len() as u64);
        writer.bytes(encoded);
        writer.finish()
    }

    #[test]
    fn dirty_reset_across_mixed_table_sizes_matches_fresh_scratch() {
        let mut reused_scratch = new_page_scratch();
        for (iteration, length) in [
            200usize, 4_096, 4_097, 32_768, 104_680, 262_144, 512, 65_536, 250, 262_144,
        ]
        .into_iter()
        .enumerate()
        {
            if iteration == 6 {
                reused_scratch.1 = u32::MAX - 1024;
            }
            let mut input = Vec::with_capacity(length);
            let mut state = 0x1234_5678_9abc_def0u64 ^ (length as u64);
            for index in 0..length {
                if index % 97 < 31 && index >= 64 {
                    input.push(input[index - 64]);
                } else {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    input.push((state >> 56) as u8);
                }
            }
            let mut fresh_scratch = new_page_scratch();
            let mut reused_tokens = Vec::new();
            scan_lz_sequences::<std::convert::Infallible>(
                &input,
                &mut reused_scratch.0,
                &mut reused_scratch.1,
                |start, lit_len, match_len, dist, code| {
                    reused_tokens.push((start, lit_len, match_len, dist, code));
                    Ok(())
                },
            )
            .unwrap();
            let mut fresh_tokens = Vec::new();
            scan_lz_sequences::<std::convert::Infallible>(
                &input,
                &mut fresh_scratch.0,
                &mut fresh_scratch.1,
                |start, lit_len, match_len, dist, code| {
                    fresh_tokens.push((start, lit_len, match_len, dist, code));
                    Ok(())
                },
            )
            .unwrap();
            assert_eq!(
                reused_tokens, fresh_tokens,
                "sequence mismatch at length {length}"
            );

            let mut reused_writer = Writer::default();
            encode_page_with_scratch(&mut reused_writer, &input, &mut reused_scratch);
            let mut fresh_writer = Writer::default();
            encode_page_with_scratch(&mut fresh_writer, &input, &mut fresh_scratch);
            assert_eq!(
                reused_writer.as_bytes(),
                fresh_writer.as_bytes(),
                "encoded byte mismatch at length {length}"
            );

            let mut account =
                LoadAccount::open(Default::default(), reused_writer.as_bytes().len()).unwrap();
            let mut reader = Reader::new(reused_writer.as_bytes());
            let packed_len = size(&mut reader).unwrap();
            let packed_bytes = reader.take(packed_len).unwrap();
            let mut expanded = vec![0u8; length];
            decode_and_verify_page(packed_bytes, &mut expanded, &mut reused_scratch).unwrap();
            assert_eq!(expanded, input, "decoded mismatch at length {length}");
            let _ = account.charge_bytes("check", 0);
        }

        // Verify direct multi-page decoding keeps page 2 independent from page 1.
        let page_one = vec![0x5au8; 256];
        let mut page_two = vec![0x33u8; 200];
        for (index, byte) in page_two.iter_mut().enumerate() {
            *byte = (index % 29) as u8;
        }
        let mut page_two_writer = Writer::default();
        encode_page_with_scratch(&mut page_two_writer, &page_two, &mut reused_scratch);
        let mut page_two_reader = Reader::new(page_two_writer.as_bytes());
        let page_two_packed_len = size(&mut page_two_reader).unwrap();
        let page_two_packed = page_two_reader.take(page_two_packed_len).unwrap();
        let mut combined = vec![0u8; page_one.len() + page_two.len()];
        combined[..page_one.len()].copy_from_slice(&page_one);
        decode_and_verify_page(
            page_two_packed,
            &mut combined[page_one.len()..],
            &mut reused_scratch,
        )
        .unwrap();
        assert_eq!(&combined[..page_one.len()], page_one.as_slice());
        assert_eq!(&combined[page_one.len()..], page_two.as_slice());

        // Reject a crafted page 2 that attempts a backreference spanning into page 1.
        let mut cross_page_probs = interval::new_prob_scratch();
        let mut cross_page_buf = Vec::new();
        let mut cross_page_enc = Encoder::new(&mut cross_page_probs, &mut cross_page_buf, 64);
        cross_page_enc.byte(token_context(0, 0, 0), 0x00);
        cross_page_enc.number(DISTANCE, 0);
        let cross_page_bytes = cross_page_enc.finish();
        let mut prefixed = vec![0u8; page_one.len() + 4];
        prefixed[..page_one.len()].copy_from_slice(&page_one);
        assert_eq!(
            decode_and_verify_page(
                cross_page_bytes,
                &mut prefixed[page_one.len()..],
                &mut reused_scratch,
            ),
            Err(INVALID)
        );
    }

    #[test]
    fn shortest_varints_cover_every_width() {
        for value in (0..64).map(|shift| 1u64 << shift).chain([0, 127, u64::MAX]) {
            let mut writer = Writer::default();
            put(&mut writer, value);
            assert_eq!(get(&mut Reader::new(writer.as_bytes())), Ok(value));
        }
        for invalid in [
            &[128, 0][..],
            &[128],
            &[255; 10],
            &[128, 128, 128, 128, 128, 128, 128, 128, 128, 2],
        ] {
            assert!(get(&mut Reader::new(invalid)).is_err());
        }
    }

    #[test]
    fn independent_pages_preserve_long_runs_and_partial_words() {
        let mut input = vec![0; PAGE * 2 + 9];
        for (index, byte) in input[PAGE..].iter_mut().enumerate() {
            *byte = (index % 251) as u8;
        }
        for length in [0, 1, 128, 129, 256, PAGE + 1, input.len()] {
            let mut writer = Writer::default();
            write(&mut writer, &input[..length]).unwrap();
            let mut ordered = Writer::default();
            put(&mut ordered, length as u64);
            if length <= 128 {
                ordered.bytes(&input[..length]);
            } else {
                for page in input[..length].chunks(PAGE) {
                    encode_page(&mut ordered, page);
                }
            }
            assert_eq!(ordered.as_bytes(), writer.as_bytes());
            assert_eq!(&*expand(writer.as_bytes()).unwrap(), &input[..length]);

            // Streaming column fed in irregular chunks must be bit-identical.
            let mut column = StreamingPackedColumn::new();
            let mut offset = 0usize;
            for step in [17usize, 111, 4096, 131_072, PAGE / 2, PAGE + 7]
                .into_iter()
                .cycle()
            {
                if offset >= length {
                    break;
                }
                let end = (offset + step).min(length);
                column.push_bytes(&input[offset..end]);
                offset = end;
            }
            let mut streamed = Writer::default();
            finish_streaming_tables(&mut streamed, [column]);
            assert_eq!(streamed.as_bytes(), writer.as_bytes());
        }
    }

    #[test]
    fn page_lengths_truncations_and_alternate_interval_endpoints_reject() {
        let mut writer = Writer::default();
        write(&mut writer, &[42; 257]).unwrap();
        let mut bytes = writer.finish();
        for end in 0..bytes.len() {
            assert!(expand(&bytes[..end]).is_err());
        }
        *bytes.last_mut().unwrap() ^= 1;
        assert!(expand(&bytes).is_err());
        assert!(expand(&[129, 1, 1, 0]).is_err());
        assert!(expand(&[255, 255, 255, 255, 15, 0]).is_err());
    }

    #[test]
    fn bijective_decoder_rejects_noncanonical_tokens_endpoints_and_varints() {
        // Non-canonical interval endpoint (low + 1) and trailing byte.
        let mut writer = Writer::default();
        write(&mut writer, &[7; 200]).unwrap();
        let base = writer.finish();
        let mut mutated = base.clone();
        let last = mutated.len() - 1;
        mutated[last] = mutated[last].wrapping_add(1);
        assert!(expand(&mutated).is_err());
        let mut trailing = base;
        trailing.push(0);
        assert!(expand(&trailing).is_err());

        // Non-zero low nibble on final trailing-literals token.
        let data = vec![b'a'; 140];
        let mut scratch = interval::new_prob_scratch();
        let mut encode_buf = Vec::new();
        let mut codes = Encoder::new(&mut scratch, &mut encode_buf, 256);
        codes.byte(token_context(0, 0, 0), (15 << 4) | 1);
        codes.number(LITERAL_EXCESS, data.len() - 15);
        let mut prev = 0u8;
        for &byte in &data {
            codes.byte(usize::from(prev), byte);
            prev = byte;
        }
        let encoded = codes.finish();
        let mut bad_tail = Writer::default();
        put(&mut bad_tail, data.len() as u64);
        put(&mut bad_tail, encoded.len() as u64);
        bad_tail.bytes(encoded);
        assert!(expand(bad_tail.as_bytes()).is_err());

        // Non-canonical recent distance encoded as offset = distance + 3 (>= 4).
        // `recent` starts as [1, 2, 3, 4], so distance 1 must be coded as 0, not 4.
        let non_recent_code = encode_custom_tokens(&data, &[(1, 139, 4, 139)]);
        assert!(expand(&non_recent_code).is_err());

        // Suboptimal match length (emits two shorter matches instead of one long match).
        let suboptimal = encode_custom_tokens(&data, &[(1, 10, 0, 10), (0, 129, 0, 129)]);
        assert!(expand(&suboptimal).is_err());

        // Non-canonical varint inside `Decoder::number` (`[128, 0]`).
        let mut num_probs = interval::new_prob_scratch();
        let mut num_buf = Vec::new();
        let mut num_enc = Encoder::new(&mut num_probs, &mut num_buf, 32);
        num_enc.byte(LITERAL_EXCESS, 128);
        num_enc.byte(LITERAL_EXCESS + 1, 0);
        let num_bytes = num_enc.finish();
        let mut dec_probs = interval::new_prob_scratch();
        let mut decoder = Decoder::new(num_bytes, &mut dec_probs).unwrap();
        assert_eq!(decoder.number(LITERAL_EXCESS), Err(INVALID));
    }
}
