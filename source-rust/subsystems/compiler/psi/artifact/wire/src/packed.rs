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
use interval::{Decoder, Encoder, ProbabilityTable};
const INVALID: CodecError = CodecError::NonCanonicalEncoding;

struct PageScratch {
    dictionary: Vec<[u32; 4]>,
    dirty_slots: Vec<u32>,
    probabilities: ProbabilityTable,
}

impl PageScratch {
    fn new() -> Self {
        Self {
            dictionary: Vec::new(),
            dirty_slots: Vec::new(),
            probabilities: ProbabilityTable::new(),
        }
    }
}

std::thread_local! {
    static PAGE_SCRATCH: std::cell::RefCell<Option<PageScratch>> =
        const { std::cell::RefCell::new(None) };
}

struct PageScratchGuard {
    scratch: Option<PageScratch>,
    dictionary_len: usize,
    track_dirty: bool,
}

impl PageScratchGuard {
    fn acquire(dictionary_len: usize) -> Self {
        let mut scratch = PAGE_SCRATCH
            .with(|slot| slot.borrow_mut().take())
            .unwrap_or_else(PageScratch::new);
        if scratch.dictionary.len() < dictionary_len {
            scratch.dictionary.resize(dictionary_len, [0u32; 4]);
        }
        scratch.dirty_slots.clear();
        Self {
            scratch: Some(scratch),
            dictionary_len,
            track_dirty: dictionary_len > 0,
        }
    }
}

impl Drop for PageScratchGuard {
    fn drop(&mut self) {
        if let Some(mut scratch) = self.scratch.take() {
            scratch.probabilities.reset();
            if self.dictionary_len > 0 {
                if self.track_dirty {
                    for slot in scratch.dirty_slots.drain(..) {
                        scratch.dictionary[slot as usize] = [0u32; 4];
                    }
                } else {
                    scratch.dictionary[..self.dictionary_len].fill([0u32; 4]);
                    scratch.dirty_slots.clear();
                }
            }
            let _ = PAGE_SCRATCH.try_with(|slot| {
                if let Ok(mut cell) = slot.try_borrow_mut()
                    && cell.is_none()
                {
                    *cell = Some(scratch);
                }
            });
        }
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
    let mut packed = if pages.len() <= 1 || total_bytes < 64 * 1024 {
        pages
            .into_iter()
            .map(|page| {
                let mut buffer = Writer::default();
                encode_page(&mut buffer, page);
                buffer.finish()
            })
            .collect::<Vec<_>>()
    } else {
        terminal_semantics::ordered_work::map_batches(pages, |page| {
            let mut buffer = Writer::default();
            encode_page(&mut buffer, page);
            buffer.finish()
        })
    }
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
        let work = pages
            .into_iter()
            .zip(output.bytes_mut().chunks_mut(PAGE))
            .collect();
        for result in
            terminal_semantics::ordered_work::map_batches(work, |(source, destination)| {
                decode_page(source, destination)?;
                // Compare the canonical parse and endpoint directly against the
                // borrowed input. Reject both truncated and overlong encodings.
                let mut expected = source.iter().copied();
                let mut canonical = true;
                code_page(destination, |byte| {
                    canonical &= expected.next() == Some(byte)
                });
                if !canonical || expected.next().is_some() {
                    return Err(INVALID);
                }
                Ok(())
            })
        {
            result?;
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

fn word(bytes: &[u8], position: usize) -> u64 {
    u64::from_le_bytes(bytes[position..position + 8].try_into().unwrap())
}

fn slots(value: u64, bits: u32) -> [usize; 2] {
    let hash = |key: u64| (key.wrapping_mul(0x9e3779b97f4a7c15) >> (64 - bits)) as usize;
    [hash(value & 0xffff_ffff), hash(value) + (1 << bits)]
}

fn encode_page(writer: &mut Writer, bytes: &[u8]) {
    let mut codes = Vec::new();
    code_page(bytes, |byte| codes.push(byte));
    put(writer, codes.len() as u64);
    writer.bytes(&codes);
}

fn code_page(bytes: &[u8], emit: impl FnMut(u8)) {
    let bits = bytes
        .len()
        .next_power_of_two()
        .trailing_zeros()
        .clamp(4, 17);
    let table_len = 2 << bits;
    let dirty_limit = table_len / 4;
    let mut scratch_guard = PageScratchGuard::acquire(table_len);
    let PageScratchGuard {
        scratch,
        track_dirty,
        ..
    } = &mut scratch_guard;
    let scratch = scratch.as_mut().expect("active page scratch");
    let dictionary = &mut scratch.dictionary[..table_len];
    let dirty_slots = &mut scratch.dirty_slots;
    let mut position = 0;
    let mut literal = 0;
    let mut recent = [1usize, 2, 3, 4];
    let mut codes = Encoder::new(&mut scratch.probabilities, emit);
    let mut last = 0;
    while position + 8 <= bytes.len() {
        let keys = slots(word(bytes, position), bits);
        let mut distance = 1;
        let mut length = 0;
        for candidate in recent {
            if position >= candidate {
                let matched = common(bytes, position, candidate);
                if matched > length {
                    distance = candidate;
                    length = matched;
                }
            }
        }
        for key in keys {
            let entries = &mut dictionary[key];
            if *track_dirty && entries[0] == 0 {
                if dirty_slots.len() < dirty_limit {
                    dirty_slots.push(key as u32);
                } else {
                    *track_dirty = false;
                    dirty_slots.clear();
                }
            }
            for &entry in entries.iter() {
                if entry == 0 || length == MAX_COPY {
                    break;
                }
                let candidate = position + 1 - entry as usize;
                let matched = common(bytes, position, candidate);
                if matched > length + usize::from(length >= 4 && recent.contains(&distance)) {
                    distance = candidate;
                    length = matched;
                }
            }
            entries.rotate_right(1);
            entries[0] = position as u32 + 1;
        }
        if length < 4
            || (length < 32
                && position + 9 <= bytes.len()
                && slots(word(bytes, position + 1), bits).iter().any(|&key| {
                    dictionary[key]
                        .iter()
                        .copied()
                        .take_while(|&entry| entry != 0)
                        .any(|entry| {
                            common(bytes, position + 1, position + 2 - entry as usize) > length + 1
                        })
                }))
        {
            position += 1;
            continue;
        }
        let index = recent.iter().position(|&offset| offset == distance);
        let code = index.unwrap_or(distance + 3);
        recent[..=index.unwrap_or(3)].rotate_right(1);
        recent[0] = distance;
        sequence(
            &mut codes,
            &mut last,
            bytes,
            literal,
            &bytes[literal..position],
            length,
            code,
        );
        position += length;
        literal = position;
        if position + 7 <= bytes.len() {
            for key in slots(word(bytes, position - 1), bits) {
                let entries = &mut dictionary[key];
                if *track_dirty && entries[0] == 0 {
                    if dirty_slots.len() < dirty_limit {
                        dirty_slots.push(key as u32);
                    } else {
                        *track_dirty = false;
                        dirty_slots.clear();
                    }
                }
                entries.rotate_right(1);
                entries[0] = position as u32;
            }
        }
    }
    if literal < bytes.len() {
        sequence(
            &mut codes,
            &mut last,
            bytes,
            literal,
            &bytes[literal..],
            0,
            0,
        );
    }
    codes.finish();
}

// Once a long run has advanced more than 128 input bytes per emitted
// byte, code the token at equal odds. Even a repeated maximum copy then
// spends a byte on its token. The decoder excludes its four lookahead bytes.
fn token_context(last: usize, position: usize, emitted: usize) -> usize {
    if position / 128 > emitted {
        UNIFORM
    } else {
        256 + last
    }
}

fn sequence(
    writer: &mut Encoder<'_, impl FnMut(u8)>,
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
    for (index, &byte) in literals.iter().enumerate() {
        let previous = if start + index == 0 {
            0
        } else {
            bytes[start + index - 1]
        };
        writer.byte(usize::from(previous), byte);
    }
    if length > 0 {
        if extra >= 15 {
            writer.number(COPY_EXCESS, extra - 15);
        }
        writer.number(DISTANCE + 3 * (extra.min(7)), distance);
    }
}

fn decode_page(bytes: &[u8], output: &mut [u8]) -> Result<(), CodecError> {
    let count = output.len();
    let mut position = 0;
    let mut scratch_guard = PageScratchGuard::acquire(0);
    let scratch = scratch_guard.scratch.as_mut().expect("active page scratch");
    let mut reader = Decoder::new(bytes, &mut scratch.probabilities)?;
    let mut recent = [1usize, 2, 3, 4];
    let mut remaining = count;
    let mut last = 0;
    while remaining > 0 {
        let token = reader.byte(token_context(
            last,
            count - remaining,
            bytes.len() - 4 - reader.remaining(),
        ))?;
        last = usize::from(token & 15);
        let mut literals = usize::from(token >> 4);
        if literals == 15 {
            literals += reader.number(LITERAL_EXCESS)?;
        }
        remaining = remaining.checked_sub(literals).ok_or(INVALID)?;
        for _ in 0..literals {
            let previous = if position == 0 {
                0
            } else {
                output[position - 1]
            };
            output[position] = reader.byte(usize::from(previous))?;
            position += 1;
        }
        if remaining == 0 {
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
        recent[..=offset.min(3)].rotate_right(1);
        recent[0] = distance;
        if distance > position || length > MAX_COPY {
            return Err(INVALID);
        }
        let source = position - distance;
        let mut copied = 0;
        while copied < length {
            let chunk = (length - copied).min(distance + copied);
            output.copy_within(source..source + chunk, position);
            position += chunk;
            copied += chunk;
        }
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
        assert_eq!(reader.remaining(), 0);
        Ok(result)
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
}
