//! Canonical page-local dictionary for repeated structural byte sequences.
//! Each page is independent. Page order, match selection and length codes
//! depend only on the input, including when several workers encode a table.
use crate::{CodecError, LoadAccount, Reader, Writer};

const PAGE: usize = 1 << 20;
const MAX_COPY: usize = 256;
mod interval;
use interval::{Decoder, Encoder};
const INVALID: CodecError = CodecError::NonCanonicalEncoding;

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
    put(writer, bytes.len() as u64);
    let mut pages = bytes.chunks(PAGE);
    if bytes.len() <= 128 {
        writer.bytes(bytes);
        return Ok(());
    }
    if pages.len() <= 1 {
        if let Some(page) = pages.next() {
            encode_page(writer, page);
        }
        return Ok(());
    }
    let workers = std::thread::available_parallelism()
        .map_err(|_| INVALID)?
        .get()
        .min(8);
    std::thread::scope(|scope| {
        while pages.len() > 0 {
            let mut batch = Vec::new();
            for page in pages.by_ref().take(workers) {
                batch.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || {
                            let mut buffer = Writer::default();
                            encode_page(&mut buffer, page);
                            buffer.finish()
                        })
                        .map_err(|_| INVALID)?,
                );
            }
            for worker in batch {
                writer.bytes(&worker.join().map_err(|_| INVALID)?);
            }
        }
        Ok(())
    })
}

pub(crate) fn read(
    reader: &mut Reader<'_>,
    account: &mut LoadAccount,
) -> Result<Vec<u8>, CodecError> {
    let length = size(reader)?;
    account.charge_bytes("expand Psi table", length)?;
    if length <= 128 {
        return Ok(reader.take(length)?.to_vec());
    }
    let mut output = Vec::new();
    while output.len() < length {
        let start = output.len();
        let count = (length - start).min(PAGE);
        let packed = size(reader)?;
        let bytes = reader.take(packed)?;
        if packed < count.div_ceil(256) {
            return Err(INVALID);
        }
        output.try_reserve(count).map_err(|_| INVALID)?;
        decode_page(bytes, &mut output, start, count)?;
        let mut canonical = Writer::default();
        encode_page(&mut canonical, &output[start..]);
        let mut check = Reader::new(canonical.as_bytes());
        if size(&mut check)? != packed || check.take(packed)? != bytes {
            return Err(INVALID);
        }
    }
    Ok(output)
}

fn common(bytes: &[u8], position: usize, distance: usize) -> usize {
    let limit = MAX_COPY.min(bytes.len() - position);
    let mut length = 0;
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
    let bits = bytes
        .len()
        .next_power_of_two()
        .trailing_zeros()
        .clamp(4, 17);
    let mut dictionary = vec![[0u32; 4]; 2 << bits];
    let mut position = 0;
    let mut literal = 0;
    let mut recent = [1usize, 2, 3, 4];
    let mut codes = Encoder::new();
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
                dictionary[key].rotate_right(1);
                dictionary[key][0] = position as u32;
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
    let codes = codes.finish();
    put(writer, codes.len() as u64);
    writer.bytes(&codes);
}

fn sequence(
    writer: &mut Encoder,
    last: &mut usize,
    bytes: &[u8],
    start: usize,
    literals: &[u8],
    length: usize,
    distance: usize,
) {
    let extra = length.saturating_sub(4);
    let token = ((literals.len().min(15) << 4) | extra.min(15)) as u8;
    writer.byte(
        if start / 128 > writer.emitted() {
            302
        } else {
            256 + *last
        },
        token,
    );
    *last = usize::from(token & 15);
    if literals.len() >= 15 {
        writer.number(272, literals.len() - 15);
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
            writer.number(275, extra - 15);
        }
        writer.number(278 + 3 * (extra.min(7)), distance);
    }
}

fn decode_page(
    bytes: &[u8],
    output: &mut Vec<u8>,
    start: usize,
    count: usize,
) -> Result<(), CodecError> {
    let mut reader = Decoder::new(bytes)?;
    let mut recent = [1usize, 2, 3, 4];
    let mut remaining = count;
    let mut last = 0;
    while remaining > 0 {
        let token = reader.byte(
            if (count - remaining) / 128 > bytes.len() - 4 - reader.remaining() {
                302
            } else {
                256 + last
            },
        )?;
        last = usize::from(token & 15);
        let mut literals = usize::from(token >> 4);
        if literals == 15 {
            literals += reader.number(272)?;
        }
        remaining = remaining.checked_sub(literals).ok_or(INVALID)?;
        for _ in 0..literals {
            let previous = if output.len() == start {
                0
            } else {
                output[output.len() - 1]
            };
            output.push(reader.byte(usize::from(previous))?);
        }
        if remaining == 0 {
            break;
        }
        let mut length = 4 + last;
        if last == 15 {
            length += reader.number(275)?;
        }
        remaining = remaining.checked_sub(length).ok_or(INVALID)?;
        let offset = reader.number(278 + 3 * last.min(7))?;
        let distance = if offset < 4 {
            recent[offset]
        } else {
            offset - 3
        };
        recent[..=offset.min(3)].rotate_right(1);
        recent[0] = distance;
        if distance > output.len() - start || length > MAX_COPY {
            return Err(INVALID);
        }
        let source = output.len() - distance;
        let mut copied = 0;
        while copied < length {
            let chunk = (length - copied).min(distance + copied);
            output.extend_from_within(source..source + chunk);
            copied += chunk;
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn expand(bytes: &[u8]) -> Result<Vec<u8>, CodecError> {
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
            assert_eq!(expand(writer.as_bytes()).unwrap(), input[..length]);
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
