//! Package-owned coordinates use one sorted arena per identity column.
//! Its handles are local to this artifact. Keep the path tail byte-exact:
//! it carries the declaration, projections and specialization, not a label.
use super::{CodecError, Reader, Writer};
use psi_declaration_encoding::wire::bounded_count;

const FORMS: [&str; 3] = [
    "nominal(package-owner(32:",
    "side_table::nominal(package-owner(32:",
    "machine side_table::nominal(package-owner(32:",
];
const PATH: &str = "),path(";
const TAG_SHIFT: u32 = 30;
const INVALID: CodecError = CodecError::NonCanonicalEncoding;
type PackageKey = [u8; 32];

fn coordinate(name: &str) -> Option<(u32, PackageKey, &str)> {
    let (form, value) = FORMS.iter().enumerate().find_map(|(index, prefix)| {
        name.strip_prefix(prefix)
            .map(|value| (index as u32 + 1, value))
    })?;
    let tail = value.get(64..)?.strip_prefix(PATH)?;
    let mut owner = [0; 32];
    for (byte, pair) in owner
        .iter_mut()
        .zip(value.as_bytes()[..64].as_chunks::<2>().0)
    {
        *byte = digit(pair[0])? << 4 | digit(pair[1])?;
    }
    Some((form, owner, tail))
}

fn digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

// The 1 MiB identity limit leaves nine bits for the common prefix.
// Compare bytes (including partial UTF-8); only the complete identity is text.
const LENGTH_BITS: u32 = 21;
const LENGTH_MASK: u32 = (1 << LENGTH_BITS) - 1;
const MAX_SHARED: usize = (1 << (TAG_SHIFT - LENGTH_BITS)) - 1;
const INLINE_KEY: &[u8] = b"(32:";
const KEY_BYTES: usize = 68;
const KEY_REF: u8 = 0xff; // cannot occur in a UTF-8 literal

fn shared(previous: &[u8], current: &[u8]) -> usize {
    previous
        .iter()
        .zip(current)
        .take(MAX_SHARED)
        .take_while(|(left, right)| left == right)
        .count()
}

// Lexical key atoms are independent of the surrounding escape depth.
// Never infer a declaration, binding or package membership from their spelling.
fn key_at(bytes: &[u8]) -> Option<PackageKey> {
    let digits = bytes.get(..KEY_BYTES)?.strip_prefix(INLINE_KEY)?;
    let mut key = [0; 32];
    for (byte, pair) in key.iter_mut().zip(digits.as_chunks::<2>().0) {
        *byte = digit(pair[0])? << 4 | digit(pair[1])?;
    }
    Some(key)
}

fn embedded(bytes: &[u8]) -> impl Iterator<Item = (usize, PackageKey)> + '_ {
    bytes
        .iter()
        .enumerate()
        .filter(|(_, byte)| **byte == b'(')
        .filter_map(|(offset, _)| key_at(&bytes[offset..]).map(|key| (offset, key)))
}

fn parts(name: &str) -> (u32, Option<PackageKey>, &[u8]) {
    match coordinate(name) {
        Some((form, key, tail)) => (form, Some(key), tail.as_bytes()),
        None => (0, None, name.as_bytes()),
    }
}

pub(super) fn write(writer: &mut Writer, entries: &[Box<str>]) -> Result<(), CodecError> {
    if entries.first().map(AsRef::as_ref) != Some("") {
        return Err(INVALID);
    }
    let mut owners = Vec::new();
    let mut previous: &[u8] = &[];
    for value in &entries[1..] {
        if value.len() > psi_declaration_encoding::wire::MAX_CONTENT_IDENTITY_BYTES {
            return Err(CodecError::StringTooLong("identity"));
        }
        let (_, direct, tail) = parts(value);
        let suffix = &tail[shared(previous, tail)..];
        for key in direct
            .into_iter()
            .chain(embedded(suffix).map(|(_, key)| key))
        {
            if let Err(position) = owners.binary_search(&key) {
                owners.push(key);
                owners[position..].rotate_right(1);
            }
        }
        previous = tail;
    }
    writer.len("identity", entries.len())?;
    writer.len("package owners", owners.len())?;
    previous = &[];
    for value in &entries[1..] {
        let (form, direct, tail) = parts(value);
        let common = shared(previous, tail);
        previous = tail;
        let suffix = &tail[common..];
        let length = suffix.len() - embedded(suffix).count() * (KEY_BYTES - 5);
        writer.u32((form << TAG_SHIFT) | ((common as u32) << LENGTH_BITS) | length as u32);
        if let Some(key) = direct {
            writer.u32(owners.binary_search(&key).map_err(|_| INVALID)? as u32);
        }
        let mut start = 0;
        for (offset, key) in embedded(suffix) {
            writer.bytes(&suffix[start..offset]);
            writer.bytes(&[KEY_REF]);
            writer.u32(owners.binary_search(&key).map_err(|_| INVALID)? as u32);
            start = offset + KEY_BYTES;
        }
        writer.bytes(&suffix[start..]);
    }
    for key in owners {
        writer.bytes(&key);
    }
    Ok(())
}

struct Directory<'bytes> {
    keys: &'bytes [PackageKey],
    used: &'bytes mut [bool],
    account: &'bytes mut crate::LoadAccount,
}

impl Directory<'_> {
    fn append(
        &mut self,
        target: &mut Vec<u8>,
        owner: usize,
        growth: usize,
    ) -> Result<(), CodecError> {
        let key = self.keys.get(owner).ok_or(INVALID)?;
        let paid = if self.used[owner] { 0 } else { key.len() };
        self.account
            .charge_bytes("package coordinates", growth - paid)?;
        self.used[owner] = true;
        for byte in key {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            target.push(HEX[usize::from(byte >> 4)]);
            target.push(HEX[usize::from(byte & 15)]);
        }
        Ok(())
    }
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    account: &mut crate::LoadAccount,
) -> Result<Vec<String>, CodecError> {
    const LIMIT: usize = psi_declaration_encoding::wire::MAX_CONTENT_IDENTITY_BYTES;
    let count = bounded_count(reader, 4)?;
    let packages = bounded_count(reader, 32)?;
    if count == 0 {
        return Err(INVALID);
    }
    let row_bytes = reader.remaining() - packages * 32;
    if count - 1 > row_bytes / 4 {
        return Err(CodecError::UnexpectedEnd);
    }
    let mut rows = Reader::new(reader.take(row_bytes)?);
    let (owners, _) = reader.take(packages * 32)?.as_chunks::<32>();
    if !owners.windows(2).all(|pair| pair[0] < pair[1]) {
        return Err(INVALID);
    }
    let mut used = vec![false; packages];
    let mut directory = Directory {
        keys: owners,
        used: &mut used,
        account,
    };
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("identity"))?;
    entries.push(String::new());
    let mut previous_start = 0;
    for index in 1..count {
        let header = rows.u32()?;
        let form = header >> TAG_SHIFT;
        let common = ((header >> LENGTH_BITS) as usize) & MAX_SHARED;
        let length = (header & LENGTH_MASK) as usize;
        let previous = &entries[index - 1].as_bytes()[previous_start..];
        let copied = previous.get(..common).ok_or(INVALID)?;
        let prefix = if form == 0 {
            ""
        } else {
            FORMS[form as usize - 1]
        };
        let extra = if form == 0 {
            0
        } else {
            prefix.len() + 64 + PATH.len()
        };
        if length + common + extra > LIMIT {
            return Err(CodecError::StringTooLong("identity"));
        }
        directory
            .account
            .charge_bytes("shared identity path", common)?;
        let mut value = Vec::with_capacity(length + common + extra);
        if form != 0 {
            value.extend_from_slice(prefix.as_bytes());
            directory.append(&mut value, rows.u32()? as usize, extra - 4)?;
            value.extend_from_slice(PATH.as_bytes());
        }
        value.extend_from_slice(copied);
        let mut remaining = rows.take(length)?;
        while !remaining.is_empty() {
            let split = remaining
                .iter()
                .position(|byte| *byte == KEY_REF)
                .unwrap_or(remaining.len());
            let (literal, rest) = remaining.split_at(split);
            if embedded(literal).next().is_some() {
                return Err(INVALID);
            }
            value.extend_from_slice(literal);
            if rest.is_empty() {
                break;
            }
            let mut token = Reader::new(rest);
            token.take(1)?;
            let owner = token.u32()? as usize;
            if value.len() + KEY_BYTES > LIMIT {
                return Err(CodecError::StringTooLong("identity"));
            }
            value.extend_from_slice(INLINE_KEY);
            directory.append(&mut value, owner, KEY_BYTES - 5)?;
            remaining = &rest[5..];
        }
        if value.len() > LIMIT {
            return Err(CodecError::StringTooLong("identity"));
        }
        if shared(previous, &value[extra..]) != common {
            return Err(INVALID);
        }
        let name = String::from_utf8(value).map_err(|_| CodecError::InvalidUtf8("identity"))?;
        if form == 0 && coordinate(&name).is_some() {
            return Err(INVALID);
        }
        previous_start = extra;
        entries.push(name);
    }
    if rows.remaining() != 0 || used.contains(&false) {
        return Err(INVALID);
    }
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn decode(bytes: &[u8]) -> Result<Vec<String>, CodecError> {
        read(
            &mut Reader::new(bytes),
            &mut crate::LoadAccount::open(Default::default(), bytes.len())?,
        )
    }

    #[test]
    fn nested_handles_share_a_directory_even_with_no_direct_rows() {
        let name = r"generic(nominal\(package-owner\(32:abababababababababababababababababababababababababababababababab\)\,path\(core.omg::A\)\),nominal(package-owner(32:0101010101010101010101010101010101010101010101010101010101010101),path(core.omg::B)))";
        let mut writer = Writer::default();
        write(&mut writer, &["".into(), name.into()]).unwrap();
        let mut bytes = writer.finish();
        assert_eq!(&bytes[..121], b"\x02\x00\x00\x00\x02\x00\x00\x00m\x00\x00\x00generic(nominal\\(package-owner\\\xff\x01\x00\x00\x00\\)\\,path\\(core.omg::A\\)\\),nominal(package-owner\xff\x00\x00\x00\x00),path(core.omg::B)))");
        assert_eq!(decode(&bytes).unwrap(), ["", name]);
        bytes[44] = 2;
        assert!(decode(&bytes).is_err());
        // A literal in place of the first handle is not an alternate encoding.
        bytes.splice(43..48, name.as_bytes()[31..99].iter().copied());
        bytes[8] += 63;
        assert!(decode(&bytes).is_err());
    }

    #[test]
    fn shared_prefix_is_maximal_bounded_and_byte_based() {
        let long = "a".repeat(600);
        let names = [
            "".into(),
            "é".into(),
            "ê".into(),
            long.clone().into(),
            format!("{long}z").into(),
        ];
        let mut writer = Writer::default();
        write(&mut writer, &names).unwrap();
        let mut bytes = writer.finish();
        assert_eq!(
            decode(&bytes).unwrap(),
            ["", "é", "ê", &long, &format!("{long}z")]
        );
        assert_eq!(&bytes[14..19], &[1, 0, 32, 0, 0xaa]);
        bytes[16] = 0;
        bytes[14] = 2;
        bytes.splice(18..18, [0xc3]);
        assert!(decode(&bytes).is_err());
        bytes[10] = 32;
        assert!(decode(&bytes).is_err());
    }

    #[test]
    fn package_handles_match_omega_and_restore_exact_coordinates() {
        // Paired with ModuleCatalogTests::test_package_coordinate_handles.
        let names = [
            String::new(),
            format!(
                "side_table::nominal(package-owner(32:{}),path(X))",
                "ab".repeat(32)
            ),
            format!("nominal(package-owner(32:{}),path(X))", "01".repeat(32)),
            format!(
                "machine side_table::nominal(package-owner(32:{}),path(Y))",
                "ab".repeat(32)
            ),
            "unqualified".to_owned(),
        ];
        let mut writer = Writer::default();
        write(&mut writer, &names.clone().map(String::into_boxed_str)).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes.len(), 117);
        assert_eq!(&bytes[..53],b"\x05\0\0\0\x02\0\0\0\x03\0\0\x80\x01\0\0\0X))\0\0\x60\x40\0\0\0\0\x03\0\0\xc0\x01\0\0\0Y))\x0b\0\0\0unqualified");
        assert_eq!(&bytes[53..85], &[1; 32]);
        assert_eq!(&bytes[85..], &[0xab; 32]);
        let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
        assert_eq!(read(&mut Reader::new(&bytes), &mut account).unwrap(), names);
        assert_eq!(account.used() + bytes.len() as u64, 364);
        for (offset, value) in [(12, 2), (23, 1), (53, 0xff)] {
            let mut invalid = bytes.clone();
            invalid[offset] = value;
            assert!(decode(&invalid).is_err());
        }
        let mut duplicate = bytes.clone();
        duplicate[53..85].fill(0xab);
        assert!(decode(&duplicate).is_err());
        assert!(decode(&bytes[..116]).is_err());
        let mut literal = Writer::default();
        literal.u32(2);
        literal.u32(0);
        literal.string("identity", &names[1]).unwrap();
        assert!(decode(&literal.finish()).is_err());
    }
}
