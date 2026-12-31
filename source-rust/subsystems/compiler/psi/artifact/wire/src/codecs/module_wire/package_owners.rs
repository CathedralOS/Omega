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

pub(super) fn write(writer: &mut Writer, entries: &[Box<str>]) -> Result<(), CodecError> {
    if entries.first().map(AsRef::as_ref) != Some("") {
        return Err(INVALID);
    }
    let mut owners = Vec::new();
    for value in &entries[1..] {
        if let Some((_, key, _)) = coordinate(value)
            && let Err(position) = owners.binary_search(&key)
        {
            owners.push(key);
            owners[position..].rotate_right(1);
        }
    }
    writer.len("identity", entries.len())?;
    writer.len("package owners", owners.len())?;
    for value in &entries[1..] {
        if let Some((form, key, tail)) = coordinate(value) {
            if value.len() > psi_declaration_encoding::wire::MAX_CONTENT_IDENTITY_BYTES {
                return Err(CodecError::StringTooLong("identity"));
            }
            let owner = owners.binary_search(&key).map_err(|_| INVALID)?;
            writer.u32((form << TAG_SHIFT) | tail.len() as u32);
            writer.u32(owner as u32);
            writer.bytes(tail.as_bytes());
        } else {
            writer.string("identity", value)?;
        }
    }
    for key in owners {
        writer.bytes(&key);
    }
    Ok(())
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    account: &mut crate::LoadAccount,
) -> Result<Vec<String>, CodecError> {
    let count = bounded_count(reader, 4)?;
    let packages = bounded_count(reader, 32)?;
    if packages >= count {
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
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("identity"))?;
    entries.push(String::new());
    for _ in 1..count {
        let header = rows.u32()?;
        let form = header >> TAG_SHIFT;
        let length = (header & ((1 << TAG_SHIFT) - 1)) as usize;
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
        if length + extra > psi_declaration_encoding::wire::MAX_CONTENT_IDENTITY_BYTES {
            return Err(CodecError::StringTooLong("identity"));
        }
        let owner = if form != 0 {
            Some(rows.u32()? as usize)
        } else {
            None
        };
        let tail = std::str::from_utf8(rows.take(length)?)
            .map_err(|_| CodecError::InvalidUtf8("identity"))?;
        if let Some(owner) = owner {
            let key = owners.get(owner).ok_or(INVALID)?;
            // Framing already charged the handle and, once per package, its
            // directory entry. Match the full coordinate size charged by Omega.
            let paid = if used[owner] { 4 } else { 4 + key.len() };
            account.charge_bytes("package coordinates", extra - paid)?;
            used[owner] = true;
            let mut value = String::with_capacity(extra + length);
            value.push_str(prefix);
            for byte in key {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                value.push(HEX[usize::from(byte >> 4)] as char);
                value.push(HEX[usize::from(byte & 15)] as char);
            }
            value.push_str(PATH);
            value.push_str(tail);
            entries.push(value);
        } else {
            if coordinate(tail).is_some() {
                return Err(INVALID);
            }
            entries.push(tail.to_owned());
        }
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
        assert_eq!(bytes.len(), 120);
        assert_eq!(&bytes[..56],b"\x05\0\0\0\x02\0\0\0\x03\0\0\x80\x01\0\0\0X))\x03\0\0\x40\0\0\0\0X))\x03\0\0\xc0\x01\0\0\0Y))\x0b\0\0\0unqualified");
        assert_eq!(&bytes[56..88], &[1; 32]);
        assert_eq!(&bytes[88..], &[0xab; 32]);
        let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
        assert_eq!(read(&mut Reader::new(&bytes), &mut account).unwrap(), names);
        assert_eq!(account.used() + bytes.len() as u64, 364);
        for (offset, value) in [(12, 2), (23, 1), (56, 0xff)] {
            let mut invalid = bytes.clone();
            invalid[offset] = value;
            assert!(decode(&invalid).is_err());
        }
        let mut duplicate = bytes.clone();
        duplicate[56..88].fill(0xab);
        assert!(decode(&duplicate).is_err());
        assert!(decode(&bytes[..119]).is_err());
        let mut literal = Writer::default();
        literal.u32(2);
        literal.u32(0);
        literal.string("identity", &names[1]).unwrap();
        assert!(decode(&literal.finish()).is_err());
    }
}
