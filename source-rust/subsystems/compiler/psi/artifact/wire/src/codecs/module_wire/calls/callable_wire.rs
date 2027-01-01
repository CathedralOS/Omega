// Wire tag codec for `TargetMachineCallable` (local machine vs. boundary machine reference).

use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer};
use super::super::super::super::wire_fields::{Field, Id, wire_enum};
use terminal_psi::TargetMachineCallable;

wire_enum! {
    Callable: TargetMachineCallable, "TargetMachineCallable" {
        1 => Machine(machine: Id),
        2 => Boundary(boundary: Id),
    }
}

// Writing a fixed 1-byte tag and 8-byte `Id` into `Writer` is infallible, so callers that cannot
// fail can skip error propagation.
pub(crate) fn encode_callable(writer: &mut Writer, callable: TargetMachineCallable) {
    let _ = Callable::write(writer, &callable);
}

pub(crate) fn decode_callable(
    reader: &mut Reader<'_>,
) -> Result<TargetMachineCallable, CodecError> {
    Callable::read(reader)
}

/// The declarations column owns a single optional entry. Its callable kind
/// occupies the low two bits and the ID width occupies the next two.
pub(crate) struct Entry;

impl Field<Option<TargetMachineCallable>> for Entry {
    fn write(writer: &mut Writer, entry: &Option<TargetMachineCallable>) -> Result<(), CodecError> {
        let (tag, identity) = match entry {
            None => {
                writer.u8(0);
                return Ok(());
            }
            Some(TargetMachineCallable::Machine(machine)) => (1, machine.get()),
            Some(TargetMachineCallable::Boundary(boundary)) => (2, boundary.get()),
        };
        let width = crate::wire::IdWidth::covering(identity);
        writer.u8(tag | ((width as u8) << 2));
        width.put(writer, identity)
    }

    fn read(reader: &mut Reader<'_>) -> Result<Option<TargetMachineCallable>, CodecError> {
        use crate::wire::IdWidth;
        let tag = reader.u8()?;
        if tag == 0 {
            return Ok(None);
        }
        if tag >= 16 || !matches!(tag & 3, 1 | 2) {
            return Err(CodecError::InvalidTag("Entry", tag));
        }
        let width = IdWidth::from_pair(tag, 2);
        let raw = width.read(reader)?;
        if IdWidth::covering(raw) != width {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(Some(if tag & 3 == 1 {
            TargetMachineCallable::Machine(
                semantic_vocabulary::MachineId::new(raw)
                    .ok_or(CodecError::ZeroIdentity("MachineId"))?,
            )
        } else {
            TargetMachineCallable::Boundary(
                semantic_vocabulary::BoundaryMachineId::new(raw)
                    .ok_or(CodecError::ZeroIdentity("BoundaryMachineId"))?,
            )
        }))
    }
}

#[test]
fn column_entry_requires_a_minimal_nonzero_identity() {
    use semantic_vocabulary::MachineId;
    for (value, tag) in [
        (255, 1),
        (256, 5),
        (65535, 5),
        (65536, 9),
        (u64::from(u32::MAX), 9),
        (1u64 << 32, 13),
        (u64::MAX, 13),
    ] {
        let entry = Some(TargetMachineCallable::Machine(
            MachineId::new(value).unwrap(),
        ));
        let mut writer = Writer::default();
        Entry::write(&mut writer, &entry).unwrap();
        let bytes = writer.as_bytes();
        assert_eq!(bytes[0], tag);
        assert_eq!(Entry::read(&mut Reader::new(bytes)).unwrap(), entry);
        for end in 0..bytes.len() {
            assert!(Entry::read(&mut Reader::new(&bytes[..end])).is_err());
        }
    }
    for invalid in [&[1, 0][..], &[2, 0], &[3, 1], &[5, 255, 0], &[4], &[17, 1]] {
        assert!(Entry::read(&mut Reader::new(invalid)).is_err());
    }
}
