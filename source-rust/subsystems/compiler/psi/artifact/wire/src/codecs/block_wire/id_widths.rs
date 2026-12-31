//! The three-byte directory belongs to one machine. Bodies are published
//! before the next wave exists, so later machines cannot widen earlier IDs.
use super::{CodecError, OperationHeader, Reader, ResultFields, Writer};
use terminal_psi::Terminator;

#[derive(Clone, Copy)]
#[repr(u32)]
pub(crate) enum Family {
    Block = 0,
    Edge = 2,
    Value = 4,
    Operation = 6,
    Contract = 8,
    Crossing = 10,
    Place = 12,
    StructuralType = 14,
    Qualification = 16,
}

#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Widths(u32);

impl Widths {
    fn code(self, family: Family) -> u32 {
        (self.0 >> family as u32) & 3
    }

    fn observe(&mut self, family: Family, value: u64) {
        let width = match value {
            0..=0xff => 0,
            0x100..=0xffff => 1,
            0x1_0000..=0xffff_ffff => 2,
            _ => 3,
        };
        let old = self.code(family);
        if width > old {
            self.0 += (width - old) << family as u32;
        }
    }

    pub(super) fn block(&mut self, block: u64, terminator: &Terminator) {
        self.observe(Family::Block, block);
        match terminator {
            Terminator::Jump { edge, target, .. } => {
                self.observe(Family::Edge, edge.get());
                self.observe(Family::Block, target.get());
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                self.observe(Family::Value, condition.get());
                for successor in [when_true, when_false] {
                    self.observe(Family::Edge, successor.edge.get());
                    self.observe(Family::Block, successor.target.get());
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => (),
        }
    }

    pub(super) fn operation(&mut self, header: OperationHeader<'_>) {
        self.observe(Family::Operation, header.id.get());
        if let Some(contract) = header.required_contract {
            self.observe(Family::Contract, contract.get());
        }
        if let Some(crossing) = header.suspension_crossing {
            self.observe(Family::Crossing, crossing.get());
        }
        match header.result {
            ResultFields::Scalar(value) => {
                self.observe(Family::Value, value.id.get());
                self.observe(Family::Qualification, value.qualifications.get());
            }
            ResultFields::Structural(value) => {
                self.observe(Family::Place, value.place.get());
                self.observe(Family::StructuralType, value.structural_type.get());
            }
            ResultFields::Unit => {}
        }
    }

    pub(crate) fn start(self, writer: &mut Writer) -> BodyColumns {
        writer.bytes(&self.0.to_le_bytes()[..3]);
        BodyColumns {
            widths: self,
            ..Default::default()
        }
    }
    pub(crate) fn for_blocks(blocks: &[terminal_psi::Block]) -> Self {
        let mut widths = Self::default();
        for block in blocks {
            widths.block(block.id.get(), &block.terminator);
            for operation in &block.operations {
                widths.operation(operation.into());
            }
        }
        widths
    }
    pub(crate) fn put(self, writer: &mut Writer, family: Family, value: u64) {
        let width = 1usize << self.code(family);
        debug_assert!(value.leading_zeros() as usize >= 64 - 8 * width);
        writer.bytes(&value.to_le_bytes()[..width]);
    }
}

#[derive(Default)]
pub(crate) struct BodyColumns {
    pub(crate) widths: Widths,
    pub(crate) observed: Widths,
    pub(crate) projections: crate::structural_result_wire::ProjectionWindow,
}

impl BodyColumns {
    pub(crate) fn open(reader: &mut Reader<'_>) -> Result<Self, CodecError> {
        let [low, middle, high] = reader.array()?;
        if high > 3 {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(Self {
            widths: Widths(u32::from_le_bytes([low, middle, high, 0])),
            ..Default::default()
        })
    }

    pub(crate) fn finish(&self) -> Result<(), CodecError> {
        if self.widths != self.observed {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(())
    }
}

impl Widths {
    pub(crate) fn read(
        self,
        reader: &mut Reader<'_>,
        observed: &mut Self,
        family: Family,
    ) -> Result<u64, CodecError> {
        let value = match self.code(family) {
            0 => u64::from(reader.u8()?),
            1 => u64::from(reader.u16()?),
            2 => u64::from(reader.u32()?),
            3 => reader.u64()?,
            _ => return Err(CodecError::NonCanonicalEncoding),
        };
        observed.observe(family, value);
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn little_endian_codes_cross_all_native_boundaries() {
        use Family::{Block, Edge, Operation, Qualification, Value};
        let ids = [
            (Block, 255),
            (Edge, 256),
            (Value, 65536),
            (Operation, 1u64 << 32),
            (Qualification, 0),
        ];
        let mut widths = Widths::default();
        for (kind, value) in ids {
            widths.observe(kind, value);
        }
        let mut writer = Writer::default();
        widths.start(&mut writer);
        for (kind, value) in ids {
            widths.put(&mut writer, kind, value);
        }
        let bytes = writer.as_bytes();
        assert_eq!(
            bytes,
            &[0xe4, 0, 0, 255, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
        );
        let mut reader = Reader::new(bytes);
        let mut columns = BodyColumns::open(&mut reader).unwrap();
        for (kind, value) in ids {
            assert_eq!(
                columns
                    .widths
                    .read(&mut reader, &mut columns.observed, kind)
                    .unwrap(),
                value
            );
        }
        columns.finish().unwrap();
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn reject_reserved_truncated_and_nonminimal_directories() {
        for bytes in [&[0, 0, 4][..], &[0, 0]] {
            assert!(BodyColumns::open(&mut Reader::new(bytes)).is_err());
        }
        let mut reader = Reader::new(&[1, 0, 0, 1, 0]);
        let mut columns = BodyColumns::open(&mut reader).unwrap();
        assert_eq!(
            columns
                .widths
                .read(&mut reader, &mut columns.observed, Family::Block)
                .unwrap(),
            1
        );
        assert!(columns.finish().is_err());
        assert!(
            columns
                .widths
                .read(&mut reader, &mut columns.observed, Family::Block)
                .is_err()
        );
    }
}
