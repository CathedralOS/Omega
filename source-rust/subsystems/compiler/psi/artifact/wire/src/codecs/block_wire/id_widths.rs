//! Per-machine 6-byte uniform ID width directories covering all 24 semantic ID
//! families across `BLOCKS` + `OPERATIONS` and (independently) `MACHINES`.
//! Bodies and parent rows are published one machine at a time before later
//! waves exist, so later machines never widen earlier IDs.
use super::{CodecError, Reader, Writer};
use crate::columns::{BLOCKS, OPERATIONS, Tables};
#[cfg(test)]
use psi_declaration_encoding::id_widths::IdFamily as Family;
pub(crate) use psi_declaration_encoding::id_widths::IdWidths as Widths;

#[derive(Default)]
pub(crate) struct BodyColumns {
    pub(crate) widths: Widths,
    pub(super) operation_ids: Successors,
    pub(super) scalar_ids: Successors,
    pub(crate) projections: crate::structural_result_wire::ProjectionWindow,
}

/// Each machine starts two independent sequences at zero. Only explicitly
/// stored exceptions contribute to the measured width of their ID family.
#[derive(Default)]
pub(super) struct Successors(u64);

impl Successors {
    pub(super) fn advance(&mut self, current: u64) -> bool {
        let sequential = self.0.checked_add(1) == Some(current);
        self.0 = current;
        sequential
    }

    pub(super) fn read<Identity: arena::NumericId + 'static>(
        &mut self,
        reader: &mut Reader<'_>,
        implicit: bool,
        label: &'static str,
    ) -> Result<Identity, CodecError> {
        let identity = if implicit {
            self.0
                .checked_add(1)
                .and_then(Identity::new)
                .ok_or(CodecError::NonCanonicalEncoding)?
        } else {
            reader.id(label)?
        };
        if self.advance(identity.get()) != implicit {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(identity)
    }
}

impl BodyColumns {
    /// Writes the 6-byte body width directory to `tables[BLOCKS]` and attaches
    /// uniform ID emission to both `tables[BLOCKS]` and `tables[OPERATIONS]`.
    pub(crate) fn start_write(tables: &mut Tables<Writer>, widths: Widths) -> Self {
        widths.write_directory(&mut tables[BLOCKS]);
        tables[BLOCKS].set_id_widths(widths);
        tables[OPERATIONS].set_id_widths(widths);
        Self {
            widths,
            ..Self::default()
        }
    }

    /// Restores fixed 8-byte ID emission on `tables[BLOCKS]` and `tables[OPERATIONS]`.
    pub(crate) fn end_write(tables: &mut Tables<Writer>) {
        tables[BLOCKS].clear_id_widths();
        tables[OPERATIONS].clear_id_widths();
    }

    /// Reads the 6-byte body width directory from `tables[BLOCKS]` and attaches
    /// uniform ID decoding to both `tables[BLOCKS]` and `tables[OPERATIONS]`.
    pub(crate) fn open_tables(tables: &mut Tables<Reader<'_>>) -> Result<Self, CodecError> {
        let widths = tables[BLOCKS].open_id_widths()?;
        tables[OPERATIONS].set_id_widths(widths);
        Ok(Self {
            widths,
            ..Self::default()
        })
    }

    /// Verifies that the merged ID widths observed across `tables[BLOCKS]` and
    /// `tables[OPERATIONS]` exactly match the declared directory, then clears
    /// uniform ID decoding on both readers.
    pub(crate) fn finish_tables(&self, tables: &mut Tables<Reader<'_>>) -> Result<(), CodecError> {
        let (_, mut observed) = tables[BLOCKS]
            .take_id_widths()
            .ok_or(CodecError::NonCanonicalEncoding)?;
        let (_, ops_observed) = tables[OPERATIONS]
            .take_id_widths()
            .ok_or(CodecError::NonCanonicalEncoding)?;
        observed.merge(ops_observed);
        if observed != self.widths {
            return Err(CodecError::NonCanonicalEncoding);
        }
        Ok(())
    }

    /// Measures the minimal 24-family body width directory for a block slice by
    /// running the exact body encoder into non-allocating measuring writers.
    pub(crate) fn measure_blocks(blocks: &[terminal_psi::Block]) -> Result<Widths, CodecError> {
        let mut measure: Tables<Writer> = std::array::from_fn(|_| Writer::measuring());
        let mut columns = Self::default();
        for block in blocks {
            super::write_block_row(&mut measure, block, &mut columns)?;
        }
        let [_, _, _, _, blk, ops] = measure;
        let mut widths = blk.finish_measured_widths();
        widths.merge(ops.finish_measured_widths());
        Ok(widths)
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
        widths.write_directory(&mut writer);
        for (kind, value) in ids {
            widths.write_value(&mut writer, kind, value);
        }
        let bytes = writer.as_bytes();
        assert_eq!(
            bytes,
            &[
                0xe4, 0, 0, 0, 0, 0, 255, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0
            ]
        );
        let mut reader = Reader::new(bytes);
        let declared = reader.open_id_widths().unwrap();
        assert_eq!(declared, widths);
        for (kind, value) in ids {
            assert_eq!(reader.read_in_family(kind).unwrap(), value);
        }
        reader.finish_id_widths().unwrap();
        assert_eq!(reader.remaining(), 0);
    }

    #[test]
    fn reject_truncated_unused_and_nonminimal_directories() {
        for truncated in [
            &[][..],
            &[0],
            &[0, 0],
            &[0, 0, 0],
            &[0, 0, 0, 0],
            &[0, 0, 0, 0, 0],
        ] {
            assert!(Reader::new(truncated).open_id_widths().is_err());
        }
        // Unused family (ScalarDomain at bits 46..=47) declaring 2-byte width fails finish_id_widths.
        let mut unused_reader = Reader::new(&[0, 0, 0, 0, 0, 64]);
        unused_reader.open_id_widths().unwrap();
        assert!(unused_reader.finish_id_widths().is_err());

        // Used family declaring 2-byte width for a 1-byte value fails finish_id_widths.
        let mut reader = Reader::new(&[1, 0, 0, 0, 0, 0, 1, 0]);
        reader.open_id_widths().unwrap();
        assert_eq!(reader.read_in_family(Family::Block).unwrap(), 1);
        assert!(reader.finish_id_widths().is_err());

        // Truncated ID payload fails read_in_family.
        let mut short_reader = Reader::new(&[1, 0, 0, 0, 0, 0, 1]);
        short_reader.open_id_widths().unwrap();
        assert!(short_reader.read_in_family(Family::Block).is_err());
    }

    #[test]
    fn boundary_widths_sparse_high_ids_and_zero_sentinels() {
        use psi_declaration_encoding::wire::{decode_optional_id, encode_optional_id};
        use semantic_vocabulary::{
            BlockId, ClaimId, EdgeId, MachineId, ObligationId, PlaceId, ScalarDomainId,
            StructuralFieldId, ValueId,
        };
        let mut measure = Writer::measuring();
        measure.id(BlockId::new(255).unwrap());
        measure.id(EdgeId::new(256).unwrap());
        measure.id(ValueId::new(65_535).unwrap());
        measure.id(PlaceId::new(65_536).unwrap());
        measure.id(MachineId::new(u64::from(u32::MAX)).unwrap());
        measure.id(ObligationId::new(1u64 << 32).unwrap());
        measure.id(ClaimId::new(u64::MAX).unwrap());
        measure.id(ScalarDomainId::new(256).unwrap());
        encode_optional_id::<StructuralFieldId>(&mut measure, None);
        encode_optional_id(&mut measure, Some(StructuralFieldId::new(1).unwrap()));
        measure.id_in_family(Family::Qualification, 0);
        let widths = measure.finish_measured_widths();

        assert_eq!(widths.byte_width(Family::Block), 1);
        assert_eq!(widths.byte_width(Family::Edge), 2);
        assert_eq!(widths.byte_width(Family::Value), 2);
        assert_eq!(widths.byte_width(Family::Place), 4);
        assert_eq!(widths.byte_width(Family::Machine), 4);
        assert_eq!(widths.byte_width(Family::Obligation), 8);
        assert_eq!(widths.byte_width(Family::Claim), 8);
        assert_eq!(widths.byte_width(Family::ScalarDomain), 2);
        assert_eq!(widths.byte_width(Family::StructuralField), 1);
        assert_eq!(widths.byte_width(Family::Qualification), 1);

        let mut writer = Writer::default();
        widths.write_directory(&mut writer);
        writer.set_id_widths(widths);
        writer.id(BlockId::new(255).unwrap());
        writer.id(EdgeId::new(256).unwrap());
        writer.id(ValueId::new(65_535).unwrap());
        writer.id(PlaceId::new(65_536).unwrap());
        writer.id(MachineId::new(u64::from(u32::MAX)).unwrap());
        writer.id(ObligationId::new(1u64 << 32).unwrap());
        writer.id(ClaimId::new(u64::MAX).unwrap());
        writer.id(ScalarDomainId::new(256).unwrap());
        encode_optional_id::<StructuralFieldId>(&mut writer, None);
        encode_optional_id(&mut writer, Some(StructuralFieldId::new(1).unwrap()));
        writer.id_in_family(Family::Qualification, 0);
        writer.clear_id_widths();
        let bytes = writer.finish();

        let mut reader = Reader::new(&bytes);
        reader.open_id_widths().unwrap();
        assert_eq!(reader.id::<BlockId>("block").unwrap().get(), 255);
        assert_eq!(reader.id::<EdgeId>("edge").unwrap().get(), 256);
        assert_eq!(reader.id::<ValueId>("value").unwrap().get(), 65_535);
        assert_eq!(reader.id::<PlaceId>("place").unwrap().get(), 65_536);
        assert_eq!(
            reader.id::<MachineId>("machine").unwrap().get(),
            u64::from(u32::MAX)
        );
        assert_eq!(
            reader.id::<ObligationId>("obligation").unwrap().get(),
            1u64 << 32
        );
        assert_eq!(reader.id::<ClaimId>("claim").unwrap().get(), u64::MAX);
        assert_eq!(
            reader.id::<ScalarDomainId>("scalar_domain").unwrap().get(),
            256
        );
        assert_eq!(
            decode_optional_id::<StructuralFieldId>(&mut reader, "field").unwrap(),
            None
        );
        assert_eq!(
            decode_optional_id::<StructuralFieldId>(&mut reader, "field")
                .unwrap()
                .unwrap()
                .get(),
            1
        );
        assert_eq!(reader.read_in_family(Family::Qualification).unwrap(), 0);
        reader.finish_id_widths().unwrap();
        assert_eq!(reader.remaining(), 0);

        // Zero value for nonzero NumericId fails closed under narrowed ID widths.
        let mut zero_reader = Reader::new(&[0, 0, 0, 0, 0, 0, 0]);
        zero_reader.open_id_widths().unwrap();
        assert!(zero_reader.id::<ValueId>("value").is_err());
    }
}
