//! Machine-local uniform ID width directories shared across `BLOCKS`,
//! `OPERATIONS`, and `MACHINES`. Each of the 24 semantic ID families gets two
//! consecutive bits in a 6-byte little-endian directory (`0 => 1 B`, `1 => 2 B`,
//! `2 => 4 B`, `3 => 8 B`), filling all 48 bits (`bits 0..=47`).

use std::any::TypeId;

use crate::CodecError;
use crate::wire::{Reader, Writer};

/// Encoded byte length of one 24-family uniform ID width directory.
pub const DIRECTORY_BYTES: usize = 6;

/// Upper bound (exclusive) on valid 48-bit directory codes (24 two-bit families).
pub const MAX_DIRECTORY_CODES: u64 = 1u64 << 48;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum IdFamily {
    Block = 0,
    Edge = 2,
    Value = 4,
    Operation = 6,
    Contract = 8,
    Crossing = 10,
    Place = 12,
    StructuralType = 14,
    Qualification = 16,
    Obligation = 18,
    Machine = 20,
    StructuralField = 22,
    StructuralCase = 24,
    StructuralDomain = 26,
    BoundaryMachine = 28,
    Service = 30,
    Claim = 32,
    CallableContract = 34,
    MachineDescriptor = 36,
    ScalarApplication = 38,
    Proposition = 40,
    EvidenceTerm = 42,
    ContentDomain = 44,
    ScalarDomain = 46,
}

impl IdFamily {
    /// Maps a concrete semantic `NumericId` type to its uniform-width family at
    /// compile time. Unmapped hash-valued IDs (such as `CallingSignatureId`)
    /// return `None` and stay fixed 8-byte little-endian.
    #[inline(always)]
    pub fn of<Identity: 'static>() -> Option<Self> {
        let type_id = TypeId::of::<Identity>();
        if type_id == TypeId::of::<semantic_vocabulary::BlockId>() {
            Some(Self::Block)
        } else if type_id == TypeId::of::<semantic_vocabulary::EdgeId>() {
            Some(Self::Edge)
        } else if type_id == TypeId::of::<semantic_vocabulary::ValueId>() {
            Some(Self::Value)
        } else if type_id == TypeId::of::<semantic_vocabulary::OperationId>() {
            Some(Self::Operation)
        } else if type_id == TypeId::of::<semantic_vocabulary::ContractId>() {
            Some(Self::Contract)
        } else if type_id == TypeId::of::<semantic_vocabulary::SuspensionCrossingId>() {
            Some(Self::Crossing)
        } else if type_id == TypeId::of::<semantic_vocabulary::PlaceId>() {
            Some(Self::Place)
        } else if type_id == TypeId::of::<semantic_vocabulary::StructuralTypeId>() {
            Some(Self::StructuralType)
        } else if type_id == TypeId::of::<semantic_vocabulary::ObligationId>() {
            Some(Self::Obligation)
        } else if type_id == TypeId::of::<semantic_vocabulary::MachineId>() {
            Some(Self::Machine)
        } else if type_id == TypeId::of::<semantic_vocabulary::StructuralFieldId>() {
            Some(Self::StructuralField)
        } else if type_id == TypeId::of::<semantic_vocabulary::StructuralCaseId>() {
            Some(Self::StructuralCase)
        } else if type_id == TypeId::of::<semantic_vocabulary::StructuralDomainId>() {
            Some(Self::StructuralDomain)
        } else if type_id == TypeId::of::<semantic_vocabulary::BoundaryMachineId>() {
            Some(Self::BoundaryMachine)
        } else if type_id == TypeId::of::<semantic_vocabulary::ServiceId>() {
            Some(Self::Service)
        } else if type_id == TypeId::of::<semantic_vocabulary::ClaimId>() {
            Some(Self::Claim)
        } else if type_id == TypeId::of::<semantic_vocabulary::CallableContractId>() {
            Some(Self::CallableContract)
        } else if type_id == TypeId::of::<semantic_vocabulary::MachineDescriptorId>() {
            Some(Self::MachineDescriptor)
        } else if type_id == TypeId::of::<semantic_vocabulary::ScalarApplicationId>() {
            Some(Self::ScalarApplication)
        } else if type_id == TypeId::of::<semantic_vocabulary::PropositionId>() {
            Some(Self::Proposition)
        } else if type_id == TypeId::of::<semantic_vocabulary::EvidenceTermId>() {
            Some(Self::EvidenceTerm)
        } else if type_id == TypeId::of::<semantic_vocabulary::ContentDomainId>() {
            Some(Self::ContentDomain)
        } else if type_id == TypeId::of::<semantic_vocabulary::ScalarDomainId>() {
            Some(Self::ScalarDomain)
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn of_id<Identity: 'static>(_id: Identity) -> Option<Self> {
        Self::of::<Identity>()
    }
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct IdWidths(u64);

impl IdWidths {
    #[inline(always)]
    pub const fn raw_codes(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub const fn code(self, family: IdFamily) -> u64 {
        (self.0 >> family as u32) & 3
    }

    #[inline(always)]
    pub const fn byte_width(self, family: IdFamily) -> usize {
        1usize << self.code(family)
    }

    #[inline(always)]
    pub fn observe(&mut self, family: IdFamily, value: u64) {
        let width_code = match value {
            0..=0xff => 0u64,
            0x100..=0xffff => 1u64,
            0x1_0000..=0xffff_ffff => 2u64,
            _ => 3u64,
        };
        let shift = family as u32;
        let previous = (self.0 >> shift) & 3;
        if width_code > previous {
            self.0 += (width_code - previous) << shift;
        }
    }

    /// Merges two observed width directories by taking the elementwise maximum
    /// code across all 24 families.
    #[inline]
    pub fn merge(&mut self, other: Self) {
        let mut shift = 0u32;
        while shift < 48 {
            let left = (self.0 >> shift) & 3;
            let right = (other.0 >> shift) & 3;
            if right > left {
                self.0 += (right - left) << shift;
            }
            shift += 2;
        }
    }

    #[inline]
    pub fn write_directory(self, writer: &mut Writer) {
        debug_assert!(self.0 < MAX_DIRECTORY_CODES);
        writer.bytes(&self.0.to_le_bytes()[..DIRECTORY_BYTES]);
    }

    #[inline]
    pub fn read_directory(reader: &mut Reader<'_>) -> Result<Self, CodecError> {
        let [b0, b1, b2, b3, b4, b5] = reader.array()?;
        Ok(Self(u64::from_le_bytes([b0, b1, b2, b3, b4, b5, 0, 0])))
    }

    #[inline(always)]
    pub fn write_value(self, writer: &mut Writer, family: IdFamily, value: u64) {
        let width = self.byte_width(family);
        debug_assert!(value.leading_zeros() as usize >= 64 - 8 * width);
        writer.bytes(&value.to_le_bytes()[..width]);
    }

    #[inline(always)]
    pub fn read_value(
        self,
        reader: &mut Reader<'_>,
        observed: &mut Self,
        family: IdFamily,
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
    fn directory_encodes_all_boundary_widths_and_rejects_reserved_or_nonminimal() {
        let samples = [
            (IdFamily::Block, 0u64),
            (IdFamily::Edge, 255),
            (IdFamily::Value, 256),
            (IdFamily::Operation, 65_535),
            (IdFamily::Place, 65_536),
            (IdFamily::Machine, u64::from(u32::MAX)),
            (IdFamily::Obligation, 1u64 << 32),
            (IdFamily::ContentDomain, u64::MAX),
            (IdFamily::ScalarDomain, 256),
        ];
        let mut widths = IdWidths::default();
        for (family, value) in samples {
            widths.observe(family, value);
        }
        assert_eq!(widths.byte_width(IdFamily::Block), 1);
        assert_eq!(widths.byte_width(IdFamily::Edge), 1);
        assert_eq!(widths.byte_width(IdFamily::Value), 2);
        assert_eq!(widths.byte_width(IdFamily::Operation), 2);
        assert_eq!(widths.byte_width(IdFamily::Place), 4);
        assert_eq!(widths.byte_width(IdFamily::Machine), 4);
        assert_eq!(widths.byte_width(IdFamily::Obligation), 8);
        assert_eq!(widths.byte_width(IdFamily::ContentDomain), 8);
        assert_eq!(widths.byte_width(IdFamily::ScalarDomain), 2);

        let mut writer = Writer::default();
        widths.write_directory(&mut writer);
        for (family, value) in samples {
            widths.write_value(&mut writer, family, value);
        }
        let encoded = writer.finish();
        assert_eq!(
            encoded.len(),
            DIRECTORY_BYTES + 1 + 1 + 2 + 2 + 4 + 4 + 8 + 8 + 2
        );

        let mut reader = Reader::new(&encoded);
        let decoded_widths = IdWidths::read_directory(&mut reader).unwrap();
        assert_eq!(decoded_widths, widths);
        let mut observed = IdWidths::default();
        for (family, expected) in samples {
            assert_eq!(
                decoded_widths
                    .read_value(&mut reader, &mut observed, family)
                    .unwrap(),
                expected
            );
        }
        assert_eq!(observed, decoded_widths);
        assert_eq!(reader.remaining(), 0);

        // Reject truncation.
        assert!(IdWidths::read_directory(&mut Reader::new(&[0, 0, 0, 0, 0])).is_err());
    }
}
