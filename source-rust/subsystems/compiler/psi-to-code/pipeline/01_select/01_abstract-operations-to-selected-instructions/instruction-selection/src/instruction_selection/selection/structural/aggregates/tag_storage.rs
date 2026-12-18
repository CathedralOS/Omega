// Case-tag byte-chunking and little-endian load/mask helpers for 1..=8 byte sum discriminants.

use super::super::{
    Builder, IntegerValue, PlaceId, SelectedInstructionError, SelectedInstructionKind as Kind,
    SelectedInstructionProvenance, VirtualRegisterId, displaced_memory_pointer, invalid,
    runtime_address, transport_register,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural_case::register;
use legalized_operations::LegalizedRuntimeIndexOperand;
use selected_instructions::SelectedMemoryAccessOrigin;

// Greedily splits a 1..=8 byte tag width into the largest power-of-two loads/stores (e.g., 6 -> 4 + 2)
// so non-power-of-two tags never read or write past the layout's exact tag extent.
pub(crate) fn chunks(
    width: u32,
) -> Result<impl Iterator<Item = (u32, u32)>, SelectedInstructionError> {
    if !(1..=8).contains(&width) {
        return Err(invalid());
    }
    let mut start = 0u32;
    Ok(std::iter::from_fn(move || {
        let remaining = width - start;
        if remaining == 0 {
            return None;
        }
        let size = remaining.ilog2();
        let count = 1 << size;
        let at = start;
        start += count;
        Some((at, count))
    }))
}

pub(crate) struct TagRead<'a> {
    pub place: PlaceId,                              // Sum place owning the tag bytes.
    pub offset: u32,                                 // Byte offset of the tag within `place`.
    pub width: u32, // Exact tag width in bytes (must be in `1..=8`).
    pub indices: &'a [LegalizedRuntimeIndexOperand], // Runtime array indices carried into memory-footprint tracking.
    pub origin: SelectedMemoryAccessOrigin, // Instruction or terminator origin for memory-access records.
    pub provenance: SelectedInstructionProvenance, // Provenance attached to emitted loads and bit-assembly ops.
}

impl TagRead<'_> {
    pub(crate) fn read_memory(
        &self,
        builder: &mut Builder<'_>,
        pointer: VirtualRegisterId,
        observed: bool,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let mut assembled = None;
        for (start, width) in chunks(self.width)? {
            let at = self.offset.checked_add(start).ok_or_else(invalid)?;
            let (base, displacement) = displaced_memory_pointer(
                builder,
                self.place,
                pointer,
                at,
                width,
                self.provenance.clone(),
            )?;
            let register_bits = if observed && width == self.width {
                (width * 8) as u16
            } else {
                64
            };
            let part = register(builder, self.place, at, register_bits, observed)?;
            runtime_address::footprint_at_origin(
                builder,
                self.origin,
                self.place,
                at,
                width,
                self.indices,
                runtime_address::Written::None,
            )?;
            let (kind, key) = match width {
                1 => (
                    Kind::Load8 {
                        byte_offset: displacement,
                    },
                    builder.constraints.keys.load8,
                ),
                2 => (
                    Kind::Load16 {
                        byte_offset: displacement,
                    },
                    builder.constraints.keys.load16,
                ),
                4 => (
                    Kind::Load32 {
                        byte_offset: displacement,
                    },
                    builder.constraints.keys.load32,
                ),
                8 => (
                    Kind::Load64 {
                        byte_offset: displacement,
                    },
                    builder.constraints.keys.load64,
                ),
                _ => return Err(invalid()),
            };
            builder.emit(
                kind,
                key.ok_or_else(invalid)?,
                &[base, part],
                self.provenance.clone(),
            )?;
            assembled = Some(if let Some(lower) = assembled {
                let count = transport_register(builder, self.place, at)?;
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(u128::from(start * 8)),
                    count,
                    self.provenance.clone(),
                )?;
                let shifted = self.binary(builder, Kind::WrappingShiftLeftI64, part, count)?;
                self.binary(builder, Kind::BitwiseOrI64, lower, shifted)?
            } else {
                part
            });
        }
        assembled.ok_or_else(invalid)
    }

    pub(crate) fn low_bits(
        &self,
        builder: &mut Builder<'_>,
        input: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let extension = match self.width {
            1 => Kind::ZeroExtendU8,
            2 => Kind::ZeroExtendU16,
            4 => Kind::ZeroExtendU32,
            8 => Kind::CopyI64,
            3 | 5..=7 => {
                let mask = (1u64 << (8 * self.width)) - 1;
                let register = transport_register(builder, self.place, self.offset)?;
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(u128::from(mask)),
                    register,
                    self.provenance.clone(),
                )?;
                return self.binary(builder, Kind::BitwiseAndI64, input, register);
            }
            _ => return Err(invalid()),
        };
        let result = transport_register(builder, self.place, self.offset)?;
        builder.emit(
            extension,
            builder.constraints.keys.copy_i64,
            &[input, result],
            self.provenance.clone(),
        )?;
        Ok(result)
    }

    fn binary(
        &self,
        builder: &mut Builder<'_>,
        kind: Kind,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let result = transport_register(builder, self.place, self.offset)?;
        let key = builder.word_binary_constraint(kind)?;
        builder.emit_integer(kind, key, &[left, right, result], self.provenance.clone())?;
        Ok(result)
    }
}
