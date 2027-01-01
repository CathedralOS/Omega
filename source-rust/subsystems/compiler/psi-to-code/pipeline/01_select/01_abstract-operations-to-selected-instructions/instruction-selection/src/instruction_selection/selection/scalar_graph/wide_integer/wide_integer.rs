// We lower `65..=4096`-bit multiword fixed integers across arithmetic,
// bitwise ops, shifts, mixed-width comparisons, conversions, memory loads/
// stores, and calling-convention transport.
//
// Every wide SSA value owns an 8-byte-aligned `LocalStorageSlotId::WideScalar`
// stack slot of `ceil(W / 64) * 8` bytes holding little-endian 64-bit limbs
// (zero hidden heap allocation). For 128-bit values, straight-line arithmetic
// within a single selected block also caches the two 64-bit words in a
// `RegisterPair` so chained operations skip round-tripping through the slot.
//
// Canonicalization invariant: whenever `W % 64 != 0`, the top limb (`limbs - 1`)
// always has bits `W % 64 .. 64` zero-extended for unsigned `u<W>` and
// sign-extended from bit `(W % 64) - 1` for signed `i<W>`. Every producer
// restores this invariant via `canonicalize_top_limb`, and comparisons,
// sign extraction, and overflow checks rely on it.

// 64-bit and narrower scalars stay in `arithmetic::integer_arithmetic` and
// `arithmetic::integer_conversion`. 128-bit atomic compare-exchange lives in
// `memory::atomic_access` and reuses `WideEmitter` only to unpack/repack its
// two 64-bit limbs.

use super::{
    Builder, IntegerSign, LegalizedScalarInstructionKind, LocalStorageSlotId,
    SelectedInstructionKind, SelectedInstructionProvenance, ValueId, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, operation_control, operation_provenance,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::{FrameStorageSlotId, SelectedInstructionId, SelectedLocalStorageSlot};
use semantic_vocabulary::{
    ClosedIntegerType, ClosedScalarType, IntegerType, IntegerValue, ScalarType,
};

pub(crate) mod abi;
pub(crate) mod arithmetic;
pub(crate) mod shifts_compare_convert;
pub(crate) mod storage;

pub(crate) fn is_wide_integer(scalar: ClosedScalarType) -> Option<ClosedIntegerType> {
    match scalar {
        ClosedScalarType::Integer(integer)
            if integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
                && integer.bits() > 64 =>
        {
            Some(integer)
        }
        ClosedScalarType::UnsizedBoolean
        | ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::Integer(_)
        | ClosedScalarType::IeeeFloat(_)
        | ClosedScalarType::Callable(_) => None,
    }
}

pub(crate) fn limbs(integer: ClosedIntegerType) -> u32 {
    u32::from(integer.bits().div_ceil(64))
}

pub(crate) fn slot_bytes(integer: ClosedIntegerType) -> u32 {
    limbs(integer) * 8
}

pub(crate) fn mem_bytes(integer: ClosedIntegerType) -> u32 {
    u32::from(integer.bits().div_ceil(8))
}

pub(crate) fn ensure_wide_slot(
    builder: &mut Builder<'_>,
    value: ValueId,
    integer: ClosedIntegerType,
) -> LocalStorageSlotId {
    let slot = LocalStorageSlotId::WideScalar { value };
    let byte_size = slot_bytes(integer);
    if !builder
        .transport
        .local_slots
        .iter()
        .any(|existing| existing.id == slot)
    {
        builder
            .transport
            .local_slots
            .push(SelectedLocalStorageSlot {
                id: slot,
                byte_size,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::WideIntegerHome,
            });
    }
    slot
}

pub(crate) fn alloc_scratch_slot(
    builder: &mut Builder<'_>,
    operation: semantic_vocabulary::OperationId,
    slot_index: u32,
    byte_size: u32,
) -> LocalStorageSlotId {
    let slot = LocalStorageSlotId::WideScratch {
        operation,
        slot: slot_index,
    };
    if !builder
        .transport
        .local_slots
        .iter()
        .any(|existing| existing.id == slot)
    {
        builder
            .transport
            .local_slots
            .push(SelectedLocalStorageSlot {
                id: slot,
                byte_size: byte_size.max(8),
                alignment: 8,
                reason: selected_instructions::StackSlotReason::WideIntegerHome,
            });
    }
    slot
}

pub(crate) fn u64_closed_type() -> Result<ClosedScalarType, SelectedInstructionError> {
    semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
        .map(ClosedScalarType::Integer)
        .map_err(|_| SelectedInstructionError::custody())
}

pub(crate) fn scratch_u64_reg(
    builder: &mut Builder<'_>,
    tag: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(super::next_index(builder.registers.len())?);
    let instruction = SelectedInstructionId(super::next_index(builder.instructions.len())?);
    builder.registers.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64)
                .map_err(|_| SelectedInstructionError::custody())?,
        ),
        class: builder.class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand: tag as u16,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

// Each SSA value has one definition. Restrict pair reuse to its own
// selected block so a scratch register never becomes an edge argument.
#[derive(Clone, Copy)]
pub(crate) struct RegisterPair {
    value: ValueId,
    block: selected_instructions::SelectedBlockId, // Pair is only valid while emitting in this block.
    words: [VirtualRegisterId; 2],                 // `[low64, high64]` little-endian register pair.
    extension: Option<IntegerSign>, // Known sign/zero extension from 64 bits so 128-bit multiply can skip cross-products.
}
impl super::KeyedByValueId for RegisterPair {
    fn value_id(&self) -> ValueId {
        self.value
    }
}

pub(crate) struct WideEmitter<'a, 'b> {
    pub(crate) builder: &'a mut Builder<'b>,
    pub(crate) row: &'a EmissionRow<'a>,
    pub(crate) provenance: SelectedInstructionProvenance, // Work settlements are cleared after the first emitted instruction.
    pub(crate) next_scratch_slot: u32, // Monotonic per-operation index for `LocalStorageSlotId::WideScratch`.
    pub(crate) next_scratch_tag: u32, // Wrapping operand tag for `InstructionScratch` virtual registers.
}

impl<'a, 'b> WideEmitter<'a, 'b> {
    pub(crate) fn new(
        builder: &'a mut Builder<'b>,
        row: &'a EmissionRow<'a>,
        values: Vec<ValueId>,
    ) -> Self {
        Self {
            builder,
            row,
            provenance: operation_provenance(row, values),
            next_scratch_slot: 0,
            next_scratch_tag: 0,
        }
    }

    pub(crate) fn take_provenance(&mut self) -> SelectedInstructionProvenance {
        let prov = self.provenance.clone();
        self.provenance.clear_work();
        prov
    }

    pub(crate) fn reg(&mut self) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let tag = self.next_scratch_tag;
        self.next_scratch_tag = self.next_scratch_tag.wrapping_add(1);
        scratch_u64_reg(self.builder, tag)
    }

    pub(crate) fn bool_reg(&mut self) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let tag = self.next_scratch_tag;
        self.next_scratch_tag = self.next_scratch_tag.wrapping_add(1);
        let id = VirtualRegisterId(super::next_index(self.builder.registers.len())?);
        let instruction =
            SelectedInstructionId(super::next_index(self.builder.instructions.len())?);
        self.builder.registers.push(VirtualRegister {
            id,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            class: self.builder.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: tag as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        Ok(id)
    }

    pub(crate) fn const_u64(
        &mut self,
        bits: u64,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let destination = self.reg()?;
        let prov = self.take_provenance();
        self.builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(bits)),
            destination,
            prov,
        )?;
        Ok(destination)
    }

    fn pair(&self, value: ValueId) -> Option<RegisterPair> {
        let pair = self.builder.wide_pairs.get(value)?;
        (pair.block == self.builder.open_block?.id).then_some(pair)
    }
    fn remember_pair(
        &mut self,
        value: ValueId,
        words: [VirtualRegisterId; 2],
        extension: Option<IntegerSign>,
    ) {
        if let Some(block) = self.builder.open_block {
            self.builder.wide_pairs.push(RegisterPair {
                value,
                block: block.id,
                words,
                extension,
            });
        }
    }
    fn pair_input(
        &mut self,
        value: ValueId,
        pointer_register: VirtualRegisterId,
    ) -> Result<[VirtualRegisterId; 2], SelectedInstructionError> {
        if let Some(pair) = self.pair(value) {
            return Ok(pair.words);
        }
        Ok([
            self.load_u64(pointer_register, 0)?,
            self.load_u64(pointer_register, 8)?,
        ])
    }
    fn pair_output(
        &mut self,
        value: ValueId,
        pointer_register: VirtualRegisterId,
        low_register: VirtualRegisterId,
        high_register: VirtualRegisterId,
    ) -> Result<(), SelectedInstructionError> {
        self.store_u64(pointer_register, 0, low_register)?;
        self.store_u64(pointer_register, 8, high_register)?;
        self.remember_pair(value, [low_register, high_register], None);
        Ok(())
    }

    pub(crate) fn slot_addr(
        &mut self,
        slot: LocalStorageSlotId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let destination = self.reg()?;
        let prov = self.take_provenance();
        self.builder
            .emit_frame_address(FrameStorageSlotId::Local(slot), destination, prov)?;
        Ok(destination)
    }

    pub(crate) fn alloc_scratch(
        &mut self,
        byte_size: u32,
    ) -> Result<(LocalStorageSlotId, VirtualRegisterId), SelectedInstructionError> {
        let slot_index = self.next_scratch_slot;
        self.next_scratch_slot += 1;
        let slot = alloc_scratch_slot(self.builder, self.row.operation, slot_index, byte_size);
        let address = self.slot_addr(slot)?;
        Ok((slot, address))
    }

    pub(crate) fn bin(
        &mut self,
        kind: SelectedInstructionKind,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let destination = self.reg()?;
        let prov = self.take_provenance();
        let key = self.builder.word_binary_constraint(kind)?;
        self.builder
            .emit_integer(kind, key, &[left, right, destination], prov)?;
        Ok(destination)
    }

    pub(crate) fn not(
        &mut self,
        input: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let destination = self.reg()?;
        let prov = self.take_provenance();
        let key = self.builder.constraints.copy_i64;
        self.builder.emit_integer(
            SelectedInstructionKind::BitwiseNotI64,
            key,
            &[input, destination],
            prov,
        )?;
        Ok(destination)
    }

    pub(crate) fn cmp(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
        materialize: SelectedInstructionKind,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let prov = self.take_provenance();
        self.builder.emit(
            SelectedInstructionKind::CompareI64,
            self.builder.constraints.compare_i64,
            &[left, right],
            prov,
        )?;
        let destination = self.bool_reg()?;
        let prov = self.take_provenance();
        self.builder.emit(
            materialize,
            self.builder.constraints.materialize_boolean,
            &[destination],
            prov,
        )?;
        Ok(destination)
    }

    pub(crate) fn eq(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.cmp(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanEqual,
        )
    }

    pub(crate) fn ne(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let eq = self.eq(left, right)?;
        let one = self.const_u64(1)?;
        self.bin(SelectedInstructionKind::BitwiseXorI64, eq, one)
    }

    pub(crate) fn ult(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.cmp(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
        )
    }

    pub(crate) fn ule(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.cmp(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
        )
    }

    pub(crate) fn slt(
        &mut self,
        left: VirtualRegisterId,
        right: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        self.cmp(
            left,
            right,
            SelectedInstructionKind::MaterializeBooleanI64LessThan,
        )
    }

    pub(crate) fn load_u64(
        &mut self,
        pointer_register: VirtualRegisterId,
        byte_offset: u32,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let destination = self.reg()?;
        let prov = self.take_provenance();
        self.builder
            .emit_load64(byte_offset, pointer_register, destination, prov)?;
        Ok(destination)
    }

    pub(crate) fn store_u64(
        &mut self,
        pointer_register: VirtualRegisterId,
        byte_offset: u32,
        value_register: VirtualRegisterId,
    ) -> Result<(), SelectedInstructionError> {
        let prov = self.take_provenance();
        self.builder
            .emit_store(byte_offset, 8, pointer_register, value_register, prov)
    }

    pub(crate) fn elem_ptr(
        &mut self,
        base: VirtualRegisterId,
        limb_index: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let three = self.const_u64(3)?;
        let byte_off = self.bin(
            SelectedInstructionKind::WrappingShiftLeftI64,
            limb_index,
            three,
        )?;
        self.bin(SelectedInstructionKind::WrappingAddI64, base, byte_off)
    }

    pub(crate) fn load_limb(
        &mut self,
        base: VirtualRegisterId,
        limb_index: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let pointer_register = self.elem_ptr(base, limb_index)?;
        self.load_u64(pointer_register, 0)
    }

    pub(crate) fn store_limb(
        &mut self,
        base: VirtualRegisterId,
        limb_index: VirtualRegisterId,
        value_register: VirtualRegisterId,
    ) -> Result<(), SelectedInstructionError> {
        let pointer_register = self.elem_ptr(base, limb_index)?;
        self.store_u64(pointer_register, 0, value_register)
    }

    /// Canonicalize the top limb of `dst_ptr` according to `integer.bits()` and `integer.sign()`.
    pub(crate) fn canonicalize_top_limb(
        &mut self,
        destination_pointer: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<(), SelectedInstructionError> {
        let remainder_bits = integer.bits() % 64;
        if remainder_bits == 0 {
            return Ok(());
        }
        let top_offset = (limbs(integer) - 1) * 8;
        let top = self.load_u64(destination_pointer, top_offset)?;
        let normalized = if integer.sign() == IntegerSign::Unsigned {
            let mask = self.const_u64((1u64 << remainder_bits) - 1)?;
            self.bin(SelectedInstructionKind::BitwiseAndI64, top, mask)?
        } else {
            let shift = self.const_u64(u64::from(64 - remainder_bits))?;
            let shl = self.bin(SelectedInstructionKind::WrappingShiftLeftI64, top, shift)?;
            self.bin(SelectedInstructionKind::WrappingShiftRightI64, shl, shift)?
        };
        self.store_u64(destination_pointer, top_offset, normalized)
    }

    /// Returns `0` for unsigned or non-negative signed, `!0u64` for negative signed.
    pub(crate) fn sign_ext_word(
        &mut self,
        source_pointer: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        if integer.sign() == IntegerSign::Unsigned {
            return self.const_u64(0);
        }
        let top_offset = (limbs(integer) - 1) * 8;
        let top = self.load_u64(source_pointer, top_offset)?;
        let c63 = self.const_u64(63)?;
        self.bin(SelectedInstructionKind::WrappingShiftRightI64, top, c63)
    }

    /// Returns `0` or `1`: the sign bit of `integer` (always `0` for unsigned).
    pub(crate) fn sign_bit(
        &mut self,
        source_pointer: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        if integer.sign() == IntegerSign::Unsigned {
            return self.const_u64(0);
        }
        let top_offset = (limbs(integer) - 1) * 8;
        let top = self.load_u64(source_pointer, top_offset)?;
        let c63 = self.const_u64(63)?;
        self.bin(SelectedInstructionKind::WrappingShiftRightU64, top, c63)
    }

    /// Copy `count` 64-bit limbs from `src_ptr` to `dst_ptr` using a loop.
    pub(crate) fn copy_limbs(
        &mut self,
        source_pointer: VirtualRegisterId,
        destination_pointer: VirtualRegisterId,
        count: u32,
    ) -> Result<(), SelectedInstructionError> {
        if count <= 2 {
            for limb_index in 0..count {
                let value = self.load_u64(source_pointer, 8 * limb_index)?;
                self.store_u64(destination_pointer, 8 * limb_index, value)?;
            }
            return Ok(());
        }
        let (_, index_pointer) = self.alloc_scratch(8)?;
        let zero = self.const_u64(0)?;
        self.store_u64(index_pointer, 0, zero)?;
        let row = self.row;
        let prov = self.provenance.clone();
        operation_control::while_nonzero(
            self.builder,
            row,
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(index_pointer, 0)?;
                let limit = sub_emitter.const_u64(u64::from(count))?;
                sub_emitter.ult(limb_index, limit)
            },
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(index_pointer, 0)?;
                let limb_value = sub_emitter.load_limb(source_pointer, limb_index)?;
                sub_emitter.store_limb(destination_pointer, limb_index, limb_value)?;
                let one = sub_emitter.const_u64(1)?;
                let next_i =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(index_pointer, 0, next_i)
            },
        )
    }

    /// Fill limbs `[start..end)` of `dst_ptr` with `fill_val`.
    pub(crate) fn fill_limbs(
        &mut self,
        destination_pointer: VirtualRegisterId,
        start: u32,
        end: u32,
        fill_val: VirtualRegisterId,
    ) -> Result<(), SelectedInstructionError> {
        if end.saturating_sub(start) <= 2 {
            for limb_index in start..end {
                self.store_u64(destination_pointer, 8 * limb_index, fill_val)?;
            }
            return Ok(());
        }
        let (_, index_pointer) = self.alloc_scratch(8)?;
        let start_register = self.const_u64(u64::from(start))?;
        self.store_u64(index_pointer, 0, start_register)?;
        let row = self.row;
        let prov = self.provenance.clone();
        operation_control::while_nonzero(
            self.builder,
            row,
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(index_pointer, 0)?;
                let limit = sub_emitter.const_u64(u64::from(end))?;
                sub_emitter.ult(limb_index, limit)
            },
            |builder| {
                let mut sub_emitter = WideEmitter::sub(builder, row, prov.clone(), 0);
                let limb_index = sub_emitter.load_u64(index_pointer, 0)?;
                sub_emitter.store_limb(destination_pointer, limb_index, fill_val)?;
                let one = sub_emitter.const_u64(1)?;
                let next_i =
                    sub_emitter.bin(SelectedInstructionKind::WrappingAddI64, limb_index, one)?;
                sub_emitter.store_u64(index_pointer, 0, next_i)
            },
        )
    }

    /// Write the minimum value of `integer` into `dst_ptr`.
    pub(crate) fn write_min(
        &mut self,
        destination_pointer: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<(), SelectedInstructionError> {
        let limb_count = limbs(integer);
        let zero = self.const_u64(0)?;
        self.fill_limbs(destination_pointer, 0, limb_count, zero)?;
        if integer.sign() == IntegerSign::Signed {
            let remainder_bits = integer.bits() % 64;
            let top = if remainder_bits == 0 {
                1u64 << 63
            } else {
                // Canonical sign-extended -2^(rem-1) in 64-bit word.
                !((1u64 << (remainder_bits - 1)) - 1)
            };
            let top_register = self.const_u64(top)?;
            self.store_u64(destination_pointer, (limb_count - 1) * 8, top_register)?;
        }
        Ok(())
    }

    /// Write the maximum value of `integer` into `dst_ptr`.
    pub(crate) fn write_max(
        &mut self,
        destination_pointer: VirtualRegisterId,
        integer: ClosedIntegerType,
    ) -> Result<(), SelectedInstructionError> {
        let limb_count = limbs(integer);
        let ones = self.const_u64(u64::MAX)?;
        self.fill_limbs(destination_pointer, 0, limb_count.saturating_sub(1), ones)?;
        let remainder_bits = integer.bits() % 64;
        let top = if integer.sign() == IntegerSign::Unsigned {
            if remainder_bits == 0 {
                u64::MAX
            } else {
                (1u64 << remainder_bits) - 1
            }
        } else if remainder_bits == 0 {
            i64::MAX as u64
        } else {
            (1u64 << (remainder_bits - 1)) - 1
        };
        let top_register = self.const_u64(top)?;
        self.store_u64(destination_pointer, (limb_count - 1) * 8, top_register)
    }

    /// Trap if `condition_is_bad != 0` (i.e. require `condition_is_bad == 0`).
    pub(crate) fn trap_if_nonzero(
        &mut self,
        condition_is_bad: VirtualRegisterId,
    ) -> Result<(), SelectedInstructionError> {
        let zero = self.const_u64(0)?;
        let ok = self.eq(condition_is_bad, zero)?;
        operation_control::require_nonzero(self.builder, self.row, ok)
    }

    pub(crate) fn sub(
        builder: &'a mut Builder<'b>,
        row: &'a EmissionRow<'a>,
        mut provenance: SelectedInstructionProvenance,
        next_scratch_tag: u32,
    ) -> Self {
        provenance.clear_work();
        Self {
            builder,
            row,
            provenance,
            next_scratch_slot: 0,
            next_scratch_tag,
        }
    }
}

/// Returns `Ok(true)` if `operation` was lowered as a wide-integer operation
/// (either producing a wide result or consuming wide operands for a narrow
/// result such as comparison or narrowing conversion).
pub(crate) fn try_emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let Some(result) = operation.result else {
        return Ok(false);
    };
    let result_wide = is_wide_integer(result.scalar_type);

    match operation.payload() {
        LegalizedScalarInstructionKind::Call(_) => return Err(SelectedInstructionError::custody()),
        LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. } => {
            if let Some(integer) = result_wide {
                storage::emit_wide_read(source, operation, integer, builder)?;
                return Ok(true);
            }
            return Ok(false);
        }
        LegalizedScalarInstructionKind::ElementViewRead { .. } => {
            if let Some(integer) = result_wide {
                storage::emit_wide_element_read(source, operation, integer, builder)?;
                return Ok(true);
            }
            return Ok(false);
        }
        LegalizedScalarInstructionKind::Compare {
            predicate,
            left,
            right,
            ..
        } => {
            if builder.resolve_wide(*left).is_some() || builder.resolve_wide(*right).is_some() {
                let out = shifts_compare_convert::emit_compare(
                    operation, *predicate, *left, *right, result, builder,
                )?;
                builder.definitions.push((
                    result.value,
                    out,
                    result.definition_site,
                    result.scalar_type,
                ));
                return Ok(true);
            }
            return Ok(false);
        }
        LegalizedScalarInstructionKind::IntegerWiden { operand, .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { operand, .. } => {
            let source_wide = builder.resolve_wide(*operand).is_some();
            if result_wide.is_some() || source_wide {
                shifts_compare_convert::emit_convert_with_policy(
                    operation,
                    *operand,
                    arithmetic::WidePolicy::Exact,
                    result,
                    builder,
                )?;
                return Ok(true);
            }
            return Ok(false);
        }
        LegalizedScalarInstructionKind::TrappingConvert { operand, .. } => {
            let source_wide = builder.resolve_wide(*operand).is_some();
            if result_wide.is_some() || source_wide {
                shifts_compare_convert::emit_convert_with_policy(
                    operation,
                    *operand,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    builder,
                )?;
                return Ok(true);
            }
            return Ok(false);
        }
        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
        | LegalizedScalarInstructionKind::MachineAddress { .. }
        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
        | LegalizedScalarInstructionKind::FxState { .. }
        | LegalizedScalarInstructionKind::RegisterAccess { .. }
        | LegalizedScalarInstructionKind::PortWrite { .. }
        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
        | LegalizedScalarInstructionKind::AtomicFence { .. }
        | LegalizedScalarInstructionKind::SelectMachine { .. }
        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
        | LegalizedScalarInstructionKind::AtomicAccess { .. }
        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
        | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
        | LegalizedScalarInstructionKind::EstablishRecord { .. }
        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
        | LegalizedScalarInstructionKind::EstablishCase { .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
        | LegalizedScalarInstructionKind::BorrowAt { .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
        | LegalizedScalarInstructionKind::EstablishReference { .. }
        | LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
        | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
        | LegalizedScalarInstructionKind::StoreStructuralField { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
        | LegalizedScalarInstructionKind::EstablishElementView { .. }
        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
        | LegalizedScalarInstructionKind::ElementViewLength { .. }
        | LegalizedScalarInstructionKind::Constant(_)
        | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
        | LegalizedScalarInstructionKind::ScalarSelect { .. }
        | LegalizedScalarInstructionKind::ScalarClassify { .. }
        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
        | LegalizedScalarInstructionKind::BoundarySettlement(_)
        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        | LegalizedScalarInstructionKind::SaturatingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingBinary { .. }
        | LegalizedScalarInstructionKind::WrappingRemainder { .. }
        | LegalizedScalarInstructionKind::WrappingDivide { .. }
        | LegalizedScalarInstructionKind::WrappingAdd { .. }
        | LegalizedScalarInstructionKind::WrappingSubtract { .. }
        | LegalizedScalarInstructionKind::WrappingMultiply { .. }
        | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactBinary { .. }
        | LegalizedScalarInstructionKind::BitwiseAnd { .. }
        | LegalizedScalarInstructionKind::BitwiseOr { .. }
        | LegalizedScalarInstructionKind::BitwiseXor { .. }
        | LegalizedScalarInstructionKind::BitwiseNot { .. }
        | LegalizedScalarInstructionKind::BitOp { .. } => {}
    }

    let Some(integer) = result_wide else {
        return Ok(false);
    };

    match operation.payload() {
        LegalizedScalarInstructionKind::Constant(value) => {
            arithmetic::emit_constant(operation, *value, result, integer, builder)?;
        }
        LegalizedScalarInstructionKind::WideIntegerConstant { limbs } => {
            arithmetic::emit_wide_constant(operation, limbs, result, integer, builder)?;
        }
        LegalizedScalarInstructionKind::BitwiseAnd { left, right } => {
            arithmetic::emit_bitwise_binary(
                operation,
                SelectedInstructionKind::BitwiseAndI64,
                *left,
                *right,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::BitwiseOr { left, right } => {
            arithmetic::emit_bitwise_binary(
                operation,
                SelectedInstructionKind::BitwiseOrI64,
                *left,
                *right,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
            arithmetic::emit_bitwise_binary(
                operation,
                SelectedInstructionKind::BitwiseXorI64,
                *left,
                *right,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::BitOp { .. } => {
            return Err(SelectedInstructionError::custody());
        }
        LegalizedScalarInstructionKind::BitwiseNot { operand } => {
            arithmetic::emit_bitwise_not(operation, *operand, result, integer, builder)?;
        }
        LegalizedScalarInstructionKind::WrappingAdd { left, right } => {
            arithmetic::emit_add_sub(
                operation,
                *left,
                *right,
                false,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::WrappingSubtract { left, right } => {
            arithmetic::emit_add_sub(
                operation,
                *left,
                *right,
                true,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::WrappingMultiply { left, right } => {
            arithmetic::emit_multiply(
                operation,
                *left,
                *right,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::WrappingDivide { left, right, .. } => {
            arithmetic::emit_div_rem(
                operation,
                *left,
                *right,
                false,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. } => {
            arithmetic::emit_div_rem(
                operation,
                *left,
                *right,
                true,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::ExactBinary {
            operator,
            left,
            right,
            ..
        } => {
            use legalized_operations::LegalizedExactIntegerOperator as Op;
            match operator {
                Op::Add => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Exact,
                    result,
                    integer,
                    builder,
                )?,
                Op::Subtract => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Exact,
                    result,
                    integer,
                    builder,
                )?,
                Op::Multiply => arithmetic::emit_multiply(
                    operation,
                    *left,
                    *right,
                    arithmetic::WidePolicy::Exact,
                    result,
                    integer,
                    builder,
                )?,
                Op::Divide => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Exact,
                    result,
                    integer,
                    builder,
                )?,
                Op::Remainder => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Exact,
                    result,
                    integer,
                    builder,
                )?,
            }
        }
        LegalizedScalarInstructionKind::SaturatingBinary {
            operator,
            left,
            right,
        } => {
            use legalized_operations::LegalizedSaturatingOperator as Op;
            match operator {
                Op::Add => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Saturating,
                    result,
                    integer,
                    builder,
                )?,
                Op::Subtract => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Saturating,
                    result,
                    integer,
                    builder,
                )?,
                Op::Multiply => arithmetic::emit_multiply(
                    operation,
                    *left,
                    *right,
                    arithmetic::WidePolicy::Saturating,
                    result,
                    integer,
                    builder,
                )?,
                Op::Divide { .. } => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Saturating,
                    result,
                    integer,
                    builder,
                )?,
                Op::Remainder { .. } => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Saturating,
                    result,
                    integer,
                    builder,
                )?,
            }
        }
        LegalizedScalarInstructionKind::TrappingBinary { form, left, right } => {
            use legalized_operations::TrappingOperation as Op;
            match form.operation {
                Op::Add => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::Subtract => arithmetic::emit_add_sub(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::Multiply => arithmetic::emit_multiply(
                    operation,
                    *left,
                    *right,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::Divide => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::Remainder => arithmetic::emit_div_rem(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::ShiftLeft => shifts_compare_convert::emit_shift(
                    operation,
                    *left,
                    *right,
                    true,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::ShiftRight => shifts_compare_convert::emit_shift(
                    operation,
                    *left,
                    *right,
                    false,
                    arithmetic::WidePolicy::Trapping,
                    result,
                    integer,
                    builder,
                )?,
                Op::Convert { .. } => return Err(SelectedInstructionError::custody()),
            }
        }
        LegalizedScalarInstructionKind::WrappingShiftLeft { value, count } => {
            shifts_compare_convert::emit_shift(
                operation,
                *value,
                *count,
                true,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::WrappingShiftRight { value, count } => {
            shifts_compare_convert::emit_shift(
                operation,
                *value,
                *count,
                false,
                arithmetic::WidePolicy::Wrapping,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. } => {
            shifts_compare_convert::emit_shift(
                operation,
                *value,
                *count,
                true,
                arithmetic::WidePolicy::Exact,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. } => {
            shifts_compare_convert::emit_shift(
                operation,
                *value,
                *count,
                false,
                arithmetic::WidePolicy::Exact,
                result,
                integer,
                builder,
            )?;
        }
        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
        | LegalizedScalarInstructionKind::MachineAddress { .. }
        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
        | LegalizedScalarInstructionKind::FxState { .. }
        | LegalizedScalarInstructionKind::RegisterAccess { .. }
        | LegalizedScalarInstructionKind::PortWrite { .. }
        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
        | LegalizedScalarInstructionKind::AtomicFence { .. }
        | LegalizedScalarInstructionKind::SelectMachine { .. }
        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
        | LegalizedScalarInstructionKind::AtomicAccess { .. }
        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
        | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
        | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
        | LegalizedScalarInstructionKind::EstablishRecord { .. }
        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
        | LegalizedScalarInstructionKind::EstablishCase { .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
        | LegalizedScalarInstructionKind::BorrowAt { .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
        | LegalizedScalarInstructionKind::EstablishReference { .. }
        | LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
        | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
        | LegalizedScalarInstructionKind::StoreStructuralField { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
        | LegalizedScalarInstructionKind::EstablishElementView { .. }
        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
        | LegalizedScalarInstructionKind::ElementViewRead { .. }
        | LegalizedScalarInstructionKind::ElementViewLength { .. }
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::IntegerWiden { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
        | LegalizedScalarInstructionKind::ScalarSelect { .. }
        | LegalizedScalarInstructionKind::ScalarClassify { .. }
        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { .. }
        | LegalizedScalarInstructionKind::Call(_)
        | LegalizedScalarInstructionKind::BoundarySettlement(_)
        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        | LegalizedScalarInstructionKind::TrappingConvert { .. }
        | LegalizedScalarInstructionKind::Compare { .. } => {
            return Err(SelectedInstructionError::unsupported_shape(function));
        }
    }
    Ok(true)
}
