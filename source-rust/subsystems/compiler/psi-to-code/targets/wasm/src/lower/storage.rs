// Support helpers in `wasm::lower` for shadow-stack frame allocation, scalar
// and bulk linear-memory loads/stores, and structural field or sum-tag addressing.

use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, PlaceId, ScalarType, StructuralCaseId, StructuralFieldId,
    StructuralTypeId,
};

use crate::wasm::codec::{BlockType, Instruction, MemArg};
use crate::wasm::memory::{
    GLOBAL_STACK_POINTER, SHADOW_STACK_ALIGN, WasmLayouts, WasmSumCaseLayout, WasmTypeLayoutKind,
    align_up,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlaceSlot {
    pub place: PlaceId,
    pub offset: u64, // Byte offset relative to the function's `$frame_base`.
    pub size: u64,   // Allocated byte size (clamped to at least 1 so distinct places never alias).
    pub align: u64,  // Byte alignment (clamped to at least 1).
    pub structural_type: Option<StructuralTypeId>,
    pub scalar_type: Option<ScalarType>,
}

#[derive(Debug, Default)]
pub struct FrameAllocator {
    pub(crate) slots: crate::wasm::id_table::FlatIdMap<PlaceId, PlaceSlot>,
    cursor: u64, // Next free byte offset inside the function's shadow-stack frame.
}

impl FrameAllocator {
    pub fn alloc_place(
        &mut self,
        place: PlaceId,
        size: u64,
        align: u64,
        structural_type: Option<StructuralTypeId>,
        scalar_type: Option<ScalarType>,
    ) -> PlaceSlot {
        if let Some(&existing) = self.slots.get(&place) {
            return existing;
        }
        let align = align.max(1);
        let size = size.max(1);
        let offset = align_up(self.cursor, align);
        self.cursor = offset + size;
        let slot = PlaceSlot {
            place,
            offset,
            size,
            align,
            structural_type,
            scalar_type,
        };
        self.slots.insert(place, slot);
        slot
    }

    pub fn alloc_scratch(&mut self, size: u64, align: u64) -> u64 {
        let align = align.max(1);
        let offset = align_up(self.cursor, align);
        self.cursor = offset + size.max(1);
        offset
    }

    pub fn total_frame_size(&self) -> u64 {
        if self.cursor == 0 {
            0
        } else {
            align_up(self.cursor, SHADOW_STACK_ALIGN)
        }
    }
}

pub fn emit_addr_const(value: u64, is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    if is_memory64 {
        output_instructions.push(Instruction::I64Const(value as i64));
    } else {
        output_instructions.push(Instruction::I32Const(value as i32));
    }
}

pub fn emit_addr_add(is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    output_instructions.push(if is_memory64 {
        Instruction::I64Add
    } else {
        Instruction::I32Add
    });
}

pub fn emit_addr_sub(is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    output_instructions.push(if is_memory64 {
        Instruction::I64Sub
    } else {
        Instruction::I32Sub
    });
}

pub fn emit_shadow_stack_prologue(
    frame_size: u64,
    stack_limit: u64,
    is_memory64: bool,
    frame_ptr_local: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    if frame_size == 0 {
        return;
    }
    // The shadow stack grows downward; trap before subtracting `frame_size`
    // if `sp < stack_limit + frame_size` (or if `stack_limit + frame_size`
    // overflows the target address width) so unsigned subtraction can never wrap.
    let min_sp = stack_limit
        .checked_add(frame_size)
        .filter(|&limit| is_memory64 || u32::try_from(limit).is_ok());
    let Some(min_sp) = min_sp else {
        output_instructions.push(Instruction::Unreachable);
        return;
    };
    output_instructions.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
    emit_addr_const(min_sp, is_memory64, output_instructions);
    output_instructions.push(if is_memory64 {
        Instruction::I64LtU
    } else {
        Instruction::I32LtU
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    output_instructions.push(Instruction::Unreachable);
    output_instructions.push(Instruction::End);
    output_instructions.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
    emit_addr_const(frame_size, is_memory64, output_instructions);
    emit_addr_sub(is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalTee(frame_ptr_local));
    output_instructions.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));
}

pub fn emit_shadow_stack_epilogue(
    frame_size: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if frame_size == 0 {
        return;
    }
    output_instructions.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
    emit_addr_const(frame_size, is_memory64, output_instructions);
    emit_addr_add(is_memory64, output_instructions);
    output_instructions.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));
}

/// Loads a scalar value of type `scalar` from `(addr_on_stack + byte_offset)`.
pub fn emit_scalar_load(
    scalar: ScalarType,
    offset: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    // :MemArgAlignZero: We use alignment hint 0 (1-byte) because structural
    // fields and arbitrary byte offsets are not guaranteed to satisfy natural
    // Wasm alignment hints.
    let mem0 = MemArg { align: 0, offset };
    match scalar {
        ScalarType::UnsizedBoolean => {
            output_instructions.push(Instruction::Unreachable);
        }
        ScalarType::BooleanBits(width) => {
            match width.bytes().next_power_of_two() {
                1 => output_instructions.push(Instruction::I32Load8U(mem0)),
                2 => output_instructions.push(Instruction::I32Load16U(mem0)),
                4 => output_instructions.push(Instruction::I32Load(mem0)),
                8 => {
                    output_instructions.push(Instruction::I64Load(mem0));
                    if width.bits() < 64 {
                        output_instructions.push(Instruction::I64Const(
                            (u64::MAX >> (64 - width.bits())) as i64,
                        ));
                        output_instructions.push(Instruction::I64And);
                    }
                    output_instructions.push(Instruction::I64Eqz);
                    output_instructions.push(Instruction::I32Eqz);
                    return;
                }
                _ => {
                    output_instructions.push(Instruction::Unreachable);
                    return;
                }
            }
            if width.bits() < 32 {
                output_instructions.push(Instruction::I32Const(
                    (u32::MAX >> (32 - width.bits())) as i32,
                ));
                output_instructions.push(Instruction::I32And);
            }
            output_instructions.push(Instruction::I32Eqz);
            output_instructions.push(Instruction::I32Eqz);
        }
        ScalarType::Integer(int) => {
            if int.is_address() {
                output_instructions.push(if is_memory64 {
                    Instruction::I64Load(mem0)
                } else {
                    Instruction::I32Load(mem0)
                });
            } else {
                match int.bits().unwrap_or(64) {
                    8 => output_instructions.push(if int.sign() == IntegerSign::Signed {
                        Instruction::I32Load8S(mem0)
                    } else {
                        Instruction::I32Load8U(mem0)
                    }),
                    16 => output_instructions.push(if int.sign() == IntegerSign::Signed {
                        Instruction::I32Load16S(mem0)
                    } else {
                        Instruction::I32Load16U(mem0)
                    }),
                    bits if bits <= 32 => output_instructions.push(Instruction::I32Load(mem0)),
                    _ => output_instructions.push(Instruction::I64Load(mem0)),
                }
            }
        }
        ScalarType::IeeeFloat(fmt) => match fmt {
            IeeeFloatFormat::Binary32 => output_instructions.push(Instruction::F32Load(mem0)),
            IeeeFloatFormat::Binary64 => output_instructions.push(Instruction::F64Load(mem0)),
        },
        ScalarType::Callable(_) => output_instructions.push(Instruction::I32Load(mem0)),
    }
}

/// Stores scalar value (stack: `[addr, val]`) to `addr + offset`.
pub fn emit_scalar_store(
    scalar: ScalarType,
    offset: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    // :MemArgAlignZero
    let mem0 = MemArg { align: 0, offset };
    match scalar {
        ScalarType::UnsizedBoolean => {
            output_instructions.push(Instruction::Unreachable);
        }
        ScalarType::BooleanBits(width) => match width.bytes().next_power_of_two() {
            1 => output_instructions.push(Instruction::I32Store8(mem0)),
            2 => output_instructions.push(Instruction::I32Store16(mem0)),
            4 => output_instructions.push(Instruction::I32Store(mem0)),
            8 => {
                output_instructions.push(Instruction::I64ExtendI32U);
                output_instructions.push(Instruction::I64Store(mem0));
            }
            _ => output_instructions.push(Instruction::Unreachable),
        },
        ScalarType::Integer(int) => {
            if int.is_address() {
                output_instructions.push(if is_memory64 {
                    Instruction::I64Store(mem0)
                } else {
                    Instruction::I32Store(mem0)
                });
            } else {
                match int.bits().unwrap_or(64) {
                    8 => output_instructions.push(Instruction::I32Store8(mem0)),
                    16 => output_instructions.push(Instruction::I32Store16(mem0)),
                    bits if bits <= 32 => output_instructions.push(Instruction::I32Store(mem0)),
                    _ => output_instructions.push(Instruction::I64Store(mem0)),
                }
            }
        }
        ScalarType::IeeeFloat(fmt) => match fmt {
            IeeeFloatFormat::Binary32 => output_instructions.push(Instruction::F32Store(mem0)),
            IeeeFloatFormat::Binary64 => output_instructions.push(Instruction::F64Store(mem0)),
        },
        ScalarType::Callable(_) => output_instructions.push(Instruction::I32Store(mem0)),
    }
}

pub fn emit_memory_copy_const_len(
    byte_len: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if byte_len == 0 {
        // Drop src, dst
        output_instructions.push(Instruction::Drop);
        output_instructions.push(Instruction::Drop);
        return;
    }
    emit_addr_const(byte_len, is_memory64, output_instructions);
    output_instructions.push(Instruction::MemoryCopy {
        dst_mem: 0,
        src_mem: 0,
    });
}

pub fn emit_memory_zero_const_len(
    byte_len: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if byte_len == 0 {
        output_instructions.push(Instruction::Drop);
        return;
    }
    output_instructions.push(Instruction::I32Const(0));
    emit_addr_const(byte_len, is_memory64, output_instructions);
    output_instructions.push(Instruction::MemoryFill(0));
}

pub fn emit_addr_load(offset: u64, is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    // :MemArgAlignZero
    let mem0 = MemArg { align: 0, offset };
    output_instructions.push(if is_memory64 {
        Instruction::I64Load(mem0)
    } else {
        Instruction::I32Load(mem0)
    });
}

pub fn emit_addr_store(offset: u64, is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    // :MemArgAlignZero
    let mem0 = MemArg { align: 0, offset };
    output_instructions.push(if is_memory64 {
        Instruction::I64Store(mem0)
    } else {
        Instruction::I32Store(mem0)
    });
}

/// Computes `(byte_offset, field_size, maybe_field_type)` for a structural field or case field.
pub fn resolve_field_in_layout(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    case_hint: Option<StructuralCaseId>,
    field_id: StructuralFieldId,
) -> Option<(u64, u64, &terminal_psi::StructuralFieldType)> {
    let layout = layouts.get(struct_id)?;
    match &layout.kind {
        WasmTypeLayoutKind::Record { fields } => fields
            .iter()
            .find(|field| field.id == field_id)
            .map(|field| (field.offset, field.size, &field.field_type)),
        WasmTypeLayoutKind::Sum {
            shared_fields,
            cases,
            ..
        } => {
            if let Some(field) = shared_fields.iter().find(|field| field.id == field_id) {
                return Some((field.offset, field.size, &field.field_type));
            }
            if let Some(cid) = case_hint
                && let Some(case) = cases.iter().find(|case| case.id == cid)
                && let Some(field) = case.fields.iter().find(|field| field.id == field_id)
            {
                return Some((field.offset, field.size, &field.field_type));
            }
            for case in cases {
                if let Some(field) = case.fields.iter().find(|field| field.id == field_id) {
                    return Some((field.offset, field.size, &field.field_type));
                }
            }
            None
        }
        WasmTypeLayoutKind::Empty
        | WasmTypeLayoutKind::Scalar(_)
        | WasmTypeLayoutKind::PointerSized
        | WasmTypeLayoutKind::FatDescriptor
        | WasmTypeLayoutKind::Reference(_)
        | WasmTypeLayoutKind::FixedBytes { .. } => None,
    }
}

/// Emits a read of the sum tag onto the stack as an `i32` (for `StructuralCase` switching)
/// and returns the borrowed case layout slice directly without allocating.
pub fn emit_read_sum_tag_i32<'a>(
    layouts: &'a WasmLayouts,
    struct_id: StructuralTypeId,
    address_local: u32,
    output_instructions: &mut Vec<Instruction>,
) -> Option<&'a [WasmSumCaseLayout]> {
    let layout = layouts.get(struct_id)?;
    let WasmTypeLayoutKind::Sum {
        tag_offset,
        tag_size,
        tag_signed,
        cases,
        ..
    } = &layout.kind
    else {
        return None;
    };
    output_instructions.push(Instruction::LocalGet(address_local));
    let mem0 = MemArg {
        align: 0,
        offset: *tag_offset,
    };
    match (*tag_size, *tag_signed) {
        (1, true) => output_instructions.push(Instruction::I32Load8S(mem0)),
        (1, false) => output_instructions.push(Instruction::I32Load8U(mem0)),
        (2, true) => output_instructions.push(Instruction::I32Load16S(mem0)),
        (2, false) => output_instructions.push(Instruction::I32Load16U(mem0)),
        (8, _) => {
            output_instructions.push(Instruction::I64Load(mem0));
            output_instructions.push(Instruction::I32WrapI64);
        }
        _ => output_instructions.push(Instruction::I32Load(mem0)),
    }
    Some(cases.as_slice())
}

pub fn emit_write_sum_tag(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    case_id: StructuralCaseId,
    address_local: u32,
    output_instructions: &mut Vec<Instruction>,
) -> bool {
    let Some(layout) = layouts.get(struct_id) else {
        return false;
    };
    let WasmTypeLayoutKind::Sum {
        tag_offset,
        tag_size,
        cases,
        ..
    } = &layout.kind
    else {
        return false;
    };
    let Some(tag_val) = cases
        .iter()
        .find(|case| case.id == case_id)
        .map(|case| case.tag_value)
    else {
        return false;
    };
    output_instructions.push(Instruction::LocalGet(address_local));
    let mem0 = MemArg {
        align: 0,
        offset: *tag_offset,
    };
    match *tag_size {
        1 => {
            output_instructions.push(Instruction::I32Const(tag_val as i32));
            output_instructions.push(Instruction::I32Store8(mem0));
        }
        2 => {
            output_instructions.push(Instruction::I32Const(tag_val as i32));
            output_instructions.push(Instruction::I32Store16(mem0));
        }
        8 => {
            output_instructions.push(Instruction::I64Const(tag_val));
            output_instructions.push(Instruction::I64Store(mem0));
        }
        _ => {
            output_instructions.push(Instruction::I32Const(tag_val as i32));
            output_instructions.push(Instruction::I32Store(mem0));
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_allocator_aligns_deduplicates_and_pads_shadow_stack_frame() {
        let mut frame = FrameAllocator::default();
        assert_eq!(frame.total_frame_size(), 0);

        let place_1 = PlaceId::new(1).unwrap();
        let place_2 = PlaceId::new(2).unwrap();

        let s1 = frame.alloc_place(
            place_1,
            1,
            1,
            None,
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        assert_eq!((s1.offset, s1.size, s1.align), (0, 1, 1));
        // Duplicate allocation returns the existing slot without advancing cursor.
        let s1_again = frame.alloc_place(place_1, 8, 8, None, None);
        assert_eq!(s1_again, s1);

        let s2 = frame.alloc_place(place_2, 8, 8, None, None);
        assert_eq!((s2.offset, s2.size, s2.align), (8, 8, 8));
        assert_eq!(frame.total_frame_size(), 16);

        let scratch_off = frame.alloc_scratch(4, 4);
        assert_eq!(scratch_off, 16);
        assert_eq!(frame.total_frame_size(), 32);
    }

    #[test]
    fn shadow_stack_prologue_and_epilogue_emit_expected_wasm32_and_wasm64_ops() {
        let mut ops32 = Vec::new();
        emit_shadow_stack_prologue(32, 1040, false, 7, &mut ops32);
        assert_eq!(ops32.len(), 11);
        assert_eq!(ops32[0], Instruction::GlobalGet(GLOBAL_STACK_POINTER));
        assert_eq!(ops32[1], Instruction::I32Const(1072));
        assert_eq!(ops32[2], Instruction::I32LtU);
        assert_eq!(ops32[7], Instruction::I32Const(32));
        assert_eq!(ops32[8], Instruction::I32Sub);

        let mut epi64 = Vec::new();
        emit_shadow_stack_epilogue(32, true, &mut epi64);
        assert_eq!(
            epi64,
            vec![
                Instruction::GlobalGet(GLOBAL_STACK_POINTER),
                Instruction::I64Const(32),
                Instruction::I64Add,
                Instruction::GlobalSet(GLOBAL_STACK_POINTER),
            ]
        );
    }
}
