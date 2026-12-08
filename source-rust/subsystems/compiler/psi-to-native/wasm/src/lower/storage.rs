//! Linear memory storage helpers: shadow stack frames, scalar loads/stores,
//! bulk copy/zero, structural field addressing, fat slice descriptors, and
//! `ScalarReferenceLayout` descriptors.

use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, PlaceId, ScalarType, StructuralCaseId, StructuralFieldId,
    StructuralTypeId,
};

use crate::wasm::codec::{BlockType, Instruction, MemArg, ValType};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::memory::{
    GLOBAL_STACK_POINTER, SHADOW_STACK_ALIGN, WasmLayouts, WasmTypeLayoutKind, align_up,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlaceSlot {
    pub place: PlaceId,
    /// Offset relative to function's frame base (`$frame_base + offset`).
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub structural_type: Option<StructuralTypeId>,
    pub scalar_type: Option<ScalarType>,
}

#[derive(Debug, Default)]
pub struct FrameAllocator {
    pub(crate) slots: crate::wasm::id_table::FlatIdMap<PlaceId, PlaceSlot>,
    cursor: u64,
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

pub fn emit_addr_const(value: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    if is_memory64 {
        out.push(Instruction::I64Const(value as i64));
    } else {
        out.push(Instruction::I32Const(value as i32));
    }
}

pub fn emit_addr_add(is_memory64: bool, out: &mut Vec<Instruction>) {
    out.push(if is_memory64 {
        Instruction::I64Add
    } else {
        Instruction::I32Add
    });
}

pub fn emit_addr_sub(is_memory64: bool, out: &mut Vec<Instruction>) {
    out.push(if is_memory64 {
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
    out: &mut Vec<Instruction>,
) {
    if frame_size == 0 {
        return;
    }
    out.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
    emit_addr_const(frame_size, is_memory64, out);
    emit_addr_sub(is_memory64, out);
    out.push(Instruction::LocalTee(frame_ptr_local));
    emit_addr_const(stack_limit, is_memory64, out);
    out.push(if is_memory64 {
        Instruction::I64LtU
    } else {
        Instruction::I32LtU
    });
    out.push(Instruction::If(BlockType::Empty));
    out.push(Instruction::Unreachable);
    out.push(Instruction::End);
    out.push(Instruction::LocalGet(frame_ptr_local));
    out.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));
}

pub fn emit_shadow_stack_epilogue(frame_size: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    if frame_size == 0 {
        return;
    }
    out.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
    emit_addr_const(frame_size, is_memory64, out);
    emit_addr_add(is_memory64, out);
    out.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));
}

/// Loads a scalar value of type `scalar` from `(addr_on_stack + byte_offset)`.
pub fn emit_scalar_load(
    scalar: ScalarType,
    offset: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let mem0 = MemArg { align: 0, offset };
    match scalar {
        ScalarType::Boolean => out.push(Instruction::I32Load8U(mem0)),
        ScalarType::Integer(int) => {
            if int.is_address() {
                out.push(if is_memory64 {
                    Instruction::I64Load(mem0)
                } else {
                    Instruction::I32Load(mem0)
                });
            } else {
                match int.bits().unwrap_or(64) {
                    8 => out.push(if int.sign() == IntegerSign::Signed {
                        Instruction::I32Load8S(mem0)
                    } else {
                        Instruction::I32Load8U(mem0)
                    }),
                    16 => out.push(if int.sign() == IntegerSign::Signed {
                        Instruction::I32Load16S(mem0)
                    } else {
                        Instruction::I32Load16U(mem0)
                    }),
                    bits if bits <= 32 => out.push(Instruction::I32Load(mem0)),
                    _ => out.push(Instruction::I64Load(mem0)),
                }
            }
        }
        ScalarType::IeeeFloat(fmt) => match fmt {
            IeeeFloatFormat::Binary32 => out.push(Instruction::F32Load(mem0)),
            IeeeFloatFormat::Binary64 => out.push(Instruction::F64Load(mem0)),
        },
        ScalarType::Callable(_) => out.push(Instruction::I32Load(mem0)),
    }
}

/// Stores scalar value (stack: `[addr, val]`) to `addr + offset`.
pub fn emit_scalar_store(
    scalar: ScalarType,
    offset: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let mem0 = MemArg { align: 0, offset };
    match scalar {
        ScalarType::Boolean => out.push(Instruction::I32Store8(mem0)),
        ScalarType::Integer(int) => {
            if int.is_address() {
                out.push(if is_memory64 {
                    Instruction::I64Store(mem0)
                } else {
                    Instruction::I32Store(mem0)
                });
            } else {
                match int.bits().unwrap_or(64) {
                    8 => out.push(Instruction::I32Store8(mem0)),
                    16 => out.push(Instruction::I32Store16(mem0)),
                    bits if bits <= 32 => out.push(Instruction::I32Store(mem0)),
                    _ => out.push(Instruction::I64Store(mem0)),
                }
            }
        }
        ScalarType::IeeeFloat(fmt) => match fmt {
            IeeeFloatFormat::Binary32 => out.push(Instruction::F32Store(mem0)),
            IeeeFloatFormat::Binary64 => out.push(Instruction::F64Store(mem0)),
        },
        ScalarType::Callable(_) => out.push(Instruction::I32Store(mem0)),
    }
}

pub fn emit_memory_copy_const_len(byte_len: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    if byte_len == 0 {
        // Drop src, dst
        out.push(Instruction::Drop);
        out.push(Instruction::Drop);
        return;
    }
    emit_addr_const(byte_len, is_memory64, out);
    out.push(Instruction::MemoryCopy {
        dst_mem: 0,
        src_mem: 0,
    });
}

pub fn emit_memory_zero_const_len(byte_len: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    if byte_len == 0 {
        out.push(Instruction::Drop);
        return;
    }
    out.push(Instruction::I32Const(0));
    emit_addr_const(byte_len, is_memory64, out);
    out.push(Instruction::MemoryFill(0));
}

pub fn emit_addr_load(offset: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    let mem0 = MemArg { align: 0, offset };
    out.push(if is_memory64 {
        Instruction::I64Load(mem0)
    } else {
        Instruction::I32Load(mem0)
    });
}

pub fn emit_addr_store(offset: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    let mem0 = MemArg { align: 0, offset };
    out.push(if is_memory64 {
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
            .find(|f| f.id == field_id)
            .map(|f| (f.offset, f.size, &f.field_type)),
        WasmTypeLayoutKind::Sum {
            shared_fields,
            cases,
            ..
        } => {
            if let Some(f) = shared_fields.iter().find(|f| f.id == field_id) {
                return Some((f.offset, f.size, &f.field_type));
            }
            if let Some(cid) = case_hint
                && let Some(case) = cases.iter().find(|c| c.id == cid)
                && let Some(f) = case.fields.iter().find(|f| f.id == field_id)
            {
                return Some((f.offset, f.size, &f.field_type));
            }
            for case in cases {
                if let Some(f) = case.fields.iter().find(|f| f.id == field_id) {
                    return Some((f.offset, f.size, &f.field_type));
                }
            }
            None
        }
        _ => None,
    }
}

/// Emits a read of the sum tag onto the stack as an `i32` (for `StructuralCase` switching).
pub fn emit_read_sum_tag_i32(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    addr_local: u32,
    out: &mut Vec<Instruction>,
) -> Option<Vec<(StructuralCaseId, i64)>> {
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
    out.push(Instruction::LocalGet(addr_local));
    let mem0 = MemArg {
        align: 0,
        offset: *tag_offset,
    };
    match (*tag_size, *tag_signed) {
        (1, true) => out.push(Instruction::I32Load8S(mem0)),
        (1, false) => out.push(Instruction::I32Load8U(mem0)),
        (2, true) => out.push(Instruction::I32Load16S(mem0)),
        (2, false) => out.push(Instruction::I32Load16U(mem0)),
        (8, _) => {
            out.push(Instruction::I64Load(mem0));
            out.push(Instruction::I32WrapI64);
        }
        _ => out.push(Instruction::I32Load(mem0)),
    }
    Some(cases.iter().map(|c| (c.id, c.tag_value)).collect())
}

pub fn emit_write_sum_tag(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    case_id: StructuralCaseId,
    addr_local: u32,
    out: &mut Vec<Instruction>,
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
    let Some(tag_val) = cases.iter().find(|c| c.id == case_id).map(|c| c.tag_value) else {
        return false;
    };
    out.push(Instruction::LocalGet(addr_local));
    let mem0 = MemArg {
        align: 0,
        offset: *tag_offset,
    };
    match *tag_size {
        1 => {
            out.push(Instruction::I32Const(tag_val as i32));
            out.push(Instruction::I32Store8(mem0));
        }
        2 => {
            out.push(Instruction::I32Const(tag_val as i32));
            out.push(Instruction::I32Store16(mem0));
        }
        8 => {
            out.push(Instruction::I64Const(tag_val));
            out.push(Instruction::I64Store(mem0));
        }
        _ => {
            out.push(Instruction::I32Const(tag_val as i32));
            out.push(Instruction::I32Store(mem0));
        }
    }
    true
}

pub fn val_type_for_field(
    field_type: &terminal_psi::StructuralFieldType,
    is_memory64: bool,
) -> Option<ValType> {
    field_type
        .scalar_type()
        .map(|scalar| scalar_to_val_type(scalar, is_memory64))
}
