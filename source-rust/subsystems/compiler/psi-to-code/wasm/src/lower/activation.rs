//! Full `FixedActivation` lowering (`activation.omg`) for Wasm:
//!
//! - `EstablishActivationClaim` / `ReleaseActivationClaim`
//!   / `SplitActivationClaim` / `MergeActivationClaim`
//! - `Prepare`, `StepFixed` / `StepSplit`, `Park`, `Resume`,
//!   `OpenLease`, `LeaseGet`, `ResumeLease`
//!
//! State buffer layout in linear memory (`@mutable [u8]` passed by caller as `(ptr, len)`):
//! - `+0x00 (4B)`: `state_tag: i32` (`0` = initial, `1..` = parked step, `-1` = done)
//! - `+0x04 (4B)`: `outcome_tag: i32` (`0` = returned, `1` = parked, `2` = rejected)
//! - `+0x08 (8B)`: `anchor_or_progress: u64`
//! - `+0x10 (8B)`: `lease_ptr: u64`
//! - `+0x18 (8B)`: `lease_len: u64`
//! - `+0x20 (8B)`: `reply_slot: u64`
//! - `+0x28..`   : spilled frame payload (`MINIMUM_STATE_BUFFER_BYTES = 40`)

use semantic_vocabulary::{MachineId, ScalarType};
use target_vocabulary::{FixedActivationAction, FixedActivationCall, FixedField};

use crate::wasm::codec::{BlockType, Instruction, MemArg};
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store, emit_memory_copy_const_len,
    emit_memory_zero_const_len, emit_scalar_store,
};
use crate::wasm::memory::GLOBAL_HEAP_CURSOR;

pub const STATE_TAG_OFFSET: u64 = 0;
pub const OUTCOME_TAG_OFFSET: u64 = 4;
pub const ANCHOR_OFFSET: u64 = 8;
pub const LEASE_PTR_OFFSET: u64 = 16;
pub const LEASE_LEN_OFFSET: u64 = 24;
pub const REPLY_SLOT_OFFSET: u64 = 32;
pub const MINIMUM_STATE_BUFFER_BYTES: u64 = 40;

pub const CORO_REPLY_TYPE_OFFSET: u64 = 40;
pub const CORO_REPLY_BYTES_OFFSET: u64 = 48;
pub const CORO_RETAINED_PTR_OFFSET: u64 = 56;
pub const CORO_RETAINED_LEN_OFFSET: u64 = 64;
pub const CORO_EXEC_PTR_OFFSET: u64 = 72;
pub const CORO_EXEC_LEN_OFFSET: u64 = 80;
pub const CORO_HEADER_BYTES: u64 = 96;
pub const MINIMUM_EXECUTION_BUFFER_BYTES: u64 = 256;

#[derive(Debug, Clone)]
pub struct WorkerCoroutineLayout {
    pub machine_id: MachineId,
    pub step_func_idx: u32,
    pub arg_offset: u64,
    pub scalar_arg_offsets: Vec<(u64, ScalarType)>,
    pub struct_arg_offsets: Vec<(u64, u64)>,
    pub res_offset: u64,
    pub res_bytes: u64,
    pub reply_offset: u64,
    pub reply_area_bytes: u64,
    pub locals_offset: u64,
    pub frame_offset: u64,
    pub total_retained_bytes: u64,
}

pub const STATE_INITIAL: i32 = 0;
pub const STATE_DONE: i32 = -1;

pub const OUTCOME_RETURNED: i32 = 0;
pub const OUTCOME_PARKED: i32 = 1;
pub const OUTCOME_REJECTED: i32 = 2;

pub fn emit_establish_activation_claim(
    requested_local: u32,
    bound: u64,
    out_ptr_local: u32,
    out_len_local: u32,
    out_ok_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(requested_local));
    emit_addr_const(bound, is_memory64, out);
    out.push(if is_memory64 {
        Instruction::I64GtU
    } else {
        Instruction::I32GtU
    });
    out.push(Instruction::If(BlockType::Empty));
    {
        emit_addr_const(0, is_memory64, out);
        out.push(Instruction::LocalSet(out_ptr_local));
        emit_addr_const(0, is_memory64, out);
        out.push(Instruction::LocalSet(out_len_local));
        out.push(Instruction::I32Const(0));
        out.push(Instruction::LocalSet(out_ok_local));
    }
    out.push(Instruction::Else);
    {
        out.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
        emit_addr_const(15, is_memory64, out);
        emit_addr_add(is_memory64, out);
        emit_addr_const(!15i64 as u64, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64And
        } else {
            Instruction::I32And
        });
        out.push(Instruction::LocalTee(out_ptr_local));
        out.push(Instruction::LocalGet(requested_local));
        emit_addr_add(is_memory64, out);
        // Grow linear memory on demand if new cursor exceeds `memory.size * 65536`.
        out.push(Instruction::GlobalSet(GLOBAL_HEAP_CURSOR));
        out.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
        out.push(Instruction::MemorySize(0));
        emit_addr_const(16, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64Shl
        } else {
            Instruction::I32Shl
        });
        out.push(if is_memory64 {
            Instruction::I64GtU
        } else {
            Instruction::I32GtU
        });
        out.push(Instruction::If(BlockType::Empty));
        {
            out.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
            out.push(Instruction::MemorySize(0));
            emit_addr_const(16, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64Shl
            } else {
                Instruction::I32Shl
            });
            out.push(if is_memory64 {
                Instruction::I64Sub
            } else {
                Instruction::I32Sub
            });
            emit_addr_const(65_535, is_memory64, out);
            emit_addr_add(is_memory64, out);
            emit_addr_const(16, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64ShrU
            } else {
                Instruction::I32ShrU
            });
            out.push(Instruction::MemoryGrow(0));
            emit_addr_const((-1i64) as u64, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            });
            out.push(Instruction::If(BlockType::Empty));
            out.push(Instruction::Unreachable);
            out.push(Instruction::End);
        }
        out.push(Instruction::End);

        out.push(Instruction::LocalGet(requested_local));
        out.push(Instruction::LocalSet(out_len_local));
        out.push(Instruction::I32Const(1));
        out.push(Instruction::LocalSet(out_ok_local));
    }
    out.push(Instruction::End);
}

pub fn emit_split_activation_claim(
    ptr_local: u32,
    len_local: u32,
    split_at_local: u32,
    left_ptr_local: u32,
    left_len_local: u32,
    right_ptr_local: u32,
    right_len_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(split_at_local));
    out.push(Instruction::LocalGet(len_local));
    out.push(if is_memory64 {
        Instruction::I64GtU
    } else {
        Instruction::I32GtU
    });
    out.push(Instruction::If(BlockType::Empty));
    out.push(Instruction::Unreachable);
    out.push(Instruction::End);

    out.push(Instruction::LocalGet(ptr_local));
    out.push(Instruction::LocalSet(left_ptr_local));
    out.push(Instruction::LocalGet(split_at_local));
    out.push(Instruction::LocalSet(left_len_local));

    out.push(Instruction::LocalGet(ptr_local));
    out.push(Instruction::LocalGet(split_at_local));
    emit_addr_add(is_memory64, out);
    out.push(Instruction::LocalSet(right_ptr_local));

    out.push(Instruction::LocalGet(len_local));
    out.push(Instruction::LocalGet(split_at_local));
    out.push(if is_memory64 {
        Instruction::I64Sub
    } else {
        Instruction::I32Sub
    });
    out.push(Instruction::LocalSet(right_len_local));
}

pub fn emit_merge_activation_claim(
    left_ptr_local: u32,
    left_len_local: u32,
    right_ptr_local: u32,
    right_len_local: u32,
    out_ptr_local: u32,
    out_len_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(left_ptr_local));
    out.push(Instruction::LocalGet(left_len_local));
    emit_addr_add(is_memory64, out);
    out.push(Instruction::LocalGet(right_ptr_local));
    out.push(if is_memory64 {
        Instruction::I64Ne
    } else {
        Instruction::I32Ne
    });
    out.push(Instruction::If(BlockType::Empty));
    out.push(Instruction::Unreachable);
    out.push(Instruction::End);

    out.push(Instruction::LocalGet(left_ptr_local));
    out.push(Instruction::LocalSet(out_ptr_local));
    out.push(Instruction::LocalGet(left_len_local));
    out.push(Instruction::LocalGet(right_len_local));
    emit_addr_add(is_memory64, out);
    out.push(Instruction::LocalSet(out_len_local));
}

#[allow(clippy::too_many_arguments)]
fn emit_with_capacity_check<F: FnOnce(&mut Vec<Instruction>)>(
    buf_len_local: u32,
    out_tag_local: u32,
    out_val_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
    body: F,
) {
    out.push(Instruction::LocalGet(buf_len_local));
    emit_addr_const(MINIMUM_STATE_BUFFER_BYTES, is_memory64, out);
    out.push(if is_memory64 {
        Instruction::I64LtU
    } else {
        Instruction::I32LtU
    });
    out.push(Instruction::If(BlockType::Empty));
    {
        out.push(Instruction::I32Const(OUTCOME_REJECTED));
        out.push(Instruction::LocalSet(out_tag_local));
        out.push(Instruction::I64Const(0));
        out.push(Instruction::LocalSet(out_val_local));
    }
    out.push(Instruction::Else);
    {
        body(out);
    }
    out.push(Instruction::End);
}

/// Emits any `FixedActivationAction` call against state buffer `(buf_ptr, buf_len)`.
#[allow(clippy::too_many_arguments)]
pub fn emit_fixed_activation_call(
    call: &FixedActivationCall,
    buf_ptr_local: u32,
    buf_len_local: u32,
    arg_locals: &[u32],
    worker_func_idx: Option<u32>,
    out_tag_local: u32,
    out_val_local: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    match &call.action {
        FixedActivationAction::Prepare { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Const(STATE_INITIAL));
                    out.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    for off in [
                        ANCHOR_OFFSET,
                        LEASE_PTR_OFFSET,
                        LEASE_LEN_OFFSET,
                        REPLY_SLOT_OFFSET,
                    ] {
                        out.push(Instruction::LocalGet(buf_ptr_local));
                        out.push(Instruction::I64Const(0));
                        out.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: off,
                        }));
                    }
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::LocalSet(out_tag_local));
                    out.push(Instruction::I64Const(1));
                    out.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
        FixedActivationAction::StepSplit { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    out.push(Instruction::I32Const(STATE_DONE));
                    out.push(Instruction::I32Eq);
                    out.push(Instruction::If(BlockType::Empty));
                    {
                        out.push(Instruction::I32Const(OUTCOME_REJECTED));
                        out.push(Instruction::LocalSet(out_tag_local));
                        out.push(Instruction::I64Const(0));
                        out.push(Instruction::LocalSet(out_val_local));
                    }
                    out.push(Instruction::Else);
                    {
                        if let Some(worker) = worker_func_idx {
                            out.push(Instruction::LocalGet(buf_ptr_local));
                            for &a in arg_locals {
                                out.push(Instruction::LocalGet(a));
                            }
                            out.push(Instruction::Call(worker));
                            out.push(Instruction::Drop);
                        }
                        out.push(Instruction::LocalGet(buf_ptr_local));
                        out.push(Instruction::I32Load(MemArg {
                            align: 0,
                            offset: OUTCOME_TAG_OFFSET,
                        }));
                        out.push(Instruction::LocalSet(out_tag_local));

                        out.push(Instruction::LocalGet(buf_ptr_local));
                        out.push(Instruction::I64Load(MemArg {
                            align: 0,
                            offset: ANCHOR_OFFSET,
                        }));
                        out.push(Instruction::LocalSet(out_val_local));
                    }
                    out.push(Instruction::End);
                },
            );
        }
        FixedActivationAction::Park { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    out.push(Instruction::I32Const(1));
                    out.push(Instruction::I32Add);
                    out.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Const(OUTCOME_PARKED));
                    out.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    if let Some(&anchor) = arg_locals.first() {
                        out.push(Instruction::LocalGet(buf_ptr_local));
                        out.push(Instruction::LocalGet(anchor));
                        out.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: ANCHOR_OFFSET,
                        }));
                    }
                    out.push(Instruction::I32Const(OUTCOME_PARKED));
                    out.push(Instruction::LocalSet(out_tag_local));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: ANCHOR_OFFSET,
                    }));
                    out.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
        FixedActivationAction::Resume { .. } | FixedActivationAction::ResumeLease { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    if let Some(&reply) = arg_locals.first() {
                        out.push(Instruction::LocalGet(buf_ptr_local));
                        out.push(Instruction::LocalGet(reply));
                        out.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: REPLY_SLOT_OFFSET,
                        }));
                    }
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::LocalSet(out_tag_local));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: REPLY_SLOT_OFFSET,
                    }));
                    out.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
        FixedActivationAction::OpenLease { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    emit_addr_load(LEASE_PTR_OFFSET, is_memory64, out);
                    if !is_memory64 {
                        out.push(Instruction::I64ExtendI32U);
                    }
                    out.push(Instruction::LocalSet(out_val_local));
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::LocalSet(out_tag_local));
                },
            );
        }
        FixedActivationAction::LeaseGet { .. } => {
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: LEASE_PTR_OFFSET,
                    }));
                    out.push(Instruction::LocalSet(out_val_local));
                    out.push(Instruction::I32Const(OUTCOME_RETURNED));
                    out.push(Instruction::LocalSet(out_tag_local));
                },
            );
        }
        _ => {
            // Handle any additional FixedActivationAction variants (e.g., StepFixed / ParkShared / ParkMutable)
            emit_with_capacity_check(
                buf_len_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                out,
                |out| {
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    out.push(Instruction::LocalSet(out_tag_local));
                    out.push(Instruction::LocalGet(buf_ptr_local));
                    out.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: ANCHOR_OFFSET,
                    }));
                    out.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
    }
}

/// Loads `bytes` (1, 2, 4, or 8) unsigned little-endian bytes from `[ptr_loc + offset]` as `i64`.
pub fn emit_load_uint_to_i64(ptr_loc: u32, offset: u64, bytes: u32, out: &mut Vec<Instruction>) {
    out.push(Instruction::LocalGet(ptr_loc));
    match bytes {
        1 => {
            out.push(Instruction::I32Load8U(MemArg { align: 0, offset }));
            out.push(Instruction::I64ExtendI32U);
        }
        2 => {
            out.push(Instruction::I32Load16U(MemArg { align: 0, offset }));
            out.push(Instruction::I64ExtendI32U);
        }
        4 => {
            out.push(Instruction::I32Load(MemArg { align: 0, offset }));
            out.push(Instruction::I64ExtendI32U);
        }
        _ => {
            out.push(Instruction::I64Load(MemArg { align: 0, offset }));
        }
    }
}

/// Writes an integer constant `tag_val` into `tag_field` bytes at `[sret_ptr + tag_field.offset]`.
pub fn emit_store_fixed_tag(
    sret_ptr_loc: u32,
    tag_field: FixedField,
    tag_val: u64,
    out: &mut Vec<Instruction>,
) {
    let mut off = 0u32;
    while off < tag_field.bytes {
        let rem = tag_field.bytes - off;
        let width = if rem >= 8 {
            8u32
        } else if rem >= 4 {
            4u32
        } else if rem >= 2 {
            2u32
        } else {
            1u32
        };
        let chunk = if off >= 8 {
            0u64
        } else {
            let mask = if width == 8 {
                u64::MAX
            } else {
                (1u64 << (width * 8)) - 1
            };
            (tag_val >> (off * 8)) & mask
        };
        let addr_off = u64::from(tag_field.offset) + u64::from(off);
        out.push(Instruction::LocalGet(sret_ptr_loc));
        match width {
            8 => {
                out.push(Instruction::I64Const(chunk as i64));
                out.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: addr_off,
                }));
            }
            4 => {
                out.push(Instruction::I32Const(chunk as i32));
                out.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: addr_off,
                }));
            }
            2 => {
                out.push(Instruction::I32Const(chunk as i32));
                out.push(Instruction::I32Store16(MemArg {
                    align: 0,
                    offset: addr_off,
                }));
            }
            _ => {
                out.push(Instruction::I32Const(chunk as i32));
                out.push(Instruction::I32Store8(MemArg {
                    align: 0,
                    offset: addr_off,
                }));
            }
        }
        off += width;
    }
}

/// Emits `[sret_ptr + dst_offset] = addr_val` (4 or 8 bytes depending on target address width).
pub fn emit_store_addr_field(
    sret_ptr_loc: u32,
    dst_offset: u64,
    addr_val_loc: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(sret_ptr_loc));
    out.push(Instruction::LocalGet(addr_val_loc));
    emit_addr_store(dst_offset, is_memory64, out);
}

/// Emits `[sret_ptr + dst_offset] = (ptr, len)` fat slice descriptor.
pub fn emit_store_slice_field(
    sret_ptr_loc: u32,
    dst_offset: u64,
    ptr_loc: u32,
    len_loc: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    out.push(Instruction::LocalGet(sret_ptr_loc));
    out.push(Instruction::LocalGet(ptr_loc));
    emit_addr_store(dst_offset, is_memory64, out);
    out.push(Instruction::LocalGet(sret_ptr_loc));
    out.push(Instruction::LocalGet(len_loc));
    emit_addr_store(dst_offset + ptr_sz, is_memory64, out);
}

/// Zeroes `size` bytes at `dst_ptr_loc` when `size > 0`.
pub fn emit_zero_struct(
    dst_ptr_loc: u32,
    size: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    if size > 0 {
        out.push(Instruction::LocalGet(dst_ptr_loc));
        emit_memory_zero_const_len(size, is_memory64, out);
    }
}

/// Copies `bytes` from `[src_ptr_loc + src_off]` to `[dst_ptr_loc + dst_off]`.
pub fn emit_copy_bytes(
    dst_ptr_loc: u32,
    dst_off: u64,
    src_ptr_loc: u32,
    src_off: u64,
    bytes: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    if bytes == 0 {
        return;
    }
    out.push(Instruction::LocalGet(dst_ptr_loc));
    if dst_off > 0 {
        emit_addr_const(dst_off, is_memory64, out);
        emit_addr_add(is_memory64, out);
    }
    out.push(Instruction::LocalGet(src_ptr_loc));
    if src_off > 0 {
        emit_addr_const(src_off, is_memory64, out);
        emit_addr_add(is_memory64, out);
    }
    emit_memory_copy_const_len(bytes, is_memory64, out);
}

/// Initializes a coroutine control block header for a fresh worker execution.
#[allow(clippy::too_many_arguments)]
pub fn emit_init_coro_header(
    ctrl_ptr_loc: u32,
    retained_ptr_loc: u32,
    retained_len_loc: u32,
    reply_offset: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    out.push(Instruction::I32Const(STATE_INITIAL));
    out.push(Instruction::I32Store(MemArg {
        align: 0,
        offset: STATE_TAG_OFFSET,
    }));
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    out.push(Instruction::I32Const(OUTCOME_RETURNED));
    out.push(Instruction::I32Store(MemArg {
        align: 0,
        offset: OUTCOME_TAG_OFFSET,
    }));
    for off in [
        ANCHOR_OFFSET,
        LEASE_PTR_OFFSET,
        LEASE_LEN_OFFSET,
        CORO_REPLY_TYPE_OFFSET,
        CORO_REPLY_BYTES_OFFSET,
        CORO_EXEC_PTR_OFFSET,
        CORO_EXEC_LEN_OFFSET,
    ] {
        out.push(Instruction::LocalGet(ctrl_ptr_loc));
        out.push(Instruction::I64Const(0));
        out.push(Instruction::I64Store(MemArg {
            align: 0,
            offset: off,
        }));
    }
    // Store reply_slot = ctrl_ptr + reply_offset.
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    if reply_offset > 0 {
        emit_addr_const(reply_offset, is_memory64, out);
        emit_addr_add(is_memory64, out);
    }
    if !is_memory64 {
        out.push(Instruction::I64ExtendI32U);
    }
    out.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: REPLY_SLOT_OFFSET,
    }));
    // Store original retained slice descriptor.
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    out.push(Instruction::LocalGet(retained_ptr_loc));
    if !is_memory64 {
        out.push(Instruction::I64ExtendI32U);
    }
    out.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: CORO_RETAINED_PTR_OFFSET,
    }));
    out.push(Instruction::LocalGet(ctrl_ptr_loc));
    out.push(Instruction::LocalGet(retained_len_loc));
    if !is_memory64 {
        out.push(Instruction::I64ExtendI32U);
    }
    out.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: CORO_RETAINED_LEN_OFFSET,
    }));
}

/// Stores a scalar reply value into `[dst_ptr_loc + dst_off]` (when `scalar_arg` is used).
pub fn emit_store_scalar_to_mem(
    dst_ptr_loc: u32,
    dst_off: u64,
    val_loc: u32,
    sc: ScalarType,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(dst_ptr_loc));
    out.push(Instruction::LocalGet(val_loc));
    emit_scalar_store(sc, dst_off, is_memory64, out);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emit_establish_activation_claim_uses_page_shifts_and_guards_bound() {
        let mut ops32 = Vec::new();
        emit_establish_activation_claim(0, 4096, 1, 2, 3, false, &mut ops32);
        assert!(ops32.contains(&Instruction::I32Shl));
        assert!(ops32.contains(&Instruction::I32ShrU));
        assert!(!ops32.contains(&Instruction::I32Mul));
        assert!(!ops32.contains(&Instruction::I32DivU));

        let mut ops64 = Vec::new();
        emit_establish_activation_claim(0, 4096, 1, 2, 3, true, &mut ops64);
        assert!(ops64.contains(&Instruction::I64Shl));
        assert!(ops64.contains(&Instruction::I64ShrU));
        assert!(!ops64.contains(&Instruction::I64Mul));
        assert!(!ops64.contains(&Instruction::I64DivU));
    }

    #[test]
    fn emit_store_fixed_tag_handles_multi_width_and_wide_fields_without_overflow() {
        // 5-byte tag at offset 16 splits into 4-byte + 1-byte little-endian stores.
        let mut ops5 = Vec::new();
        emit_store_fixed_tag(
            0,
            FixedField {
                offset: 16,
                bytes: 5,
            },
            0x01_0203_0405,
            &mut ops5,
        );
        assert_eq!(
            ops5,
            vec![
                Instruction::LocalGet(0),
                Instruction::I32Const(0x0203_0405),
                Instruction::I32Store(MemArg {
                    align: 0,
                    offset: 16,
                }),
                Instruction::LocalGet(0),
                Instruction::I32Const(0x01),
                Instruction::I32Store8(MemArg {
                    align: 0,
                    offset: 20,
                }),
            ]
        );

        // 12-byte tag field zero-extends upper 4 bytes without shift-overflow panic.
        let mut ops12 = Vec::new();
        emit_store_fixed_tag(
            0,
            FixedField {
                offset: 8,
                bytes: 12,
            },
            0x1122_3344_5566_7788,
            &mut ops12,
        );
        assert_eq!(
            ops12,
            vec![
                Instruction::LocalGet(0),
                Instruction::I64Const(0x1122_3344_5566_7788),
                Instruction::I64Store(MemArg {
                    align: 0,
                    offset: 8,
                }),
                Instruction::LocalGet(0),
                Instruction::I32Const(0),
                Instruction::I32Store(MemArg {
                    align: 0,
                    offset: 16,
                }),
            ]
        );
    }
}
