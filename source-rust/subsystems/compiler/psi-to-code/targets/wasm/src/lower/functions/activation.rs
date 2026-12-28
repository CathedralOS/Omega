// Defines the linear-memory coroutine control-block layout and emits `FixedActivation` claim/lifecycle instruction sequences for Wasm.

use semantic_vocabulary::{MachineId, ScalarType};
use target_vocabulary::{FixedActivationAction, FixedActivationCall};

use crate::wasm::codec::{BlockType, Instruction, MemArg};
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store, emit_memory_copy_const_len,
    emit_memory_zero_const_len, emit_scalar_store,
};
use crate::wasm::memory::GLOBAL_HEAP_CURSOR;

// @Volatile: byte offsets into the linear-memory activation/coroutine control block (`+0x00..+0x60`);
// must stay in sync with `lower::coroutine` and `lower::function` return/park handlers.
pub const STATE_TAG_OFFSET: u64 = 0; // i32: `0` = initial, `1..` = parked step id, `-1` = done.
pub const OUTCOME_TAG_OFFSET: u64 = 4; // i32: `0` = returned, `1` = parked, `2` = rejected.
pub const ANCHOR_OFFSET: u64 = 8; // u64: park anchor or progress token.
pub const LEASE_PTR_OFFSET: u64 = 16; // u64: leased payload pointer (zero-extended on wasm32).
pub const LEASE_LEN_OFFSET: u64 = 24; // u64: packed `(mode << 32) | payload_type` metadata.
pub const REPLY_SLOT_OFFSET: u64 = 32; // u64: pointer to the reply slot inside the control block.
pub const MINIMUM_STATE_BUFFER_BYTES: u64 = 40;

pub const CORO_REPLY_TYPE_OFFSET: u64 = 40;
pub const CORO_REPLY_BYTES_OFFSET: u64 = 48;
pub const CORO_RETAINED_PTR_OFFSET: u64 = 56;
pub const CORO_RETAINED_LEN_OFFSET: u64 = 64;
pub const CORO_EXEC_PTR_OFFSET: u64 = 72;
pub const CORO_EXEC_LEN_OFFSET: u64 = 80;
pub const CORO_HEADER_BYTES: u64 = 96; // Control block layout: `[0..96) header | args | result | reply | spilled locals | shadow frame`.
pub const MINIMUM_EXECUTION_BUFFER_BYTES: u64 = 256;

#[derive(Debug, Clone)]
pub struct WorkerCoroutineLayout {
    pub machine_id: MachineId,
    pub step_func_idx: u32, // Wasm function index of `worker_step_<id>(ctrl_ptr) -> i32`.
    pub arg_offset: u64,    // Always `CORO_HEADER_BYTES`.
    pub scalar_arg_offsets: Vec<(u64, ScalarType)>,
    pub struct_arg_offsets: Vec<(u64, u64)>, // `(byte_offset, byte_size)` per structural arg.
    pub res_offset: u64,
    pub res_bytes: u64,
    pub reply_offset: u64,
    pub reply_area_bytes: u64,
    pub locals_offset: u64, // 8-byte aligned spill slots for `extra_locals`.
    pub frame_offset: u64,  // 16-byte aligned embedded shadow frame for the worker.
    pub total_retained_bytes: u64, // Minimum backing-slice size required by `Prepare`.
}

pub const STATE_INITIAL: i32 = 0;
pub const STATE_DONE: i32 = -1;

pub const OUTCOME_RETURNED: i32 = 0;
pub const OUTCOME_PARKED: i32 = 1;
pub const OUTCOME_REJECTED: i32 = 2;

/// Emits the unchecked bump-allocation and on-demand page-growth sequence for
/// `EstablishActivationClaim` when `requested <= bound` is already established.
pub fn emit_establish_activation_claim_unchecked(
    requested_local: u32,
    out_ptr_local: u32,
    out_len_local: u32,
    out_ok_local: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
    emit_addr_const(15, is_memory64, output_instructions);
    emit_addr_add(is_memory64, output_instructions);
    emit_addr_const(!15i64 as u64, is_memory64, output_instructions);
    output_instructions.push(if is_memory64 {
        Instruction::I64And
    } else {
        Instruction::I32And
    });
    output_instructions.push(Instruction::LocalTee(out_ptr_local));
    output_instructions.push(Instruction::LocalGet(requested_local));
    emit_addr_add(is_memory64, output_instructions);
    // Grow linear memory on demand if new cursor exceeds `memory.size * 65536`.
    output_instructions.push(Instruction::GlobalSet(GLOBAL_HEAP_CURSOR));
    output_instructions.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
    output_instructions.push(Instruction::MemorySize(0));
    emit_addr_const(16, is_memory64, output_instructions);
    output_instructions.push(if is_memory64 {
        Instruction::I64Shl
    } else {
        Instruction::I32Shl
    });
    output_instructions.push(if is_memory64 {
        Instruction::I64GtU
    } else {
        Instruction::I32GtU
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    {
        output_instructions.push(Instruction::GlobalGet(GLOBAL_HEAP_CURSOR));
        output_instructions.push(Instruction::MemorySize(0));
        emit_addr_const(16, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64Shl
        } else {
            Instruction::I32Shl
        });
        output_instructions.push(if is_memory64 {
            Instruction::I64Sub
        } else {
            Instruction::I32Sub
        });
        emit_addr_const(65_535, is_memory64, output_instructions);
        emit_addr_add(is_memory64, output_instructions);
        emit_addr_const(16, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64ShrU
        } else {
            Instruction::I32ShrU
        });
        output_instructions.push(Instruction::MemoryGrow(0));
        emit_addr_const((-1i64) as u64, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64Eq
        } else {
            Instruction::I32Eq
        });
        output_instructions.push(Instruction::If(BlockType::Empty));
        output_instructions.push(Instruction::Unreachable);
        output_instructions.push(Instruction::End);
    }
    output_instructions.push(Instruction::End);

    output_instructions.push(Instruction::LocalGet(requested_local));
    output_instructions.push(Instruction::LocalSet(out_len_local));
    output_instructions.push(Instruction::I32Const(1));
    output_instructions.push(Instruction::LocalSet(out_ok_local));
}

pub fn emit_establish_activation_claim(
    requested_local: u32,
    bound: u64,
    out_ptr_local: u32,
    out_len_local: u32,
    out_ok_local: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    // On wasm32 every `u32` address is <= `u32::MAX`, so elide the bound guard
    // (which would otherwise wrap `bound` modulo 2^32 when `bound > u32::MAX`).
    if !is_memory64 && bound >= u64::from(u32::MAX) {
        emit_establish_activation_claim_unchecked(
            requested_local,
            out_ptr_local,
            out_len_local,
            out_ok_local,
            false,
            output_instructions,
        );
        return;
    }
    output_instructions.push(Instruction::LocalGet(requested_local));
    emit_addr_const(bound, is_memory64, output_instructions);
    output_instructions.push(if is_memory64 {
        Instruction::I64GtU
    } else {
        Instruction::I32GtU
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    {
        emit_addr_const(0, is_memory64, output_instructions);
        output_instructions.push(Instruction::LocalSet(out_ptr_local));
        emit_addr_const(0, is_memory64, output_instructions);
        output_instructions.push(Instruction::LocalSet(out_len_local));
        output_instructions.push(Instruction::I32Const(0));
        output_instructions.push(Instruction::LocalSet(out_ok_local));
    }
    output_instructions.push(Instruction::Else);
    {
        emit_establish_activation_claim_unchecked(
            requested_local,
            out_ptr_local,
            out_len_local,
            out_ok_local,
            is_memory64,
            output_instructions,
        );
    }
    output_instructions.push(Instruction::End);
}

/// Pair of Wasm local indices holding a slice's `(ptr, len)` descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SliceLocals {
    pub ptr: u32,
    pub len: u32,
}

/// Emits the split descriptor computation when `split_at <= len` is already guaranteed.
pub fn emit_split_activation_claim_unchecked(
    source: SliceLocals,
    split_at_local: u32,
    left: SliceLocals,
    right: SliceLocals,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(source.ptr));
    output_instructions.push(Instruction::LocalSet(left.ptr));
    output_instructions.push(Instruction::LocalGet(split_at_local));
    output_instructions.push(Instruction::LocalSet(left.len));

    output_instructions.push(Instruction::LocalGet(source.ptr));
    output_instructions.push(Instruction::LocalGet(split_at_local));
    emit_addr_add(is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalSet(right.ptr));

    output_instructions.push(Instruction::LocalGet(source.len));
    output_instructions.push(Instruction::LocalGet(split_at_local));
    output_instructions.push(if is_memory64 {
        Instruction::I64Sub
    } else {
        Instruction::I32Sub
    });
    output_instructions.push(Instruction::LocalSet(right.len));
}

pub fn emit_split_activation_claim(
    source: SliceLocals,
    split_at_local: u32,
    left: SliceLocals,
    right: SliceLocals,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(split_at_local));
    output_instructions.push(Instruction::LocalGet(source.len));
    output_instructions.push(if is_memory64 {
        Instruction::I64GtU
    } else {
        Instruction::I32GtU
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    output_instructions.push(Instruction::Unreachable);
    output_instructions.push(Instruction::End);

    emit_split_activation_claim_unchecked(
        source,
        split_at_local,
        left,
        right,
        is_memory64,
        output_instructions,
    );
}

/// Emits the merged slice descriptor when `left.ptr + left.len == right.ptr` is already guaranteed.
pub fn emit_merge_activation_claim_unchecked(
    left: SliceLocals,
    right_len_local: u32,
    merged: SliceLocals,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(left.ptr));
    output_instructions.push(Instruction::LocalSet(merged.ptr));
    output_instructions.push(Instruction::LocalGet(left.len));
    output_instructions.push(Instruction::LocalGet(right_len_local));
    emit_addr_add(is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalSet(merged.len));
}

pub fn emit_merge_activation_claim(
    left: SliceLocals,
    right: SliceLocals,
    merged: SliceLocals,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(left.ptr));
    output_instructions.push(Instruction::LocalGet(left.len));
    emit_addr_add(is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalGet(right.ptr));
    output_instructions.push(if is_memory64 {
        Instruction::I64Ne
    } else {
        Instruction::I32Ne
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    output_instructions.push(Instruction::Unreachable);
    output_instructions.push(Instruction::End);

    emit_merge_activation_claim_unchecked(
        left,
        right.len,
        merged,
        is_memory64,
        output_instructions,
    );
}

fn emit_with_capacity_check<F: FnOnce(&mut Vec<Instruction>)>(
    buffer_length_local: u32,
    out_tag_local: u32,
    out_val_local: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
    body: F,
) {
    output_instructions.push(Instruction::LocalGet(buffer_length_local));
    emit_addr_const(MINIMUM_STATE_BUFFER_BYTES, is_memory64, output_instructions);
    output_instructions.push(if is_memory64 {
        Instruction::I64LtU
    } else {
        Instruction::I32LtU
    });
    output_instructions.push(Instruction::If(BlockType::Empty));
    {
        output_instructions.push(Instruction::I32Const(OUTCOME_REJECTED));
        output_instructions.push(Instruction::LocalSet(out_tag_local));
        output_instructions.push(Instruction::I64Const(0));
        output_instructions.push(Instruction::LocalSet(out_val_local));
    }
    output_instructions.push(Instruction::Else);
    {
        body(output_instructions);
    }
    output_instructions.push(Instruction::End);
}

/// Emits any `FixedActivationAction` call against state buffer `(buf_ptr, buf_len)`.
pub fn emit_fixed_activation_call(
    call: &FixedActivationCall,
    buffer_pointer_local: u32,
    buffer_length_local: u32,
    argument_locals: &[u32],
    worker_function_index: Option<u32>,
    out_tag_local: u32,
    out_val_local: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    match &call.action {
        FixedActivationAction::Prepare { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    // All 40 bytes of the initial state header (`STATE_INITIAL == 0`,
                    // `OUTCOME_RETURNED == 0`, and four zeroed u64 slots) zero in one fill.
                    emit_zero_struct(
                        buffer_pointer_local,
                        MINIMUM_STATE_BUFFER_BYTES,
                        is_memory64,
                        output_instructions,
                    );
                    output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                    output_instructions.push(Instruction::LocalSet(out_tag_local));
                    output_instructions.push(Instruction::I64Const(1));
                    output_instructions.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
        FixedActivationAction::StepSplit { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    output_instructions.push(Instruction::I32Const(STATE_DONE));
                    output_instructions.push(Instruction::I32Eq);
                    output_instructions.push(Instruction::If(BlockType::Empty));
                    {
                        output_instructions.push(Instruction::I32Const(OUTCOME_REJECTED));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));
                        output_instructions.push(Instruction::I64Const(0));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    }
                    output_instructions.push(Instruction::Else);
                    {
                        if let Some(worker) = worker_function_index {
                            output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                            for &argument_local in argument_locals {
                                output_instructions.push(Instruction::LocalGet(argument_local));
                            }
                            output_instructions.push(Instruction::Call(worker));
                            output_instructions.push(Instruction::Drop);
                        }
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I32Load(MemArg {
                            align: 0,
                            offset: OUTCOME_TAG_OFFSET,
                        }));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));

                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I64Load(MemArg {
                            align: 0,
                            offset: ANCHOR_OFFSET,
                        }));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    }
                    output_instructions.push(Instruction::End);
                },
            );
        }
        FixedActivationAction::Park { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    output_instructions.push(Instruction::I32Const(1));
                    output_instructions.push(Instruction::I32Add);
                    output_instructions.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }));
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I32Const(OUTCOME_PARKED));
                    output_instructions.push(Instruction::I32Store(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    if let Some(&anchor) = argument_locals.first() {
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::LocalGet(anchor));
                        output_instructions.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: ANCHOR_OFFSET,
                        }));
                        output_instructions.push(Instruction::I32Const(OUTCOME_PARKED));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));
                        output_instructions.push(Instruction::LocalGet(anchor));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    } else {
                        output_instructions.push(Instruction::I32Const(OUTCOME_PARKED));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I64Load(MemArg {
                            align: 0,
                            offset: ANCHOR_OFFSET,
                        }));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    }
                },
            );
        }
        FixedActivationAction::Resume { .. } | FixedActivationAction::ResumeLease { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    if let Some(&reply) = argument_locals.first() {
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::LocalGet(reply));
                        output_instructions.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: REPLY_SLOT_OFFSET,
                        }));
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                        output_instructions.push(Instruction::I32Store(MemArg {
                            align: 0,
                            offset: OUTCOME_TAG_OFFSET,
                        }));
                        output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));
                        output_instructions.push(Instruction::LocalGet(reply));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    } else {
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                        output_instructions.push(Instruction::I32Store(MemArg {
                            align: 0,
                            offset: OUTCOME_TAG_OFFSET,
                        }));
                        output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                        output_instructions.push(Instruction::LocalSet(out_tag_local));
                        output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                        output_instructions.push(Instruction::I64Load(MemArg {
                            align: 0,
                            offset: REPLY_SLOT_OFFSET,
                        }));
                        output_instructions.push(Instruction::LocalSet(out_val_local));
                    }
                },
            );
        }
        FixedActivationAction::OpenLease { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    emit_addr_load(LEASE_PTR_OFFSET, is_memory64, output_instructions);
                    if !is_memory64 {
                        output_instructions.push(Instruction::I64ExtendI32U);
                    }
                    output_instructions.push(Instruction::LocalSet(out_val_local));
                    output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                    output_instructions.push(Instruction::LocalSet(out_tag_local));
                },
            );
        }
        FixedActivationAction::LeaseGet { .. } => {
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: LEASE_PTR_OFFSET,
                    }));
                    output_instructions.push(Instruction::LocalSet(out_val_local));
                    output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
                    output_instructions.push(Instruction::LocalSet(out_tag_local));
                },
            );
        }
        FixedActivationAction::Step { .. } | FixedActivationAction::ParkLease { .. } => {
            // Handle any additional FixedActivationAction variants (e.g., StepFixed / ParkShared / ParkMutable)
            emit_with_capacity_check(
                buffer_length_local,
                out_tag_local,
                out_val_local,
                is_memory64,
                output_instructions,
                |output_instructions| {
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I32Load(MemArg {
                        align: 0,
                        offset: OUTCOME_TAG_OFFSET,
                    }));
                    output_instructions.push(Instruction::LocalSet(out_tag_local));
                    output_instructions.push(Instruction::LocalGet(buffer_pointer_local));
                    output_instructions.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: ANCHOR_OFFSET,
                    }));
                    output_instructions.push(Instruction::LocalSet(out_val_local));
                },
            );
        }
    }
}

/// Loads `bytes` (1, 2, 4, or 8) unsigned little-endian bytes from `[ptr_loc + offset]` as `i64`.
pub fn emit_load_uint_to_i64(
    ptr_loc: u32,
    offset: u64,
    bytes: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(ptr_loc));
    match bytes {
        1 => {
            output_instructions.push(Instruction::I32Load8U(MemArg { align: 0, offset }));
            output_instructions.push(Instruction::I64ExtendI32U);
        }
        2 => {
            output_instructions.push(Instruction::I32Load16U(MemArg { align: 0, offset }));
            output_instructions.push(Instruction::I64ExtendI32U);
        }
        4 => {
            output_instructions.push(Instruction::I32Load(MemArg { align: 0, offset }));
            output_instructions.push(Instruction::I64ExtendI32U);
        }
        _ => {
            output_instructions.push(Instruction::I64Load(MemArg { align: 0, offset }));
        }
    }
}

/// Emits `[sret_ptr + dst_offset] = addr_val` (4 or 8 bytes depending on target address width).
pub fn emit_store_addr_field(
    sret_ptr_loc: u32,
    destination_offset: u64,
    address_val_location: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(sret_ptr_loc));
    output_instructions.push(Instruction::LocalGet(address_val_location));
    emit_addr_store(destination_offset, is_memory64, output_instructions);
}

/// Emits `[sret_ptr + dst_offset] = (ptr, len)` fat slice descriptor.
pub fn emit_store_slice_field(
    sret_ptr_loc: u32,
    destination_offset: u64,
    ptr_loc: u32,
    len_loc: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    output_instructions.push(Instruction::LocalGet(sret_ptr_loc));
    output_instructions.push(Instruction::LocalGet(ptr_loc));
    emit_addr_store(destination_offset, is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalGet(sret_ptr_loc));
    output_instructions.push(Instruction::LocalGet(len_loc));
    emit_addr_store(
        destination_offset + ptr_sz,
        is_memory64,
        output_instructions,
    );
}

/// Zeroes `size` bytes at `dst_ptr_loc` when `size > 0`.
pub fn emit_zero_struct(
    destination_pointer_location: u32,
    size: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if size > 0 {
        output_instructions.push(Instruction::LocalGet(destination_pointer_location));
        emit_memory_zero_const_len(size, is_memory64, output_instructions);
    }
}

/// Copies `bytes` from `[src_ptr_loc + src_off]` to `[dst_ptr_loc + dst_off]`.
pub fn emit_copy_bytes(
    destination_pointer_location: u32,
    destination_off: u64,
    source_pointer_location: u32,
    source_off: u64,
    bytes: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if bytes == 0 {
        return;
    }
    output_instructions.push(Instruction::LocalGet(destination_pointer_location));
    if destination_off > 0 {
        emit_addr_const(destination_off, is_memory64, output_instructions);
        emit_addr_add(is_memory64, output_instructions);
    }
    output_instructions.push(Instruction::LocalGet(source_pointer_location));
    if source_off > 0 {
        emit_addr_const(source_off, is_memory64, output_instructions);
        emit_addr_add(is_memory64, output_instructions);
    }
    emit_memory_copy_const_len(bytes, is_memory64, output_instructions);
}

/// Initializes a coroutine control block header for a fresh worker execution.
pub fn emit_init_coro_header(
    ctrl_ptr_loc: u32,
    retained_ptr_loc: u32,
    retained_len_loc: u32,
    reply_offset: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    // Zero the entire 96-byte control block header in one `memory.fill` pass
    // (`STATE_INITIAL == 0`, `OUTCOME_RETURNED == 0`, plus all zeroed u64 slots).
    emit_zero_struct(
        ctrl_ptr_loc,
        CORO_HEADER_BYTES,
        is_memory64,
        output_instructions,
    );
    // Store reply_slot = ctrl_ptr + reply_offset.
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_loc));
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_loc));
    if reply_offset > 0 {
        emit_addr_const(reply_offset, is_memory64, output_instructions);
        emit_addr_add(is_memory64, output_instructions);
    }
    if !is_memory64 {
        output_instructions.push(Instruction::I64ExtendI32U);
    }
    output_instructions.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: REPLY_SLOT_OFFSET,
    }));
    // Store original retained slice descriptor.
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_loc));
    output_instructions.push(Instruction::LocalGet(retained_ptr_loc));
    if !is_memory64 {
        output_instructions.push(Instruction::I64ExtendI32U);
    }
    output_instructions.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: CORO_RETAINED_PTR_OFFSET,
    }));
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_loc));
    output_instructions.push(Instruction::LocalGet(retained_len_loc));
    if !is_memory64 {
        output_instructions.push(Instruction::I64ExtendI32U);
    }
    output_instructions.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: CORO_RETAINED_LEN_OFFSET,
    }));
}

/// Stores a scalar reply value into `[dst_ptr_loc + dst_off]` (when `scalar_arg` is used).
pub fn emit_store_scalar_to_mem(
    destination_pointer_location: u32,
    destination_off: u64,
    val_loc: u32,
    sc: ScalarType,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(destination_pointer_location));
    output_instructions.push(Instruction::LocalGet(val_loc));
    emit_scalar_store(sc, destination_off, is_memory64, output_instructions);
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

        // On wasm32, bound >= u32::MAX elides the wrapping i32.gt_u bound check.
        let mut ops32_wide = Vec::new();
        emit_establish_activation_claim(0, 1u64 << 32, 1, 2, 3, false, &mut ops32_wide);
        assert!(!matches!(
            ops32_wide.first(),
            Some(Instruction::LocalGet(0))
        ));
        assert_eq!(ops32_wide.len(), 35);

        // On wasm64, bound = 4 GiB keeps the 64-bit bound check.
        let mut ops64_wide = Vec::new();
        emit_establish_activation_claim(0, 1u64 << 32, 1, 2, 3, true, &mut ops64_wide);
        assert_eq!(ops64_wide.len(), 47);
    }

    #[test]
    fn coro_header_prepare_and_park_resume_avoid_redundant_memory_ops() {
        let mut hdr = Vec::new();
        emit_init_coro_header(0, 1, 2, 112, false, &mut hdr);
        assert!(hdr.contains(&Instruction::MemoryFill(0)));
        assert_eq!(hdr.len(), 18);

        let mut split_u = Vec::new();
        emit_split_activation_claim_unchecked(
            SliceLocals { ptr: 0, len: 1 },
            2,
            SliceLocals { ptr: 3, len: 4 },
            SliceLocals { ptr: 5, len: 6 },
            false,
            &mut split_u,
        );
        assert!(!split_u.contains(&Instruction::Unreachable));
        assert_eq!(split_u.len(), 12);

        let mut merge_u = Vec::new();
        emit_merge_activation_claim_unchecked(
            SliceLocals { ptr: 0, len: 1 },
            3,
            SliceLocals { ptr: 4, len: 5 },
            true,
            &mut merge_u,
        );
        assert!(!merge_u.contains(&Instruction::Unreachable));
        assert_eq!(merge_u.len(), 6);
    }
}
