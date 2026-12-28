// Unit tests for post-allocation AArch64 pairing/post-index/decoding, x86-64
// peepholes/decoding/carry-folding/stack-lane forwarding, spill-reload
// dataflow, and local latency list scheduling.

mod aarch64_control;
mod x86_memory_folds;
mod x86_scalar;

use super::aarch64::decode::{
    PairRegClass, SingleRegClass, decode_aarch64, encode_ldp_stp, encode_post_index_pair,
    encode_post_index_single,
};
use super::aarch64::ldpstp::optimize_aarch64_region;
use super::scheduler::schedule_region;
use super::x86::decode::decode_x86_64;
use super::{optimize_function_fragment, replay_optimized_source};
use machine_code::{
    FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentBlockSpan,
    FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan,
};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionProvenance,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::Architecture;
use target_vocabulary::TerminalPsiProvenance;

fn ldr_x(rt: u32, rn: u32, byte_off: u32) -> u32 {
    debug_assert!(byte_off.is_multiple_of(8));
    0xf940_0000 | ((byte_off / 8) << 10) | (rn << 5) | rt
}

fn str_x(rt: u32, rn: u32, byte_off: u32) -> u32 {
    debug_assert!(byte_off.is_multiple_of(8));
    0xf900_0000 | ((byte_off / 8) << 10) | (rn << 5) | rt
}

fn ldr_q(rt: u32, rn: u32, byte_off: u32) -> u32 {
    debug_assert!(byte_off.is_multiple_of(16));
    0x3dc0_0000 | ((byte_off / 16) << 10) | (rn << 5) | rt
}

fn str_q(rt: u32, rn: u32, byte_off: u32) -> u32 {
    debug_assert!(byte_off.is_multiple_of(16));
    0x3d80_0000 | ((byte_off / 16) << 10) | (rn << 5) | rt
}

fn add_imm(rd: u32, rn: u32, imm12: u32) -> u32 {
    0x9100_0000 | ((imm12 & 0xfff) << 10) | (rn << 5) | rd
}

fn sub_imm(rd: u32, rn: u32, imm12: u32) -> u32 {
    0xd100_0000 | ((imm12 & 0xfff) << 10) | (rn << 5) | rd
}

fn add_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8b00_0000 | (rm << 16) | (rn << 5) | rd
}

fn subs_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xeb00_0000 | (rm << 16) | (rn << 5) | rd
}

fn csel_eq(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9a80_0000 | (rm << 16) | (rn << 5) | rd
}

fn mul_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9b00_7c00 | (rm << 16) | (rn << 5) | rd
}

#[test]
fn pairs_adjacent_64bit_loads_and_stores_into_ldp_stp() {
    let mut loads = [Some(ldr_x(0, 31, 16)), Some(ldr_x(1, 31, 24))];
    assert!(optimize_aarch64_region(&mut loads));
    assert_eq!(
        loads,
        [encode_ldp_stp(true, PairRegClass::X, 0, 1, 31, 16), None]
    );

    // Reversed offset order (`off+8` then `off`) still pairs with canonical `(rt_lo, rt_hi)`.
    let mut rev_stores = [Some(str_x(2, 10, 40)), Some(str_x(3, 10, 32))];
    assert!(optimize_aarch64_region(&mut rev_stores));
    assert_eq!(
        rev_stores,
        [encode_ldp_stp(false, PairRegClass::X, 3, 2, 10, 32), None]
    );
}

#[test]
fn pairs_adjacent_128bit_simd_loads_and_stores() {
    let mut q_loads = [Some(ldr_q(0, 1, 0)), Some(ldr_q(1, 1, 16))];
    assert!(optimize_aarch64_region(&mut q_loads));
    assert_eq!(
        q_loads,
        [encode_ldp_stp(true, PairRegClass::Q, 0, 1, 1, 0), None]
    );

    let mut q_stores = [Some(str_q(4, 2, 32)), Some(str_q(5, 2, 48))];
    assert!(optimize_aarch64_region(&mut q_stores));
    assert_eq!(
        q_stores,
        [encode_ldp_stp(false, PairRegClass::Q, 4, 5, 2, 32), None]
    );
}

#[test]
fn rejects_illegal_ldp_same_dest_and_clobbered_base_and_out_of_range() {
    // Negative twin 1: `ldp x0, x0, [sp, #0]` is CONSTRAINED UNPREDICTABLE on AArch64.
    let mut same_dest = [Some(ldr_x(0, 31, 0)), Some(ldr_x(0, 31, 8))];
    assert!(!optimize_aarch64_region(&mut same_dest));

    // Negative twin 2: first load overwrites base register `x1`, so second load uses new `x1`.
    let mut clobber_base = [Some(ldr_x(1, 1, 0)), Some(ldr_x(2, 1, 8))];
    assert!(!optimize_aarch64_region(&mut clobber_base));

    // Negative twin 3: offset 512 exceeds signed 7-bit scaled range `[-512, 504]` for 64-bit ldp.
    let mut out_of_range = [Some(ldr_x(0, 31, 512)), Some(ldr_x(1, 31, 520))];
    assert!(!optimize_aarch64_region(&mut out_of_range));
}

#[test]
fn aliasing_store_blocks_non_adjacent_ldp_pairing_but_disjoint_allows_it() {
    // Negative twin: unknown-base store `[x5, #0]` may alias `[x1, #8]` -> must NOT pair.
    let mut aliasing = [
        Some(ldr_x(0, 1, 0)),
        Some(str_x(9, 5, 0)),
        Some(ldr_x(2, 1, 8)),
    ];
    assert!(!optimize_aarch64_region(&mut aliasing));

    // Positive twin: same-base disjoint store `[x1, #64]` cannot alias `[x1, #8]` -> pairs!
    let mut disjoint = [
        Some(ldr_x(0, 1, 0)),
        Some(str_x(9, 1, 64)),
        Some(ldr_x(2, 1, 8)),
    ];
    assert!(optimize_aarch64_region(&mut disjoint));
    assert_eq!(
        disjoint,
        [
            encode_ldp_stp(true, PairRegClass::X, 0, 2, 1, 0),
            Some(str_x(9, 1, 64)),
            None
        ]
    );
}

#[test]
fn folds_post_index_single_and_pair_loads_and_stores() {
    // `ldr x0, [x1, #0]; add x1, x1, #8` -> `ldr x0, [x1], #8`
    let mut seq = [Some(ldr_x(0, 1, 0)), Some(add_imm(1, 1, 8))];
    assert!(optimize_aarch64_region(&mut seq));
    assert_eq!(
        seq,
        [
            encode_post_index_single(true, SingleRegClass::X, 0, 1, 8),
            None
        ]
    );

    // `str q2, [x3, #0]; sub x3, x3, #16` -> `str q2, [x3], #-16`
    let mut q_seq = [Some(str_q(2, 3, 0)), Some(sub_imm(3, 3, 16))];
    assert!(optimize_aarch64_region(&mut q_seq));
    assert_eq!(
        q_seq,
        [
            encode_post_index_single(false, SingleRegClass::Q, 2, 3, -16),
            None
        ]
    );

    // Pairing followed by post-index: `ldr x0, [x1, #0]; ldr x2, [x1, #8]; add x1, x1, #16`
    // -> `ldp x0, x2, [x1], #16`!
    let mut pair_post = [
        Some(ldr_x(0, 1, 0)),
        Some(ldr_x(2, 1, 8)),
        Some(add_imm(1, 1, 16)),
    ];
    assert!(optimize_aarch64_region(&mut pair_post));
    assert_eq!(
        pair_post,
        [
            encode_post_index_pair(true, PairRegClass::X, 0, 2, 1, 16),
            None,
            None
        ]
    );
}

#[test]
fn rejects_illegal_post_index_base_eq_rt_sp_intervening_use_and_range() {
    // Negative twin 1: `base == rt` is CONSTRAINED UNPREDICTABLE on AArch64.
    let mut base_eq_rt = [Some(ldr_x(1, 1, 0)), Some(add_imm(1, 1, 8))];
    assert!(!optimize_aarch64_region(&mut base_eq_rt));

    // Negative twin 2: never fold `sp` writeback.
    let mut sp_base = [Some(ldr_x(0, 31, 0)), Some(add_imm(31, 31, 16))];
    assert!(!optimize_aarch64_region(&mut sp_base));

    // Negative twin 3: intervening instruction reads old `x1` -> must NOT hoist update.
    let mut intervening_read = [
        Some(ldr_x(0, 1, 0)),
        Some(add_reg(4, 1, 5)),
        Some(add_imm(1, 1, 8)),
    ];
    assert!(!optimize_aarch64_region(&mut intervening_read));

    // Negative twin 4: `#imm = 256` exceeds signed 9-bit `[-256, 255]`.
    let mut out_of_range = [Some(ldr_x(0, 1, 0)), Some(add_imm(1, 1, 256))];
    assert!(!optimize_aarch64_region(&mut out_of_range));
}

#[test]
fn list_scheduler_hides_load_and_mul_latency_with_independent_ops() {
    // `ldr x0, [x1, #0]` (lat 4)
    // `add x2, x0, x3`   (depends on x0 -> stalls 3 cycles if immediately after)
    // `add x4, x5, x6`   (independent)
    // `add x7, x8, x9`   (independent)
    let words = [
        ldr_x(0, 1, 0),
        add_reg(2, 0, 3),
        add_reg(4, 5, 6),
        add_reg(7, 8, 9),
    ];
    let decoded: Vec<_> = words.iter().copied().map(decode_aarch64).collect();
    let order = schedule_region(&decoded).expect("should separate load->use stall");
    // Load stays first (longest critical path), independent adds interleave before `add x2, x0, x3`.
    assert_eq!(order, vec![0, 2, 3, 1]);

    // Mul latency (3 cycles): `mul x0, x1, x2; add x3, x0, x4; add x5, x6, x7`
    let mul_words = [mul_reg(0, 1, 2), add_reg(3, 0, 4), add_reg(5, 6, 7)];
    let mul_decoded: Vec<_> = mul_words.iter().copied().map(decode_aarch64).collect();
    let mul_order = schedule_region(&mul_decoded).expect("should separate mul->use stall");
    assert_eq!(mul_order, vec![0, 2, 1]);
}

#[test]
fn list_scheduler_respects_war_waw_nzcv_flags_and_memory_aliasing() {
    // NZCV flags: `subs x4, x5, x6` writes NZCV; `csel x7, x8, x9, eq` reads NZCV;
    // a later `subs x10, x11, x12` writes NZCV and MUST NOT move between them!
    let flag_words = [subs_reg(4, 5, 6), csel_eq(7, 8, 9), subs_reg(10, 11, 12)];
    let decoded: Vec<_> = flag_words.iter().copied().map(decode_aarch64).collect();
    assert_eq!(schedule_region(&decoded), None);

    // WAR on x1: `ldr x0, [x1, #0]` reads x1; `add x2, x0, x3` uses x0; `add x1, x5, x6` writes x1.
    // `add x1, x5, x6` may move AFTER `ldr` and BEFORE `add x2` (WAR from 0->2 is satisfied),
    // wait: test WAR in opposite direction: `add x2, x1, x3; add x1, x5, x6` must keep 0 before 1.
    let war_words = [
        ldr_x(0, 10, 0),
        add_reg(2, 0, 1), // reads x1
        add_reg(1, 5, 6), // writes x1 -> WAR with 1!
    ];
    let war_decoded: Vec<_> = war_words.iter().copied().map(decode_aarch64).collect();
    // Node 2 has WAR edge from node 1, so node 2 CANNOT jump ahead of node 1!
    assert_eq!(schedule_region(&war_decoded), None);

    // Conservative memory aliasing: `str x0, [x1, #0]; ldr x2, [x3, #0]; add x4, x2, x5`
    // Unknown bases x1 vs x3 may alias -> `ldr [x3]` cannot hoist above `str [x1]`.
    let mem_words = [str_x(0, 1, 0), ldr_x(2, 3, 0), add_reg(4, 2, 5)];
    let mem_decoded: Vec<_> = mem_words.iter().copied().map(decode_aarch64).collect();
    assert_eq!(schedule_region(&mem_decoded), None);
}

#[test]
fn x86_64_list_scheduler_hides_load_latency_and_preserves_rflags() {
    // 0: mov rax, [rdi]       (48 8b 07) — Load, lat 4, writes rax
    // 1: mov rdx, rax         (48 89 c2) — Move, lat 1, reads rax, writes rdx (no flags)
    // 2: mov r8, r9           (4d 89 c8) — Independent move, lat 1
    let insns: [&[u8]; 3] = [
        &[0x48, 0x8b, 0x07],
        &[0x48, 0x89, 0xc2],
        &[0x4d, 0x89, 0xc8],
    ];
    let decoded: Vec<_> = insns.iter().map(|b| decode_x86_64(b)).collect();
    let order =
        schedule_region(&decoded).expect("should hoist independent mov between load and use");
    assert_eq!(order, vec![0, 2, 1]);

    // Flag-setting ALU ops stay ordered by WAW on RFLAGS:
    // 0: add rax, rbx (48 01 d8)
    // 1: add rcx, rdx (48 01 d1)
    // 2: add r8, r9   (4d 01 c8)
    let flag_insns: [&[u8]; 3] = [
        &[0x48, 0x01, 0xd8],
        &[0x48, 0x01, 0xd1],
        &[0x4d, 0x01, 0xc8],
    ];
    let flag_decoded: Vec<_> = flag_insns.iter().map(|b| decode_x86_64(b)).collect();
    assert_eq!(schedule_region(&flag_decoded), None);
}

#[test]
fn list_scheduler_serializes_barriers_including_preceding_zero_reg_ops() {
    use super::aarch64::decode::DecodedInsn;

    // Positive twin: independent `add` hoists ahead of load->use stall.
    let load = decode_aarch64(ldr_x(0, 1, 0));
    let dep_add = decode_aarch64(add_reg(2, 0, 3));
    let indep_add = decode_aarch64(add_reg(4, 5, 6));
    assert_eq!(
        schedule_region(&[load, dep_add, indep_add]),
        Some(vec![0, 2, 1])
    );

    // Negative twin 1: a barrier between load and independent add must not be crossed.
    assert_eq!(
        schedule_region(&[load, DecodedInsn::BARRIER, indep_add]),
        None
    );

    // Negative twin 2: a zero-register pure instruction (e.g., NOP) before a barrier
    // must stay before the barrier even when the suffix after the barrier has higher
    // critical-path height.
    let nop = DecodedInsn::pure(0, 0, 1);
    assert_eq!(schedule_region(&[nop, DecodedInsn::BARRIER, load]), None);
}

pub(super) fn make_row(
    id: u32,
    offset: u64,
    bytes: Vec<u8>,
    control: FunctionFragmentControlProvenance,
) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control,
    }
}

#[test]
fn x86_64_optimize_function_fragment_pins_trailing_flag_setter_before_branch() {
    // Without pinning, cmp can fill the delay between the load and its use.
    let code: [&[u8]; 4] = [
        &[0x48, 0x8b, 0x03],
        &[0x48, 0x89, 0xc1],
        &[0x48, 0x39, 0xf2],
        &[0x75, 0x00],
    ];
    let bytes = code.concat();
    let mut fragment = make_x86_single_block_fragment(&code);
    opt_x86(&mut fragment);
    assert_eq!(fragment.bytes, bytes);
}

#[test]
fn optimize_function_fragment_and_replay_preserve_prologue_epilogue_and_offsets() {
    let prologue = [0xd100_43ff_u32.to_le_bytes()].concat(); // sub sp, sp, #16
    let epilogue = [0x9100_43ff_u32.to_le_bytes()].concat(); // add sp, sp, #16
    let ret = 0xd65f_03c0_u32.to_le_bytes().to_vec();

    let row_bytes = [
        ldr_x(0, 1, 0).to_le_bytes().to_vec(),
        ldr_x(2, 1, 8).to_le_bytes().to_vec(),
        add_reg(3, 0, 2).to_le_bytes().to_vec(),
        add_reg(4, 5, 6).to_le_bytes().to_vec(),
        ret.clone(),
    ];

    let ret_control = FunctionFragmentControlProvenance::Return {
        psi_return_edge: EdgeId::new(1).unwrap(),
    };

    // Unframed source fragment
    let mut unframed_bytes = Vec::new();
    let mut unframed_rows = Vec::new();
    for (row_byte_index, bytes) in row_bytes.iter().enumerate() {
        let off = unframed_bytes.len() as u64;
        unframed_bytes.extend_from_slice(bytes);
        let ctrl = if row_byte_index == 4 {
            ret_control.clone()
        } else {
            FunctionFragmentControlProvenance::None
        };
        unframed_rows.push(make_row(row_byte_index as u32, off, bytes.clone(), ctrl));
    }
    let unframed = FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: TerminalPsiProvenance::default(),
        byte_count: unframed_bytes.len() as u64,
        bytes: unframed_bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: 20,
            instructions: unframed_rows,
        }],
    };

    // Framed fragment (prologue before block, epilogue before ret)
    let mut framed_bytes = prologue.clone();
    let mut framed_rows = Vec::new();
    let mut epilogue_offset = 0;
    for (row_byte_index, bytes) in row_bytes.iter().enumerate() {
        if row_byte_index == 4 {
            epilogue_offset = framed_bytes.len() as u64;
            framed_bytes.extend_from_slice(&epilogue);
        }
        let off = framed_bytes.len() as u64;
        framed_bytes.extend_from_slice(bytes);
        let ctrl = if row_byte_index == 4 {
            ret_control.clone()
        } else {
            FunctionFragmentControlProvenance::None
        };
        framed_rows.push(make_row(row_byte_index as u32, off, bytes.clone(), ctrl));
    }
    let mut framed = FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: TerminalPsiProvenance::default(),
        byte_count: framed_bytes.len() as u64,
        bytes: framed_bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: prologue.len() as u64,
            byte_count: 24,
            instructions: framed_rows,
        }],
    };
    let mut epilogues = vec![FunctionAppliedFrameEpilogue {
        block: SelectedBlockId(0),
        return_instruction: SelectedInstructionId(4),
        psi_return_edge: EdgeId::new(1).unwrap(),
        function_offset: epilogue_offset,
        byte_count: epilogue.len() as u64,
    }];

    optimize_function_fragment(
        &mut framed,
        &mut epilogues,
        Architecture::Aarch64,
        None,
        None,
    )
    .unwrap();
    let replayed = replay_optimized_source(&unframed, Architecture::Aarch64, None, None).unwrap();

    // 4 bytes saved by pairing `ldr x0` + `ldr x2` into `ldp x0, x2`!
    assert_eq!(framed.byte_count, 24);
    assert_eq!(replayed.byte_count, 16);
    // Epilogue shifted down by 4 bytes (from 20 to 16).
    assert_eq!(epilogues[0].function_offset, 16);
    assert_eq!(&framed.bytes[..4], prologue.as_slice());
    assert_eq!(&framed.bytes[16..20], epilogue.as_slice());
    assert_eq!(&framed.bytes[20..24], ret.as_slice());

    // Pairing compacts the block and keeps the independent adds in source order.
    assert_eq!(framed.blocks[0].instructions.len(), 5);
    assert_eq!(
        framed.blocks[0].instructions[0].bytes,
        encode_ldp_stp(true, PairRegClass::X, 0, 2, 1, 0)
            .unwrap()
            .to_le_bytes()
    );
    assert!(framed.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(
        framed.blocks[0].instructions[2].bytes,
        add_reg(3, 0, 2).to_le_bytes()
    );
    assert_eq!(
        framed.blocks[0].instructions[3].bytes,
        add_reg(4, 5, 6).to_le_bytes()
    );
    for (f_row, r_row) in framed.blocks[0]
        .instructions
        .iter()
        .zip(&replayed.blocks[0].instructions)
    {
        assert_eq!(f_row.instruction, r_row.instruction);
        assert_eq!(f_row.bytes, r_row.bytes);
    }
}

#[test]
fn x86_64_optimize_function_fragment_preserves_foreign_call_stack_argument_contiguity() {
    use semantic_vocabulary::{BoundaryMachineId, InvocationSite, OperationId};

    let call_op = OperationId::new(8).unwrap();
    // Win64-shaped sequence before a foreign call:
    //   0: mov r8, [rbx]          (4-cycle load)
    //   1: lea rax, [rsp + 32]    (foreign stack-arg address, op 8)
    //   2: mov [rax], r8d         (foreign stack-arg store, op 8)
    //   3: mov r9d, 0x12345678    (independent imm32 mov that scheduler would
    //                              otherwise move between 1 and 2 to hide load latency)
    //   4: call rel32             (NormalizedForeignCall, op 8)
    let code: [&[u8]; 5] = [
        &[0x4c, 0x8b, 0x03],                   // mov r8, [rbx]
        &[0x48, 0x8d, 0x44, 0x24, 0x20],       // lea rax, [rsp + 0x20]
        &[0x44, 0x89, 0x00],                   // mov [rax], r8d
        &[0x41, 0xb9, 0x78, 0x56, 0x34, 0x12], // mov r9d, 0x12345678
        &[0xe8, 0x00, 0x00, 0x00, 0x00],       // call rel32
    ];
    let bytes = code.concat();
    let mut offset = 0u64;
    let mut instructions = Vec::with_capacity(code.len());
    for (id, insn_bytes) in code.iter().enumerate() {
        let control = if id == 4 {
            FunctionFragmentControlProvenance::NormalizedForeignCall {
                invocation_site: InvocationSite::Operation(call_op),
                boundary: BoundaryMachineId::new(1).unwrap(),
                ordinal: 0,
            }
        } else {
            FunctionFragmentControlProvenance::None
        };
        let mut row = make_row(id as u32, offset, insn_bytes.to_vec(), control);
        if matches!(id, 1 | 2 | 4) {
            row.provenance.operations.push(call_op);
        }
        offset += insn_bytes.len() as u64;
        instructions.push(row);
    }
    let mut fragment = FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        byte_count: offset,
        bytes: bytes.clone(),
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: offset,
            instructions,
        }],
    };
    let original_unframed = fragment.clone();
    opt_x86(&mut fragment);
    let replayed =
        replay_optimized_source(&original_unframed, Architecture::X86_64, None, None).unwrap();

    // Rows 1 (`lea`) and 2 (`mov [rax], r8d`) must stay strictly adjacent and
    // contiguous so `place_foreign_call` finds an exact contiguous span.
    let rows = &fragment.blocks[0].instructions;
    let lea_pos = rows
        .iter()
        .position(|r| r.instruction == SelectedInstructionId(1))
        .unwrap();
    let store_pos = rows
        .iter()
        .position(|r| r.instruction == SelectedInstructionId(2))
        .unwrap();
    assert_eq!(store_pos, lea_pos + 1);
    assert_eq!(
        rows[lea_pos].offset + rows[lea_pos].bytes.len() as u64,
        rows[store_pos].offset
    );
    assert_eq!(fragment.bytes, replayed.bytes);
}

#[test]
fn x86_peephole_elides_redundant_test_and_folds_mov_zero_and_double_sete() {
    let make_frag = make_x86_single_block_fragment;

    // 1. `and r12, 1; test r12, r12` -> elides `test r12, r12`.
    let mut f1 = make_frag(&[&[0x49, 0x83, 0xe4, 0x01], &[0x4d, 0x85, 0xe4]]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(f1.bytes, vec![0x49, 0x83, 0xe4, 0x01]);
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. `mov eax, 0; add rcx, 1` -> `xor eax, eax; add rcx, 1` (flags dead).
    let mut f2 = make_frag(&[&[0xb8, 0, 0, 0, 0], &[0x48, 0x83, 0xc1, 0x01]]);
    opt_x86(&mut f2);
    assert_eq!(f2.bytes, vec![0x31, 0xc0, 0x48, 0x83, 0xc1, 0x01]);

    // 3. `mov eax, 0` at end of region (flags may be live into branch) -> unchanged.
    let mut f3 = make_frag(&[&[0xb8, 0, 0, 0, 0]]);
    opt_x86(&mut f3);
    assert_eq!(f3.bytes, vec![0xb8, 0, 0, 0, 0]);

    // 4. `sete r8b; movzbl r8b, r8d; test r8, r8; sete r8b; movzbl r8b, r8d; add rax, 1`
    //    -> `setne r8b; movzbl r8b, r8d; add rax, 1`.
    let mut f4 = make_frag(&[
        &[0x41, 0x0f, 0x94, 0xc0],
        &[0x45, 0x0f, 0xb6, 0xc0],
        &[0x4d, 0x85, 0xc0],
        &[0x41, 0x0f, 0x94, 0xc0],
        &[0x45, 0x0f, 0xb6, 0xc0],
        &[0x48, 0x83, 0xc0, 0x01],
    ]);
    opt_x86(&mut f4);
    assert_eq!(
        f4.bytes,
        vec![
            0x41, 0x0f, 0x95, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x48, 0x83, 0xc0, 0x01
        ]
    );
}

#[test]
fn x86_64_spill_reload_elides_redundant_loads_and_forwards_stores() {
    let make_frag = make_x86_single_block_fragment;

    // `mov 0x10(%rsp), %rcx` = [0x48, 0x8b, 0x4c, 0x24, 0x10]
    // `mov %rcx, 0x10(%rsp)` = [0x48, 0x89, 0x4c, 0x24, 0x10]
    // `mov 0x10(%rsp), %rax` = [0x48, 0x8b, 0x44, 0x24, 0x10]
    // `mov %rcx, %rax`       = [0x48, 0x89, 0xc8]
    // `add $1, %rcx`         = [0x48, 0x83, 0xc1, 0x01]
    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x10];
    let st_rcx: &[u8] = &[0x48, 0x89, 0x4c, 0x24, 0x10];
    let ld_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x10];
    let mov_rcx_rax: &[u8] = &[0x48, 0x89, 0xc8];
    let add_rcx: &[u8] = &[0x48, 0x83, 0xc1, 0x01];

    // (a) Repeated reload into same register is deleted.
    let mut f_same = make_frag(&[ld_rcx, ld_rcx]);
    let f_same_orig = f_same.clone();
    opt_x86(&mut f_same);
    assert_eq!(f_same.bytes, ld_rcx);
    assert_eq!(f_same.bytes, replay_x86(&f_same_orig));

    // (b) Store-to-load reload into same register is deleted.
    let mut f_st_same = make_frag(&[st_rcx, ld_rcx]);
    opt_x86(&mut f_st_same);
    assert_eq!(f_st_same.bytes, st_rcx);

    // (c) Store-to-load into different register becomes 3-byte `mov %rcx, %rax`.
    let mut f_st_diff = make_frag(&[st_rcx, ld_rax]);
    opt_x86(&mut f_st_diff);
    assert_eq!(f_st_diff.bytes, [st_rcx, mov_rcx_rax].concat());

    // (d) Register clobber invalidates cached slot; reload is preserved.
    let mut f_clobber = make_frag(&[ld_rcx, add_rcx, ld_rcx]);
    opt_x86(&mut f_clobber);
    assert_eq!(f_clobber.bytes, [ld_rcx, add_rcx, ld_rcx].concat());
}

fn split_last_block(fragment: &mut FunctionFragment, split: usize) {
    let block = SelectedBlockId(fragment.blocks.len() as u32);
    let prefix = fragment.blocks.last_mut().unwrap();
    let instructions = prefix.instructions.split_off(split);
    let offset = instructions[0].offset;
    prefix.byte_count = offset - prefix.offset;
    fragment.blocks.push(FunctionFragmentBlockSpan {
        block,
        offset,
        byte_count: fragment.byte_count - offset,
        instructions,
    });
}

#[test]
fn late_forwarding_sees_a_spill_after_dead_frame_address_removal() {
    let store = &[0x48, 0x89, 0x44, 0x24, 0x58];
    let next_store = &[0x48, 0x89, 0x84, 0x24, 0xa8, 0, 0, 0];
    // The store ends a block. At the successor's entry the original
    // LEA kills RAX, then a reload kills the LEA. Neither block-local
    // peephole sees both sides of the resulting store/reload pair.
    let mut original = make_x86_single_block_fragment(&[
        store,
        &[],
        &[0x48, 0x8d, 0x44, 0x24, 0x58],
        &[0x48, 0x8b, 0x44, 0x24, 0x58],
        next_store,
    ]);
    split_last_block(&mut original, 2);
    let mut fragment = original.clone();
    opt_x86(&mut fragment);
    assert_eq!(fragment.bytes, [store.as_slice(), next_store].concat());
    assert_eq!(fragment.bytes, replay_x86(&original));
    assert_eq!(fragment.blocks[1].instructions[2].offset, 5);
}

#[test]
fn late_forwarding_uses_the_folded_store_across_a_block_boundary() {
    let address = &[0x48, 0x8d, 0x8c, 0x24, 0x10, 1, 0, 0]; // lea rcx, [rsp+0x110]
    let indirect = &[0x48, 0x89, 0x11]; // mov [rcx], rdx
    let kill_address = &[0x48, 0x8b, 0x4c, 0x24, 0x58];
    for (modrm, expected) in [(0x94, &[][..]), (0x84, &[0x48, 0x89, 0xd0][..])] {
        let reload = [0x48, 0x8b, modrm, 0x24, 0x10, 1, 0, 0];
        let mut fragment = make_x86_single_block_fragment(&[
            address,
            indirect,
            kill_address,
            &[],
            &[0x48, 0x89, 0xee],
            &reload,
        ]);
        split_last_block(&mut fragment, 4);
        opt_x86(&mut fragment);
        assert_eq!(
            fragment.blocks[1].instructions[1].bytes.as_slice(),
            expected
        );
        assert!(
            fragment.blocks[0]
                .instructions
                .iter()
                .any(|row| row.bytes.as_slice() == [0x48, 0x89, 0x94, 0x24, 0x10, 1, 0, 0])
        );
    }
}

#[test]
fn aarch64_forwards_a_folded_sp_store_into_the_successor() {
    let address = 0x9100_83e1_u32.to_le_bytes(); // add x1, sp, #32
    let indirect = str_x(0, 1, 0).to_le_bytes();
    let kill_address = 0xd280_0041_u32.to_le_bytes(); // mov x1, #2
    let reload = ldr_x(0, 31, 32).to_le_bytes();
    let mut fragment =
        make_x86_single_block_fragment(&[&address, &indirect, &kill_address, &reload]);
    split_last_block(&mut fragment, 3);
    optimize_function_fragment(&mut fragment, &mut [], Architecture::Aarch64, None, None).unwrap();
    assert_eq!(
        fragment.blocks[0].instructions[1].bytes,
        str_x(0, 31, 32).to_le_bytes()
    );
    assert!(fragment.blocks[1].instructions[0].bytes.is_empty());
}

#[test]
fn indexed_stack_stores_invalidate_private_spills() {
    let store = &[0x48, 0x89, 0x44, 0x24, 0x20];
    let reload = &[0x48, 0x8b, 0x44, 0x24, 0x20];
    for indexed in [
        &[0x4c, 0x89, 0x04, 0x14][..],   // mov [rsp+rdx], r8
        &[0xc5, 0xfc, 0x11, 0x04, 0x14], // vmovups [rsp+rdx], ymm0
    ] {
        let mut fragment = make_x86_single_block_fragment(&[store, indexed, reload]);
        opt_x86(&mut fragment);
        assert_eq!(fragment.blocks[0].instructions[2].bytes, *reload);
    }
    let store = str_x(0, 31, 32).to_le_bytes();
    let indexed = 0xf821_6be2_u32.to_le_bytes(); // str x2, [sp, x1]
    let reload = ldr_x(0, 31, 32).to_le_bytes();
    let mut fragment = make_x86_single_block_fragment(&[&store, &indexed, &reload]);
    optimize_function_fragment(&mut fragment, &mut [], Architecture::Aarch64, None, None).unwrap();
    assert_eq!(fragment.blocks[0].instructions[2].bytes, reload);
}

fn test_frame(
    machine: MachineId,
    slots: Vec<machine_code::LocalStorageFrameSlot>,
) -> machine_code::FunctionTargetFrameLayout {
    use machine_code::{
        FrameUnwindPlan, FunctionTargetFrameLayout, OutgoingAbiFrameArea,
        ReturnAddressFrameCustody, StackProbePlan,
    };
    use register_model::RegisterViewId;
    let frame_size = 0x100;
    FunctionTargetFrameLayout {
        machine,
        contains_call: false,
        stack_pointer: RegisterViewId(0),
        pre_call_stack_alignment: 16,
        frame_size_bytes: frame_size,
        red_zone_resident_bytes: 0,
        abi_stack_alignment_bytes: 16,
        outgoing_abi_area: OutgoingAbiFrameArea {
            byte_size: 0,
            shadow_bytes: 0,
        },
        local_storage_slots: slots,
        stable_address_loans: Vec::new(),
        allocated_facts: Default::default(),
        callee_save_slots: Vec::new(),
        return_address: ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: frame_size,
            size_bytes: 8,
        },
        stack_probe: StackProbePlan {
            interval_bytes: 4096,
            touches: 0,
        },
        unwind: FrameUnwindPlan {
            restores: Vec::new(),
            released_bytes: frame_size,
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: frame_size,
                size_bytes: 8,
            },
        },
        use_vex_xmm_saves: false,
    }
}

fn private_slot_frame(
    machine: MachineId,
    offset: u64,
    size: u32,
) -> machine_code::FunctionTargetFrameLayout {
    let mut frame = test_frame(
        machine,
        vec![machine_code::LocalStorageFrameSlot {
            id: selected_instructions::LocalStorageSlotId::Spill {
                register: selected_instructions::VirtualRegisterId(0),
            },
            frame_offset_bytes: offset,
            size_bytes: size,
            alignment_bytes: 8,
        }],
    );
    frame.set_allocated_facts(Box::new([true]), Box::new([]));
    frame
}

pub(super) fn private_slot_facts(offset: u64, size: u32) -> super::FrameSlotEscapeFacts {
    let frame = private_slot_frame(MachineId::new(1).unwrap(), offset, size);
    super::FrameSlotEscapeFacts::from_layout(&frame)
}

#[test]
fn private_reload_requires_matching_frame_and_no_untracked_address() {
    let load: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10];
    let indirect: &[u8] = &[0x48, 0x89, 0x07];
    let original = make_x86_single_block_fragment(&[&[], load, indirect, load]);
    let layout = private_slot_frame(original.machine, 16, 8);
    let other = private_slot_frame(MachineId::new(2).unwrap(), 16, 8);
    let forward = |family, frame| {
        let mut fragment = original.clone();
        fragment.blocks[0].instructions[0].alternative.family = family;
        super::spill_reload::eliminate_redundant_spill_reloads(
            &mut fragment,
            Architecture::X86_64,
            frame,
        );
        fragment.blocks[0].instructions[3].bytes.is_empty()
    };
    assert!(forward(MachineAlternativeFamily::CopyI64, Some(&layout)));
    assert!(!forward(MachineAlternativeFamily::CopyI64, None));
    assert!(!forward(MachineAlternativeFamily::CopyI64, Some(&other)));
    let mut exposed = layout.clone();
    exposed.set_allocated_facts(Box::new([false]), Box::new([]));
    let mut missing = layout.clone();
    missing.set_allocated_facts(Box::new([]), Box::new([]));
    assert!(!forward(MachineAlternativeFamily::CopyI64, Some(&missing)));
    for family in [
        MachineAlternativeFamily::FrameAddress,
        MachineAlternativeFamily::HostedWriteByteI32,
        MachineAlternativeFamily::SaveFloatingControl,
        MachineAlternativeFamily::RestoreFloatingControl,
    ] {
        assert!(!forward(family, Some(&exposed)));
    }
}

#[test]
fn overwritten_spills_require_exact_coverage_and_no_observer() {
    let store = &[0x48, 0x89, 0x44, 0x24, 0x20];
    let overwrite = &[0x48, 0x89, 0x54, 0x24, 0x20];
    let mut fragment = make_x86_single_block_fragment(&[store, &[], overwrite]);
    let frame = private_slot_frame(fragment.machine, 32, 8);
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        Architecture::X86_64,
        None,
        Some(&frame),
    )
    .unwrap();
    assert_eq!(fragment.bytes, overwrite.as_slice());
    let partial = &[0x89, 0x54, 0x24, 0x20];
    let mut fragment = make_x86_single_block_fragment(&[store, partial]);
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        Architecture::X86_64,
        None,
        Some(&frame),
    )
    .unwrap();
    assert_eq!(fragment.bytes.len(), store.len() + partial.len());
    let mut fragment = make_x86_single_block_fragment(&[store, &[], overwrite]);
    fragment.blocks[0].instructions[1].alternative.family = MachineAlternativeFamily::MemoryFence;
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        Architecture::X86_64,
        None,
        Some(&frame),
    )
    .unwrap();
    assert_eq!(fragment.bytes, [store.as_slice(), overwrite].concat());
    let address = &[0x48, 0x8d, 0x4c, 0x24, 0x20];
    let mut escaped = make_x86_single_block_fragment(&[address, store, overwrite]);
    escaped.blocks[0].instructions[0].alternative.family = MachineAlternativeFamily::FrameAddress;
    opt_x86(&mut escaped);
    assert!(
        escaped
            .instructions()
            .any(|row| row.bytes.as_slice() == store)
    );

    let first = str_x(0, 31, 32).to_le_bytes();
    let last = str_x(2, 31, 32).to_le_bytes();
    let mut fragment = make_x86_single_block_fragment(&[&first, &[], &last]);
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        Architecture::Aarch64,
        None,
        Some(&frame),
    )
    .unwrap();
    assert_eq!(fragment.bytes, last);
}

#[test]
fn x86_64_spill_reload_call_clobbers_caller_saved_and_preserves_callee_saved() {
    use selected_instructions::SelectedCallTarget;
    use target_vocabulary::CallSiteOwner;

    let call_control = FunctionFragmentControlProvenance::InternalCall {
        target: SelectedCallTarget::Machine(MachineId::new(9).unwrap()),
        owner: CallSiteOwner::Operation(semantic_vocabulary::OperationId::new(1).unwrap()),
    };

    // `mov 0x10(%rsp), %rbx` (callee-saved) = [0x48, 0x8b, 0x5c, 0x24, 0x10]
    // `mov 0x18(%rsp), %rcx` (caller-saved) = [0x48, 0x8b, 0x4c, 0x24, 0x18]
    // `call rel32`                          = [0xe8, 0, 0, 0, 0]
    let ld_rbx: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10];
    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x18];
    let call_bytes: &[u8] = &[0xe8, 0, 0, 0, 0];

    let build = |with_escape: bool| {
        let mut rows = Vec::new();
        let mut bytes = Vec::new();
        let mut offset = 0u64;
        let mut push_row = |id: u32,
                            b: &[u8],
                            control: FunctionFragmentControlProvenance,
                            family: MachineAlternativeFamily| {
            let mut row = make_row(id, offset, b.to_vec(), control);
            row.alternative.family = family;
            offset += b.len() as u64;
            bytes.extend_from_slice(b);
            rows.push(row);
        };
        if with_escape {
            // `lea 0x10(%rsp), %rdi` = [0x48, 0x8d, 0x7c, 0x24, 0x10]
            push_row(
                0,
                &[0x48, 0x8d, 0x7c, 0x24, 0x10],
                FunctionFragmentControlProvenance::None,
                MachineAlternativeFamily::FrameAddress,
            );
        }
        push_row(
            1,
            ld_rbx,
            FunctionFragmentControlProvenance::None,
            MachineAlternativeFamily::Load64Frame,
        );
        push_row(
            2,
            ld_rcx,
            FunctionFragmentControlProvenance::None,
            MachineAlternativeFamily::Load64Frame,
        );
        push_row(
            3,
            call_bytes,
            call_control.clone(),
            MachineAlternativeFamily::CopyI64,
        );
        push_row(
            4,
            ld_rbx,
            FunctionFragmentControlProvenance::None,
            MachineAlternativeFamily::Load64Frame,
        );
        push_row(
            5,
            ld_rcx,
            FunctionFragmentControlProvenance::None,
            MachineAlternativeFamily::Load64Frame,
        );
        FunctionFragment {
            machine: MachineId::new(2).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: offset,
            bytes,
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: offset,
                instructions: rows,
            }],
        }
    };

    // Without stack escape: callee-saved `%rbx` reload after call is deleted,
    // while caller-saved `%rcx` reload after call is kept.
    let mut no_escape = build(false);
    let mut frame = private_slot_frame(no_escape.machine, 16, 16);
    frame.contains_call = true;
    optimize_function_fragment(
        &mut no_escape,
        &mut [],
        Architecture::X86_64,
        None,
        Some(&frame),
    )
    .unwrap();
    assert!(no_escape.blocks[0].instructions[3].bytes.is_empty());
    assert_eq!(no_escape.blocks[0].instructions[4].bytes, ld_rcx);

    // With stack escape (`FrameAddress`): callee could alias stack slots, so
    // BOTH reloads after call are conservatively preserved.
    let mut with_escape = build(true);
    opt_x86(&mut with_escape);
    assert_eq!(with_escape.blocks[0].instructions[4].bytes, ld_rbx);
    assert_eq!(with_escape.blocks[0].instructions[5].bytes, ld_rcx);
}

#[test]
fn x86_64_spill_reload_propagates_across_switch_chain_blocks() {
    use machine_code::{
        FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
        FunctionFragmentConditionalBranchPredicate,
    };

    // Block 0: mov 0x10(%rsp), %rcx; cmp $5, %rcx; je B2 (fallthrough B1)
    // Block 1: mov 0x10(%rsp), %rcx (REDUNDANT -> deleted!); cmp $7, %rcx; je B2 (fallthrough B2)
    // Block 2: ret
    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x10];
    let cmp5: &[u8] = &[0x48, 0x83, 0xf9, 0x05];
    let cmp7: &[u8] = &[0x48, 0x83, 0xf9, 0x07];
    let je_stub: &[u8] = &[0x74, 0x00];
    let ret: &[u8] = &[0xc3];

    let make_cond_branch = |id: u32, offset: u64, src: u32, taken: u32, fall: u32| {
        let mut row = make_row(
            id,
            offset,
            je_stub.to_vec(),
            FunctionFragmentControlProvenance::None,
        );
        row.branch = Some(std::sync::Arc::new(
            FunctionFragmentBranchEvidence::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: FunctionFragmentConditionalBranchPredicate::ZeroV1,
                    source_block: SelectedBlockId(src),
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(taken),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(fall),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(
                        selected_instructions::MachineEncodedEffects::fallthrough_v1(
                            vec![],
                            vec![],
                        ),
                    ),
                    decoded_register_reads: std::sync::Arc::from([]),
                },
            ),
        ));
        row
    };

    let mut offset = 0u64;
    let mut bytes = Vec::new();
    let push_plain = |rows: &mut Vec<FunctionFragmentInstructionSpan>,
                      offset: &mut u64,
                      bytes: &mut Vec<u8>,
                      id: u32,
                      b: &[u8]| {
        rows.push(make_row(
            id,
            *offset,
            b.to_vec(),
            FunctionFragmentControlProvenance::None,
        ));
        *offset += b.len() as u64;
        bytes.extend_from_slice(b);
    };

    let b0_start = offset;
    let mut b0_rows = Vec::new();
    push_plain(&mut b0_rows, &mut offset, &mut bytes, 0, ld_rcx);
    push_plain(&mut b0_rows, &mut offset, &mut bytes, 1, cmp5);
    b0_rows.push(make_cond_branch(2, offset, 0, 2, 1));
    offset += je_stub.len() as u64;
    bytes.extend_from_slice(je_stub);
    let b0_len = offset - b0_start;

    let b1_start = offset;
    let mut b1_rows = Vec::new();
    push_plain(&mut b1_rows, &mut offset, &mut bytes, 3, ld_rcx);
    push_plain(&mut b1_rows, &mut offset, &mut bytes, 4, cmp7);
    b1_rows.push(make_cond_branch(5, offset, 1, 2, 2));
    offset += je_stub.len() as u64;
    bytes.extend_from_slice(je_stub);
    let b1_len = offset - b1_start;

    let b2_start = offset;
    let b2_rows = vec![make_row(
        6,
        offset,
        ret.to_vec(),
        FunctionFragmentControlProvenance::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    )];
    offset += ret.len() as u64;
    bytes.extend_from_slice(ret);
    let b2_len = offset - b2_start;

    let mut fragment = FunctionFragment {
        machine: MachineId::new(3).unwrap(),
        attachment: None,
        provenance: Default::default(),
        byte_count: offset,
        bytes,
        blocks: vec![
            FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: b0_start,
                byte_count: b0_len,
                instructions: b0_rows,
            },
            FunctionFragmentBlockSpan {
                block: SelectedBlockId(1),
                offset: b1_start,
                byte_count: b1_len,
                instructions: b1_rows,
            },
            FunctionFragmentBlockSpan {
                block: SelectedBlockId(2),
                offset: b2_start,
                byte_count: b2_len,
                instructions: b2_rows,
            },
        ],
    };

    let orig = fragment.clone();
    opt_x86(&mut fragment);
    // Block 1's redundant `mov 0x10(%rsp), %rcx` was deleted!
    assert!(fragment.blocks[1].instructions[0].bytes.is_empty());
    assert_eq!(fragment.blocks[0].instructions[0].bytes, ld_rcx);
    assert_eq!(fragment.bytes, replay_x86(&orig));

    // The taken path stored RDI, while fallthrough stored RAX. Even
    // after eliminating the dead LEA the adjacent reload is required.
    let store_rdi = &[0x48, 0x89, 0x7c, 0x24, 0x10];
    let store_rax = &[0x48, 0x89, 0x44, 0x24, 0x10];
    let address = &[0x48, 0x8d, 0x44, 0x24, 0x10];
    let reload = &[0x48, 0x8b, 0x44, 0x24, 0x10];
    let mut join =
        make_x86_single_block_fragment(&[store_rdi, je_stub, store_rax, address, reload, ret]);
    join.blocks[0].instructions[1] = make_cond_branch(1, 5, 0, 2, 1);
    split_last_block(&mut join, 2);
    split_last_block(&mut join, 2);
    opt_x86(&mut join);
    assert!(join.blocks[1].instructions[1].bytes.is_empty());
    assert_eq!(join.blocks[2].instructions[0].bytes, *reload);
}

#[test]
fn aarch64_spill_reload_elides_same_reg_and_forwards_cross_reg() {
    // `ldr x0, [sp, #16]` = 0xf940_0be0
    // `ldr x2, [sp, #16]` = 0xf940_0be2
    // `mov x2, x0` (`orr x2, xzr, x0`) = 0xaa00_03e2
    let ldr_x0 = 0xf940_0be0_u32.to_le_bytes();
    let ldr_x2 = 0xf940_0be2_u32.to_le_bytes();
    let mov_x2_x0 = 0xaa00_03e2_u32.to_le_bytes();

    let mut fragment = make_x86_single_block_fragment(&[&ldr_x0, &ldr_x0, &ldr_x2]);
    fragment.machine = MachineId::new(4).unwrap();

    let orig = fragment.clone();
    optimize_function_fragment(&mut fragment, &mut [], Architecture::Aarch64, None, None).unwrap();
    assert_eq!(fragment.blocks[0].instructions[0].bytes, ldr_x0);
    assert!(fragment.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(fragment.blocks[0].instructions[2].bytes, mov_x2_x0);
    assert_eq!(
        fragment.bytes,
        replay_optimized_source(&orig, Architecture::Aarch64, None, None)
            .unwrap()
            .bytes
    );
}

fn opt_x86(fragment: &mut FunctionFragment) {
    optimize_function_fragment(fragment, &mut [], Architecture::X86_64, None, None).unwrap();
}

fn replay_x86(fragment: &FunctionFragment) -> Vec<u8> {
    replay_optimized_source(fragment, Architecture::X86_64, None, None)
        .unwrap()
        .bytes
}

pub(super) fn make_x86_single_block_fragment(insns: &[&[u8]]) -> FunctionFragment {
    let mut bytes = Vec::new();
    let mut instructions = Vec::new();
    let mut offset = 0u64;
    for (instruction_index, instruction) in insns.iter().enumerate() {
        bytes.extend_from_slice(instruction);
        instructions.push(make_row(
            instruction_index as u32,
            offset,
            instruction.to_vec(),
            FunctionFragmentControlProvenance::None,
        ));
        offset += instruction.len() as u64;
    }
    FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        byte_count: offset,
        bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: offset,
            instructions,
        }],
    }
}

#[test]
fn x86_peephole_rule_a_folds_lea_into_scalar_and_vex_mem_ops_with_edge_cases() {
    // 1. Two back-to-back `lea disp(%rdi), %rax; vmovups %ymm0, (%rax)` followed by `xor %eax, %eax`
    //    -> both `lea`s eliminated, `vmovups %ymm0, 0x20(%rdi)` and `vmovups %ymm0, 0x40(%rdi)`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x48, 0x8d, 0x47, 0x20], // lea 0x20(%rdi), %rax
        &[0xc5, 0xfc, 0x11, 0x00], // vmovups %ymm0, (%rax)
        &[0x48, 0x8d, 0x47, 0x40], // lea 0x40(%rdi), %rax
        &[0xc5, 0xfc, 0x11, 0x00], // vmovups %ymm0, (%rax)
        &[0x31, 0xc0],             // xor %eax, %eax (kills %rax)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(
        f1.bytes,
        vec![
            0xc5, 0xfc, 0x11, 0x47, 0x20, // vmovups %ymm0, 0x20(%rdi)
            0xc5, 0xfc, 0x11, 0x47, 0x40, // vmovups %ymm0, 0x40(%rdi)
            0x31, 0xc0, // xor %eax, %eax
        ]
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. 2-byte VEX (`0xC5`) -> 3-byte VEX (`0xC4`) promotion when base is `r9` (`r8..r15`)
    //    plus `r13` (`mod=1 disp8=0`) temp with `r8 + r12*2` SIB, plus `r12` (`sib=0x24`) temp
    //    with `0x30(%rsp)`.
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x49, 0x8d, 0x81, 0xb0, 0x05, 0x00, 0x00], // lea 0x5b0(%r9), %rax
        &[0xc5, 0xfc, 0x10, 0x20],                   // vmovups (%rax), %ymm4 (2-byte VEX)
        &[0x31, 0xc0],                               // xor %eax, %eax (kills %rax)
        &[0x4f, 0x8d, 0x2c, 0x60],                   // lea (%r8, %r12, 2), %r13
        &[0xc4, 0xc1, 0x79, 0x6e, 0x65, 0x00],       // vmovd 0(%r13), %xmm4
        &[0x45, 0x31, 0xed],                         // xor %r13d, %r13d (kills %r13)
        &[0x4c, 0x8d, 0x64, 0x24, 0x30],             // lea 0x30(%rsp), %r12
        &[0xc4, 0xc1, 0x7a, 0x7e, 0x04, 0x24],       // vmovq (%r12), %xmm0
        &[0x45, 0x31, 0xe4],                         // xor %r12d, %r12d (kills %r12)
    ]);
    opt_x86(&mut f2);
    assert_eq!(
        f2.bytes,
        vec![
            0xc4, 0xc1, 0x7c, 0x10, 0xa1, 0xb0, 0x05, 0x00, 0x00, // vmovups 0x5b0(%r9), %ymm4
            0x31, 0xc0, // xor %eax, %eax
            0xc4, 0x81, 0x79, 0x6e, 0x24, 0x60, // vmovd (%r8, %r12, 2), %xmm4
            0x45, 0x31, 0xed, // xor %r13d, %r13d
            0xc5, 0xfa, 0x7e, 0x44, 0x24,
            0x30, // vmovq 0x30(%rsp), %xmm0 (demoted to 2-byte VEX!)
            0x45, 0x31, 0xe4, // xor %r12d, %r12d
        ]
    );

    // 3. Scalar load overwriting `%tmp` itself folds even at end of region (`%r8` is dead).
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x4c, 0x8d, 0x04, 0x38], // lea (%rax, %rdi, 1), %r8
        &[0x4d, 0x8b, 0x00],       // mov (%r8), %r8
    ]);
    opt_x86(&mut f3);
    assert_eq!(f3.bytes, vec![0x4c, 0x8b, 0x04, 0x38]); // mov (%rax, %rdi, 1), %r8

    // 4. Negative: `%tmp` live at end of region (store does not kill `%rax`) -> unchanged.
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x48, 0x8d, 0x47, 0x20], // lea 0x20(%rdi), %rax
        &[0xc5, 0xfc, 0x11, 0x00], // vmovups %ymm0, (%rax)
    ]);
    let f4_before = f4.bytes.clone();
    opt_x86(&mut f4);
    assert_eq!(f4.bytes, f4_before);

    // 5. Negative: RIP-relative `lea 0x10(%rip), %rax; mov (%rax), %rax` -> unchanged.
    let mut f5 = make_x86_single_block_fragment(&[
        &[0x48, 0x8d, 0x05, 0x10, 0x00, 0x00, 0x00], // lea 0x10(%rip), %rax
        &[0x48, 0x8b, 0x00],                         // mov (%rax), %rax
    ]);
    let f5_before = f5.bytes.clone();
    opt_x86(&mut f5);
    assert_eq!(f5.bytes, f5_before);

    // 6. Negative: `mov %rax, (%rax)` (store reads `%rax` as value) -> unchanged.
    let mut f6 = make_x86_single_block_fragment(&[
        &[0x48, 0x8d, 0x47, 0x20], // lea 0x20(%rdi), %rax
        &[0x48, 0x89, 0x00],       // mov %rax, (%rax)
        &[0x31, 0xc0],             // xor %eax, %eax
    ]);
    let f6_before = f6.bytes.clone();
    opt_x86(&mut f6);
    assert_eq!(f6.bytes, f6_before);
}

#[test]
fn x86_peephole_rule_b_folds_vex_load_into_alu_and_chains_with_rule_a() {
    // 1. 3-instruction chain (Rule A + Rule B):
    //    `lea 0x730(%r9), %rax; vmovups (%rax), %ymm4; vpmaddwd %ymm4, %ymm1, %ymm4; xor %eax, %eax`
    //    -> `vpmaddwd 0x730(%r9), %ymm1, %ymm4; xor %eax, %eax`
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x49, 0x8d, 0x81, 0x30, 0x07, 0x00, 0x00], // lea 0x730(%r9), %rax
        &[0xc5, 0xfc, 0x10, 0x20],                   // vmovups (%rax), %ymm4
        &[0xc5, 0xf5, 0xf5, 0xe4],                   // vpmaddwd %ymm4, %ymm1, %ymm4
        &[0x31, 0xc0],                               // xor %eax, %eax
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(
        f1.bytes,
        vec![
            0xc4, 0xc1, 0x75, 0xf5, 0xa1, 0x30, 0x07, 0x00,
            0x00, // vpmaddwd 0x730(%r9), %ymm1, %ymm4
            0x31, 0xc0, // xor %eax, %eax
        ]
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Commutative operand swap: `vmovdqu (%rdi), %ymm2; vpaddw %ymm3, %ymm2, %ymm2`
    //    (`vvvv == ymm2`, `rm == ymm3`) -> `vpaddw (%rdi), %ymm3, %ymm2`
    let mut f2 = make_x86_single_block_fragment(&[
        &[0xc5, 0xfe, 0x6f, 0x17], // vmovdqu (%rdi), %ymm2
        &[0xc5, 0xed, 0xfd, 0xd3], // vpaddw %ymm3, %ymm2, %ymm2 (vvvv=2, rm=3, reg=2)
    ]);
    opt_x86(&mut f2);
    assert_eq!(f2.bytes, vec![0xc5, 0xe5, 0xfd, 0x17]); // vpaddw (%rdi), %ymm3, %ymm2 (vvvv=3, rm=(%rdi), reg=2)

    // 3. Non-commutative `vpsubw`: does NOT swap when `vvvv == tmp` (`vpsubw %ymm3, %ymm2, %ymm2`).
    let mut f3 = make_x86_single_block_fragment(&[
        &[0xc5, 0xfe, 0x6f, 0x17], // vmovdqu (%rdi), %ymm2
        &[0xc5, 0xed, 0xf9, 0xd3], // vpsubw %ymm3, %ymm2, %ymm2
    ]);
    let f3_before = f3.bytes.clone();
    opt_x86(&mut f3);
    assert_eq!(f3.bytes, f3_before);

    // 4. Negative: width mismatch (128-bit load into 256-bit ALU) -> unchanged.
    let mut f4 = make_x86_single_block_fragment(&[
        &[0xc5, 0xfa, 0x6f, 0x17], // vmovdqu (%rdi), %xmm2 (L=0)
        &[0xc5, 0xe5, 0xfd, 0xd2], // vpaddw %ymm2, %ymm3, %ymm2 (L=1)
    ]);
    let f4_before = f4.bytes.clone();
    opt_x86(&mut f4);
    assert_eq!(f4.bytes, f4_before);

    // 5. Negative: `%ymm4` live at end (`dst == ymm5 != ymm4`) -> unchanged.
    let mut f5 = make_x86_single_block_fragment(&[
        &[0xc5, 0xfc, 0x10, 0x27], // vmovups (%rdi), %ymm4
        &[0xc5, 0xf5, 0xf5, 0xec], // vpmaddwd %ymm4, %ymm1, %ymm5
    ]);
    let f5_before = f5.bytes.clone();
    opt_x86(&mut f5);
    assert_eq!(f5.bytes, f5_before);
}

#[test]
fn x86_dword_forwarding_preserves_zero_extension_and_invalidates_overlaps() {
    let store: &[u8] = &[0x44, 0x89, 0x54, 0x24, 0xf0]; // [rsp-16] <- r10d
    let reload: &[u8] = &[0x8b, 0x44, 0x24, 0xf0];
    let optimize = |instructions: &[&[u8]]| {
        let mut fragment = make_x86_single_block_fragment(instructions);
        opt_x86(&mut fragment);
        fragment.bytes
    };
    assert_eq!(
        optimize(&[store, reload]),
        [store, &[0x44, 0x89, 0xd0]].concat()
    );
    let self_reload = &[0x44, 0x8b, 0x54, 0x24, 0xf0];
    assert_eq!(
        optimize(&[store, self_reload]),
        [store, &[0x45, 0x89, 0xd2]].concat()
    );
    for conflict in [
        &[0x89, 0x4c, 0x24, 0xf2][..], // overlapping store
        &[0x49, 0x83, 0xc2, 1],        // r10 changed
    ] {
        let instructions = [store, conflict, reload];
        assert_eq!(optimize(&instructions), instructions.concat());
    }
    for different in [
        &[0x48, 0x8b, 0x44, 0x24, 0xf0][..], // wider
        &[0x41, 0x8b, 0x44, 0x24, 0xf0],     // r12 base
        &[0x42, 0x8b, 0x44, 0x24, 0xf0],     // r12 index
    ] {
        assert_eq!(optimize(&[store, different]), [store, different].concat());
    }
}

#[test]
fn x86_scalar_load_folding_respects_dependencies_and_operand_order() {
    use super::x86::peephole::optimize_x86_64_region;
    let optimize = |instructions: &[&[u8]], live| {
        let mut fragment = make_x86_single_block_fragment(instructions);
        let rows = &mut fragment.blocks[0].instructions;
        optimize_x86_64_region(rows, false, live);
        rows.iter()
            .flat_map(|row| row.bytes.iter().copied())
            .collect::<Vec<_>>()
    };
    let dead_temp = u16::MAX ^ (1 << 9);
    let load: &[u8] = &[0x4f, 0x8b, 0x4c, 0x93, 0x20]; // r9 <- [r11+r10*4+32]
    let shift: &[u8] = &[0x48, 0xc1, 0xe8, 3];
    for (opcode, memory) in [
        (0x01, 0x03),
        (0x09, 0x0b),
        (0x21, 0x23),
        (0x29, 0x2b),
        (0x31, 0x33),
        (0x39, 0x3b),
        (0x3b, 0x39),
    ] {
        let operation = [0x4c, opcode, 0xc8];
        let inputs = [load, shift, &operation];
        assert_eq!(
            optimize(&[load, &operation], dead_temp),
            [0x4b, memory, 0x44, 0x93, 0x20]
        );
        assert_eq!(optimize(&inputs, dead_temp), inputs.concat());
        assert_eq!(optimize(&inputs, u16::MAX), inputs.concat());
    }
    let compare: &[u8] = &[0x4c, 0x39, 0xc8];
    for intervening in [
        &[0x49, 0x83, 0xc2, 1][..], // index
        &[0x49, 0x83, 0xc3, 1],     // base
        &[0x4c, 0x01, 0xc8],        // second use
        &[0x48, 0x89, 0x08],        // possible alias
        &[0x0f, 0xae, 0xe8],        // fence
    ] {
        let inputs = [load, intervening, compare];
        assert_eq!(optimize(&inputs, dead_temp), inputs.concat());
    }
    // A two-address span first copies r9 into rax, then combines it with rdx.
    for (suffix, folded) in [
        (&[0x48, 0x01, 0xd0][..], &[0x4b, 0x03, 0x44, 0x93, 0x20][..]),
        (&[0x48, 0x09, 0xd0], &[0x4b, 0x0b, 0x44, 0x93, 0x20]),
        (&[0x48, 0x21, 0xd0], &[0x4b, 0x23, 0x44, 0x93, 0x20]),
        (&[0x48, 0x31, 0xd0], &[0x4b, 0x33, 0x44, 0x93, 0x20]),
        (
            &[0x48, 0x0f, 0xaf, 0xc2],
            &[0x4b, 0x0f, 0xaf, 0x44, 0x93, 0x20],
        ),
    ] {
        let pair = [&[0x4c, 0x89, 0xc8], suffix].concat();
        assert_eq!(
            optimize(&[load, &pair], dead_temp),
            [&[0x48, 0x89, 0xd0], folded].concat()
        );
    }
    for pair in [
        &[0x4c, 0x89, 0xc8, 0x48, 0x29, 0xd0][..], // subtraction in the wrong order
        &[0x4d, 0x89, 0xcb, 0x49, 0x01, 0xd3],     // overwrites the address
        &[0x4c, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0x90], // extra instruction
    ] {
        assert_eq!(optimize(&[load, pair], dead_temp), [load, pair].concat());
    }
    let copy: &[u8] = &[0x4c, 0x89, 0xc8];
    let reverse: &[u8] = &[0x49, 0x89, 0xc1];
    assert_eq!(optimize(&[copy, reverse], u16::MAX), copy);
    // mov rax, r9; imul rdx, rax -> imul rdx, r9
    assert_eq!(
        optimize(&[copy, &[0x48, 0x0f, 0xaf, 0xd0]], u16::MAX ^ 1),
        [0x49, 0x0f, 0xaf, 0xd1]
    );
    assert_eq!(
        optimize(&[load, copy], dead_temp),
        [0x4b, 0x8b, 0x44, 0x93, 0x20]
    );
}

#[test]
fn x86_peephole_folds_dead_reloads_into_immediate_comparisons() {
    // Reload r9 from [rsp+24], then compare against a sign-extended -1.
    let reload: &[u8] = &[0x4c, 0x8b, 0x4c, 0x24, 0x18];
    let compare: &[u8] = &[0x49, 0x83, 0xf9, 0xff];
    let overwrite: &[u8] = &[0x45, 0x31, 0xc9];
    let mut fragment = make_x86_single_block_fragment(&[reload, compare, overwrite]);
    let original = fragment.clone();
    opt_x86(&mut fragment);
    assert_eq!(
        fragment.bytes,
        [0x48, 0x83, 0x7c, 0x24, 0x18, 0xff, 0x45, 0x31, 0xc9]
    );
    assert_eq!(fragment.bytes, replay_x86(&original));

    // A 32-bit load with an extended base and index needs REX.XB but no REX.W/R.
    for (opcode, register_form, memory_form) in [(0x81, 0xf9, 0x7c), (0xf7, 0xc1, 0x44)] {
        let mut fragment = make_x86_single_block_fragment(&[
            &[0x47, 0x8b, 0x4c, 0x93, 0x20], // mov r9d, [r11+r10*4+32]
            &[0x41, opcode, register_form, 1, 2, 3, 4],
            overwrite,
        ]);
        opt_x86(&mut fragment);
        assert_eq!(
            fragment.bytes,
            [
                0x43,
                opcode,
                memory_form,
                0x93,
                0x20,
                1,
                2,
                3,
                4,
                0x45,
                0x31,
                0xc9
            ]
        );
    }

    // A live destination, narrower comparison, or read-modify-write operation
    // cannot be substituted with the same memory form.
    for instructions in [
        &[reload, compare][..],
        &[reload, &[0x41, 0x83, 0xf9, 1], overwrite][..],
        &[reload, &[0x49, 0x83, 0xc1, 1], overwrite][..],
    ] {
        let mut fragment = make_x86_single_block_fragment(instructions);
        let original = fragment.bytes.clone();
        opt_x86(&mut fragment);
        assert_eq!(fragment.bytes, original);
    }
}

#[test]
fn x86_peephole_rule_c_folds_mov_mem_into_alu_and_cmp() {
    // 1. `mov 0x18(%rsp), %rcx; cmp %rcx, %rax; xor %ecx, %ecx`
    //    (`0x39 c8` = `cmp rcx, rax` -> `rax - rcx`) -> `cmp 0x18(%rsp), %rax` (`0x3b 44 24 18`).
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x4c, 0x24, 0x18], // mov 0x18(%rsp), %rcx
        &[0x48, 0x39, 0xc8],             // cmp %rcx, %rax (rax - rcx)
        &[0x31, 0xc9],                   // xor %ecx, %ecx (kills %rcx)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(
        f1.bytes,
        vec![
            0x48, 0x3b, 0x44, 0x24, 0x18, // cmp 0x18(%rsp), %rax
            0x31, 0xc9, // xor %ecx, %ecx
        ]
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Reversed `cmp`: `mov 0x18(%rsp), %rcx; cmp %rax, %rcx; xor %ecx, %ecx`
    //    (`0x39 c1` = `rcx - rax`) -> `cmp %rax, 0x18(%rsp)` (`0x39 44 24 18`).
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x4c, 0x24, 0x18], // mov 0x18(%rsp), %rcx
        &[0x48, 0x39, 0xc1],             // cmp %rax, %rcx (rcx - rax)
        &[0x31, 0xc9],                   // xor %ecx, %ecx
    ]);
    opt_x86(&mut f2);
    assert_eq!(
        f2.bytes,
        vec![
            0x48, 0x39, 0x44, 0x24, 0x18, // cmp %rax, 0x18(%rsp)
            0x31, 0xc9,
        ]
    );

    // 3. `mov 0x20(%rsp), %rdx; sub %rdx, %r10; xor %edx, %edx` -> `sub 0x20(%rsp), %r10`.
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x54, 0x24, 0x20], // mov 0x20(%rsp), %rdx
        &[0x49, 0x29, 0xd2],             // sub %rdx, %r10 (r10 -= rdx)
        &[0x31, 0xd2],                   // xor %edx, %edx
    ]);
    opt_x86(&mut f3);
    assert_eq!(
        f3.bytes,
        vec![
            0x4c, 0x2b, 0x54, 0x24, 0x20, // sub 0x20(%rsp), %r10
            0x31, 0xd2,
        ]
    );

    // 4. Negative: width mismatch (32-bit `mov 0x18(%rsp), %ecx` + 64-bit `add %rcx, %rax`) -> unchanged.
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x8b, 0x4c, 0x24, 0x18], // mov 0x18(%rsp), %ecx
        &[0x48, 0x01, 0xc8],       // add %rcx, %rax
        &[0x31, 0xc9],             // xor %ecx, %ecx
    ]);
    let f4_before = f4.bytes.clone();
    opt_x86(&mut f4);
    assert_eq!(f4.bytes, f4_before);

    // 5. Negative: `%rcx` live after `cmp` -> unchanged.
    let mut f5 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x4c, 0x24, 0x18], // mov 0x18(%rsp), %rcx
        &[0x48, 0x39, 0xc8],             // cmp %rcx, %rax
    ]);
    let f5_before = f5.bytes.clone();
    opt_x86(&mut f5);
    assert_eq!(f5.bytes, f5_before);
}

#[test]
fn x86_64_spill_reload_disjoint_spill_slot_survives_non_sp_stores_and_vex_ops_while_escaped_local_invalidates()
 {
    use machine_code::LocalStorageFrameSlot;
    use selected_instructions::LocalStorageSlotId;
    use semantic_vocabulary::{OperationId, PlaceId};

    let spill_slot_id = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let escaped_slot_id = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let mut layout = test_frame(
        MachineId::new(1).unwrap(),
        vec![
            LocalStorageFrameSlot {
                id: spill_slot_id,
                frame_offset_bytes: 0x10,
                size_bytes: 8,
                alignment_bytes: 8,
            },
            LocalStorageFrameSlot {
                id: escaped_slot_id,
                frame_offset_bytes: 0x20,
                size_bytes: 8,
                alignment_bytes: 8,
            },
        ],
    );
    layout.stable_address_loans.push(escaped_slot_id);
    // The stable loan must override even an inconsistent grant.
    layout.set_allocated_facts(Box::new([true, true]), Box::new([]));

    let lea_escaped: &[u8] = &[0x48, 0x8d, 0x74, 0x24, 0x20]; // lea 0x20(%rsp), %rsi
    let load_spill_rbx: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10]; // mov 0x10(%rsp), %rbx
    let load_escaped_r12: &[u8] = &[0x4c, 0x8b, 0x64, 0x24, 0x20]; // mov 0x20(%rsp), %r12
    let store_non_sp: &[u8] = &[0x48, 0x89, 0x07]; // mov %rax, (%rdi)
    let vex_alu: &[u8] = &[0xc5, 0xf5, 0xf5, 0xe4]; // vpmaddwd %ymm4, %ymm1, %ymm4
    let vex_store_non_sp: &[u8] = &[0xc5, 0xfc, 0x11, 0x07]; // vmovups %ymm0, (%rdi)

    let make_row_fam = |id: u32, offset: u64, bytes: &[u8], family: MachineAlternativeFamily| {
        let mut row = make_row(
            id,
            offset,
            bytes.to_vec(),
            FunctionFragmentControlProvenance::None,
        );
        row.alternative.family = family;
        row
    };
    let instructions: &[(&[u8], MachineAlternativeFamily)] = &[
        (lea_escaped, MachineAlternativeFamily::FrameAddress),
        (load_spill_rbx, MachineAlternativeFamily::Load64Frame),
        (load_escaped_r12, MachineAlternativeFamily::Load64Frame),
        (store_non_sp, MachineAlternativeFamily::Store64),
        (vex_alu, MachineAlternativeFamily::Load64Frame),
        (vex_store_non_sp, MachineAlternativeFamily::Load64Frame),
        (load_spill_rbx, MachineAlternativeFamily::Load64Frame), // redundant! spill slot is non-escaping
        (load_escaped_r12, MachineAlternativeFamily::Load64Frame), // must stay! escaped local may alias store_non_sp
    ];
    let mut bytes = Vec::new();
    let mut rows = Vec::new();
    let mut offset = 0u64;
    for (idx, &(b, fam)) in instructions.iter().enumerate() {
        bytes.extend_from_slice(b);
        rows.push(make_row_fam(idx as u32, offset, b, fam));
        offset += b.len() as u64;
    }
    let mut fragment = FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        byte_count: offset,
        bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: offset,
            instructions: rows,
        }],
    };
    let orig = fragment.clone();
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        Architecture::X86_64,
        None,
        Some(&layout),
    )
    .unwrap();

    // Non-escaping spill reload at index 6 is eliminated, while escaped local reload at index 7 survives.
    assert!(
        fragment.blocks[0].instructions[6].bytes.is_empty(),
        "expected redundant reload of non-escaping spill slot to be eliminated"
    );
    assert_eq!(
        fragment.blocks[0].instructions[7].bytes, load_escaped_r12,
        "expected reload of address-taken local slot to be preserved after non-SP store"
    );
    assert_eq!(
        fragment.bytes,
        replay_optimized_source(&orig, Architecture::X86_64, None, Some(&layout))
            .unwrap()
            .bytes
    );
}

#[test]
fn x86_peephole_cfg_live_out_gprs_unlocks_rule_c_and_rule_a_before_conditional_branch() {
    use machine_code::{
        FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
        FunctionFragmentConditionalBranchPredicate,
    };

    let build_branch = |b0_insns: &[&[u8]], b1_insns: &[&[u8]], b2_insns: &[&[u8]], join: bool| {
        let mut bytes = Vec::new();
        let mut offset = 0u64;
        let mut next_id = 0u32;

        let mut make_block = |bid: u32,
                              insns: &[&[u8]],
                              branch: Option<FunctionFragmentBranchEvidence>,
                              ends_with_ret: bool| {
            let block_start = offset;
            let mut rows = Vec::new();
            for &b in insns {
                bytes.extend_from_slice(b);
                rows.push(make_row(
                    next_id,
                    offset,
                    b.to_vec(),
                    FunctionFragmentControlProvenance::None,
                ));
                offset += b.len() as u64;
                next_id += 1;
            }
            if let Some(br) = branch {
                let jb: &[u8] = &[0x0f, 0x82, 0, 0, 0, 0];
                bytes.extend_from_slice(jb);
                let mut row = make_row(
                    next_id,
                    offset,
                    jb.to_vec(),
                    FunctionFragmentControlProvenance::None,
                );
                row.branch = Some(std::sync::Arc::new(br));
                rows.push(row);
                offset += jb.len() as u64;
                next_id += 1;
            }
            if ends_with_ret {
                let ret: &[u8] = &[0xc3];
                bytes.extend_from_slice(ret);
                rows.push(make_row(
                    next_id,
                    offset,
                    ret.to_vec(),
                    FunctionFragmentControlProvenance::Return {
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                ));
                offset += ret.len() as u64;
                next_id += 1;
            }
            FunctionFragmentBlockSpan {
                block: SelectedBlockId(bid),
                offset: block_start,
                byte_count: offset - block_start,
                instructions: rows,
            }
        };

        let cond_br = FunctionFragmentBranchEvidence::Conditional(
            FunctionFragmentConditionalBranchEvidence {
                predicate: FunctionFragmentConditionalBranchPredicate::ZeroV1,
                source_block: SelectedBlockId(0),
                when_taken_edge: None,
                when_taken_block: SelectedBlockId(1),
                when_taken_offset: 0,
                when_fallthrough_edge: None,
                when_fallthrough_block: SelectedBlockId(2),
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(
                    selected_instructions::MachineEncodedEffects::fallthrough_v1(
                        Vec::new(),
                        Vec::new(),
                    ),
                ),
            },
        );
        let entry = make_block(0, b0_insns, Some(cond_br), false);
        let blocks = if join {
            vec![
                entry,
                make_block(2, b2_insns, None, false),
                make_block(1, b1_insns, None, true),
            ]
        } else {
            vec![
                entry,
                make_block(1, b1_insns, None, true),
                make_block(2, b2_insns, None, true),
            ]
        };
        FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: offset,
            bytes,
            blocks,
        }
    };

    // The branch can bypass the reload and enter the ADD directly.
    let reload: &[u8] = &[0x4c, 0x8b, 0x54, 0x24, 8];
    let add: &[u8] = &[0x4c, 0x01, 0xd0];
    let mut targeted = build_branch(&[], &[add, &[0x45, 0x31, 0xd2]], &[reload], true);
    opt_x86(&mut targeted);
    assert_eq!(targeted.blocks[1].instructions[0].bytes, reload);
    assert_eq!(targeted.blocks[2].instructions[0].bytes, add);

    let build_cfg = |entry: &[&[u8]], taken: &[&[u8]], fallthrough: &[&[u8]]| {
        build_branch(entry, taken, fallthrough, false)
    };
    // A branch consumes but does not kill flags. Check both outgoing
    // paths independently, including a read of carry after a safe JE.
    let kill: &[u8] = &[0x31, 0xc9];
    let carry: &[u8] = &[0x0f, 0x92, 0xc1];
    for (condition, taken, fallthrough, removed) in [
        (0x84, kill, kill, true),
        (0x85, kill, kill, true),
        (0x88, kill, kill, true),
        (0x89, kill, kill, true),
        (0x82, kill, kill, false),
        (0x80, kill, kill, false),
        (0x84, carry, kill, false),
        (0x84, kill, carry, false),
    ] {
        let mut fragment = build_cfg(&[&[0x01, 0xd0], &[0x85, 0xc0]], &[taken], &[fallthrough]);
        fragment.blocks[0].instructions[2].bytes[1] = condition;
        fragment.bytes[5] = condition;
        opt_x86(&mut fragment);
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes.is_empty(),
            removed,
            "condition {condition:x}"
        );
    }

    // 1. Positive (Rule C): `%rax` is overwritten in BOTH Block 1 (`xor %eax, %eax`)
    //    and Block 2 (`mov 0x20(%rsp), %rax`), so `mov 0x18(%rsp), %rax; cmp %rax, %rcx; jb`
    //    folds to `cmp 0x18(%rsp), %rcx; jb`.
    let mut f_pos = build_cfg(
        &[
            &[0x48, 0x8b, 0x44, 0x24, 0x18], // mov 0x18(%rsp), %rax
            &[0x48, 0x39, 0xc1],             // cmp %rax, %rcx (rcx - rax)
        ],
        &[&[0x31, 0xc0]],                   // xor %eax, %eax
        &[&[0x48, 0x8b, 0x44, 0x24, 0x20]], // mov 0x20(%rsp), %rax
    );
    let f_pos_orig = f_pos.clone();
    opt_x86(&mut f_pos);
    assert!(f_pos.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f_pos.blocks[0].instructions[1].bytes,
        vec![0x48, 0x3b, 0x4c, 0x24, 0x18] // cmp 0x18(%rsp), %rcx
    );
    assert_eq!(f_pos.bytes, replay_x86(&f_pos_orig));

    // 2. Positive (Rule A): `lea 0x20(%rdi), %rax; vmovups %ymm0, (%rax); jb`
    //    folds to `vmovups %ymm0, 0x20(%rdi); jb` when `%rax` is dead in both successors.
    let mut f_lea = build_cfg(
        &[
            &[0x48, 0x8d, 0x47, 0x20], // lea 0x20(%rdi), %rax
            &[0xc5, 0xfc, 0x11, 0x00], // vmovups %ymm0, (%rax)
        ],
        &[&[0x31, 0xc0]], // xor %eax, %eax
        &[&[0x31, 0xc0]], // xor %eax, %eax
    );
    opt_x86(&mut f_lea);
    assert!(f_lea.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f_lea.blocks[0].instructions[1].bytes,
        vec![0xc5, 0xfc, 0x11, 0x47, 0x20] // vmovups %ymm0, 0x20(%rdi)
    );

    // 3. Negative: `%rax` is READ in Block 1 (`add %rax, %rdx`), so Block 0 MUST NOT fold!
    let mut f_neg = build_cfg(
        &[
            &[0x48, 0x8b, 0x44, 0x24, 0x18], // mov 0x18(%rsp), %rax
            &[0x48, 0x39, 0xc1],             // cmp %rax, %rcx
        ],
        &[&[0x48, 0x01, 0xc2]],             // add %rax, %rdx (reads %rax!)
        &[&[0x48, 0x8b, 0x44, 0x24, 0x20]], // mov 0x20(%rsp), %rax
    );
    let b0_before: Vec<Vec<u8>> = f_neg.blocks[0]
        .instructions
        .iter()
        .map(|r| r.bytes.to_vec())
        .collect();
    opt_x86(&mut f_neg);
    let b0_after: Vec<Vec<u8>> = f_neg.blocks[0]
        .instructions
        .iter()
        .map(|r| r.bytes.to_vec())
        .collect();
    assert_eq!(
        b0_after, b0_before,
        "expected Rule C not to fold when %rax is live in taken successor"
    );
}

#[test]
fn x86_peephole_elides_dead_mov_r32_self_after_zero_extending_32bit_write() {
    // 1. Positive: `movzbl (%rdi), %eax; mov %eax, %eax` -> `movzbl (%rdi), %eax`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x0f, 0xb6, 0x07], // movzbl (%rdi), %eax
        &[0x89, 0xc0],       // mov %eax, %eax (dead!)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(f1.bytes, vec![0x0f, 0xb6, 0x07]);
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Positive: `addl %r9d, %r8d; mov %r8d, %r8d` -> `addl %r9d, %r8d`.
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x45, 0x01, 0xc8], // addl %r9d, %r8d
        &[0x45, 0x89, 0xc0], // mov %r8d, %r8d (dead!)
    ]);
    opt_x86(&mut f2);
    assert_eq!(f2.bytes, vec![0x45, 0x01, 0xc8]);

    // 3. Negative: 64-bit `addq %rcx, %rax; mov %eax, %eax` -> MUST KEEP `mov %eax, %eax` (truncates upper 32 bits!).
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x48, 0x01, 0xc8], // addq %rcx, %rax
        &[0x89, 0xc0],       // mov %eax, %eax (NOT dead!)
    ]);
    let f3_before = f3.bytes.clone();
    opt_x86(&mut f3);
    assert_eq!(f3.bytes, f3_before);

    // 4. Negative: `movsbl (%rdi), %eax; mov %eax, %eax` -> MUST KEEP `mov %eax, %eax` (`movsbl` sign-extends to 32 bits? Wait: `movsbl` to `eax` DOES zero-extend bits 32..63, whereas `movsbq` sign-extends bits 32..63! We conservatively reject `movsbl`/`movsbq`!).
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x48, 0x0f, 0xbe, 0x07], // movsbq (%rdi), %rax
        &[0x89, 0xc0],             // mov %eax, %eax (NOT dead!)
    ]);
    let f4_before = f4.bytes.clone();
    opt_x86(&mut f4);
    assert_eq!(f4.bytes, f4_before);
}

#[test]
fn x86_peephole_elides_redundant_cmp_across_flag_preserving_insns() {
    // 1. Positive (CABAC pattern): `cmp $0x16, %r9` repeated across `cmovae`/`lea`
    //    which neither modify RFLAGS nor write `%r9`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x49, 0x83, 0xf9, 0x16], // cmp $0x16, %r9
        &[0x49, 0x0f, 0x43, 0xf8], // cmovae %r8, %rdi
        &[0x4d, 0x8d, 0x41, 0x20], // lea 0x20(%r9), %r8
        &[0x49, 0x83, 0xf9, 0x16], // cmp $0x16, %r9 (redundant!)
        &[0x4d, 0x0f, 0x43, 0xc1], // cmovae %r9, %r8
        &[0x48, 0x8d, 0x6b, 0x04], // lea 0x4(%rbx), %rbp
        &[0x49, 0x83, 0xf9, 0x16], // cmp $0x16, %r9 (redundant!)
        &[0x48, 0x0f, 0x42, 0xdd], // cmovb %rbp, %rbx
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(
        f1.blocks[0].instructions[0].bytes,
        vec![0x49, 0x83, 0xf9, 0x16]
    );
    assert!(f1.blocks[0].instructions[3].bytes.is_empty());
    assert!(f1.blocks[0].instructions[6].bytes.is_empty());
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Negative: `%r9` IS modified by `lea 0x20(%r9), %r9` in between -> second `cmp` MUST stay!
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x49, 0x83, 0xf9, 0x16], // cmp $0x16, %r9
        &[0x49, 0x0f, 0x43, 0xf8], // cmovae %r8, %rdi
        &[0x4d, 0x8d, 0x49, 0x20], // lea 0x20(%r9), %r9 (modifies %r9!)
        &[0x49, 0x83, 0xf9, 0x16], // cmp $0x16, %r9 (NOT redundant!)
        &[0x4d, 0x0f, 0x43, 0xc1], // cmovae %r9, %r8
    ]);
    opt_x86(&mut f2);
    assert_eq!(
        f2.blocks[0].instructions[3].bytes,
        vec![0x49, 0x83, 0xf9, 0x16],
        "expected cmp to remain when operand register was modified"
    );

    // 3. Positive: `and`/`or`/`xor` followed by a flag-preserving `lea` then `test dst, dst`
    //    elides `test dst, dst`.
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x49, 0x83, 0xe1, 0x01], // and $0x1, %r9
        &[0x48, 0x8d, 0x47, 0x08], // lea 0x8(%rdi), %rax
        &[0x4d, 0x85, 0xc9],       // test %r9, %r9 (redundant!)
    ]);
    opt_x86(&mut f3);
    assert!(f3.blocks[0].instructions[2].bytes.is_empty());
}

#[test]
fn x86_folds_same_width_loads_into_integer_multiply() {
    use super::x86::peephole::optimize_x86_64_region;
    let fold = |load: &[u8], multiply: &[u8], live: u16| {
        let mut fragment = make_x86_single_block_fragment(&[load, multiply]);
        let rows = &mut fragment.blocks[0].instructions;
        optimize_x86_64_region(rows, false, live);
        (rows[0].bytes.clone(), rows[1].bytes.clone())
    };
    // r14 = [rsp+32], r13 *= r14. The result and flags stay live.
    let load = &[0x4c, 0x8b, 0x74, 0x24, 0x20];
    let multiply = &[0x4d, 0x0f, 0xaf, 0xee];
    assert_eq!(
        fold(load, multiply, 1 << 13),
        (
            machine_code::InstructionBytes::empty(),
            [0x4c, 0x0f, 0xaf, 0x6c, 0x24, 0x20].into()
        )
    );
    // Immediate IMUL replaces its input, even if the result is live.
    assert_eq!(
        fold(load, &[0x4d, 0x6b, 0xf6, 0xed], 1 << 14),
        (
            machine_code::InstructionBytes::empty(),
            [0x4c, 0x6b, 0x74, 0x24, 0x20, 0xed].into()
        )
    );
    // Keep both extended address registers and the full 32-bit immediate.
    assert_eq!(
        fold(&[0x43, 0x8b, 0x04, 0x88], &[0x69, 0xd0, 1, 2, 3, 4], 1 << 2),
        (
            machine_code::InstructionBytes::empty(),
            [0x43, 0x69, 0x14, 0x88, 1, 2, 3, 4].into()
        )
    );
    for (instruction, live) in [
        (multiply.as_slice(), u16::MAX), // loaded value also escapes
        (&[0x4d, 0x0f, 0xaf, 0xf6], 0),  // square reads the destination
        (&[0x45, 0x0f, 0xaf, 0xee], 0),  // different operand widths
        (&[0x4d, 0x0f, 0xaf, 0xf5], 0),  // load feeds the left operand
    ] {
        assert_eq!(
            fold(load, instruction, live),
            (load.as_slice().into(), instruction.into())
        );
    }
}

#[test]
fn x86_peephole_folds_mov_and_test_into_single_test() {
    // 1. Positive (`sig_step` pattern): `mov %r9, %r13; and $0x1, %r13; test %r13, %r13`
    //    followed by overwriting `%r13` -> single `testb $0x1, %r9b` (`41 f6 c1 01`).
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x4d, 0x89, 0xcd],       // mov %r9, %r13
        &[0x49, 0x83, 0xe5, 0x01], // and $0x1, %r13
        &[0x4d, 0x85, 0xed],       // test %r13, %r13
        &[0x41, 0x0f, 0x45, 0xc0], // cmovne %r8d, %eax (reads flags, does not read %r13)
        &[0x45, 0x31, 0xed],       // xor %r13d, %r13d (kills %r13)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert!(f1.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f1.blocks[0].instructions[1].bytes,
        vec![0x41, 0xf6, 0xc1, 0x01]
    );
    assert!(f1.blocks[0].instructions[2].bytes.is_empty());
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Positive (wide imm > 0x7f): `mov %rdi, %rax; and $0x100, %rax` with `%rax` dead
    //    -> `testq $0x100, %rdi` (`48 f7 c7 00 01 00 00`).
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8],                         // mov %rdi, %rax
        &[0x48, 0x81, 0xe0, 0x00, 0x01, 0x00, 0x00], // and $0x100, %rax
        &[0x48, 0x0f, 0x45, 0xca],                   // cmovne %rdx, %rcx
        &[0x31, 0xc0],                               // xor %eax, %eax (kills %rax)
    ]);
    opt_x86(&mut f2);
    assert!(f2.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f2.blocks[0].instructions[1].bytes,
        vec![0x48, 0xf7, 0xc7, 0x00, 0x01, 0x00, 0x00]
    );

    // 3. Negative: `%r13` IS read afterward -> `mov` and `and` MUST stay (only `test` elided).
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x4d, 0x89, 0xcd],       // mov %r9, %r13
        &[0x49, 0x83, 0xe5, 0x01], // and $0x1, %r13
        &[0x4d, 0x85, 0xed],       // test %r13, %r13
        &[0x4c, 0x01, 0xe8],       // add %r13, %rax (reads %r13!)
    ]);
    opt_x86(&mut f3);
    assert_eq!(f3.blocks[0].instructions[0].bytes, vec![0x4d, 0x89, 0xcd]);
    assert_eq!(
        f3.blocks[0].instructions[1].bytes,
        vec![0x49, 0x83, 0xe5, 0x01]
    );
    assert!(f3.blocks[0].instructions[2].bytes.is_empty());
}

#[test]
fn x86_peephole_mov_zero_to_xor_sees_through_vex_and_vzeroupper_and_respects_live_flags() {
    // 1. Positive: `mov $0, %eax` before `vzeroupper` + Return -> `xor %eax, %eax`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0xb8, 0x00, 0x00, 0x00, 0x00], // mov $0, %eax
        &[0xc5, 0xf8, 0x77],             // vzeroupper
    ]);
    // Append a Return row so `RFLAGS` is dead at exit.
    let ret_off = f1.byte_count;
    f1.bytes.push(0xc3);
    f1.byte_count += 1;
    f1.blocks[0]
        .instructions
        .push(FunctionFragmentInstructionSpan {
            instruction: SelectedInstructionId(99),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::CopyI64,
                variant: 0,
            },
            provenance: Default::default(),
            control: FunctionFragmentControlProvenance::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
            branch: None,
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
            offset: ret_off,
            bytes: (vec![0xc3]).into(),
        });
    opt_x86(&mut f1);
    assert_eq!(f1.blocks[0].instructions[0].bytes, vec![0x31, 0xc0]);

    // 2. Positive: `mov $0, %edx` before VEX `vpxor %ymm0, %ymm0, %ymm0` + `add $1, %rcx`
    //    -> `xor %edx, %edx` (`31 d2`).
    let mut f2 = make_x86_single_block_fragment(&[
        &[0xba, 0x00, 0x00, 0x00, 0x00], // mov $0, %edx
        &[0xc5, 0xfd, 0xef, 0xc0],       // vpxor %ymm0, %ymm0, %ymm0
        &[0x48, 0x83, 0xc1, 0x01],       // add $1, %rcx (kills RFLAGS)
    ]);
    opt_x86(&mut f2);
    assert_eq!(f2.blocks[0].instructions[0].bytes, vec![0x31, 0xd2]);

    // 3. Negative: `mov $0, %eax` between `cmp` and `cmovb` -> MUST stay `mov $0, %eax`!
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x49, 0x83, 0xf9, 0x16],       // cmp $0x16, %r9
        &[0xb8, 0x00, 0x00, 0x00, 0x00], // mov $0, %eax (RFLAGS live!)
        &[0x48, 0x0f, 0x42, 0xdd],       // cmovb %rbp, %rbx
    ]);
    opt_x86(&mut f3);
    assert!(
        f3.blocks[0]
            .instructions
            .iter()
            .any(|row| row.bytes == vec![0xb8, 0x00, 0x00, 0x00, 0x00]),
        "expected mov $0 to stay when RFLAGS is live for cmovb"
    );
    assert!(
        f3.blocks[0]
            .instructions
            .iter()
            .all(|row| row.bytes != vec![0x31, 0xc0]),
        "mov $0 must not be rewritten to xor when RFLAGS is live for cmovb"
    );
}

#[test]
fn x86_peephole_elides_duplicate_mov_imm_dead_writes_and_folds_gpr_copies() {
    // 1. Duplicate `mov $imm`: `mov $4, %r9d; mov %r9, (%rdi); test %r8, %r8; mov $4, %r9d; cmovne %rax, %r9`
    //    elides the second `mov $4, %r9d` (while keeping the first since `%r9` is stored).
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00], // mov $0x4, %r9d
        &[0x4c, 0x89, 0x0f],                   // mov %r9, (%rdi)
        &[0x4d, 0x85, 0xc0],                   // test %r8, %r8
        &[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00], // mov $0x4, %r9d (duplicate!)
        &[0x4c, 0x0f, 0x45, 0xc8],             // cmovne %rax, %r9
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert_eq!(
        f1.blocks[0].instructions[0].bytes,
        vec![0x41, 0xb9, 0x04, 0x00, 0x00, 0x00]
    );
    assert!(f1.blocks[0].instructions[3].bytes.is_empty());
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Dead pure write: `mov $0x7, %eax; mov $0x9, %eax` -> elides `mov $0x7, %eax`.
    let mut f2 = make_x86_single_block_fragment(&[
        &[0xb8, 0x07, 0x00, 0x00, 0x00], // mov $7, %eax (dead!)
        &[0xb8, 0x09, 0x00, 0x00, 0x00], // mov $9, %eax
    ]);
    opt_x86(&mut f2);
    assert!(f2.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f2.blocks[0].instructions[1].bytes,
        vec![0xb8, 0x09, 0x00, 0x00, 0x00]
    );

    // 3. Forward copy folding: `mov %rdi, %rax; mov %rax, 0x10(%rsp); xor %eax, %eax`
    //    -> `mov %rdi, 0x10(%rsp); xor %eax, %eax`.
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8],             // mov %rdi, %rax
        &[0x48, 0x89, 0x44, 0x24, 0x10], // mov %rax, 0x10(%rsp)
        &[0x31, 0xc0],                   // xor %eax, %eax (kills %rax)
    ]);
    opt_x86(&mut f3);
    assert!(f3.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f3.blocks[0].instructions[1].bytes,
        vec![0x48, 0x89, 0x7c, 0x24, 0x10] // mov %rdi, 0x10(%rsp)
    );

    // 4. Forward copy folding into ALU: `mov %r9, %rax; add %rax, %rcx; mov $1, %eax`
    //    -> `add %r9, %rcx; mov $1, %eax`.
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x4c, 0x89, 0xc8],             // mov %r9, %rax
        &[0x48, 0x01, 0xc1],             // add %rax, %rcx
        &[0xb8, 0x01, 0x00, 0x00, 0x00], // mov $1, %eax (kills %rax)
    ]);
    opt_x86(&mut f4);
    assert!(f4.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(f4.blocks[0].instructions[1].bytes, vec![0x4c, 0x01, 0xc9]); // add %r9, %rcx

    // 5. Negative: `mov %r9, %rax; add %rax, %rcx` when `%rax` is live at block exit
    //    -> MUST NOT fold away `mov %r9, %rax`.
    let mut f5 = make_x86_single_block_fragment(&[
        &[0x4c, 0x89, 0xc8], // mov %r9, %rax
        &[0x48, 0x01, 0xc1], // add %rax, %rcx
    ]);
    let f5_before = f5.bytes.clone();
    opt_x86(&mut f5);
    assert_eq!(f5.bytes, f5_before);
}

#[test]
fn x86_peephole_folds_mov_plus_alu_into_three_address_lea_when_flags_dead() {
    // 1. `mov %rdi, %rax; shl $1, %rax; xor %ecx, %ecx` (xor kills RFLAGS)
    //    -> `lea (%rdi, %rdi, 1), %rax; xor %ecx, %ecx`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8],       // mov %rdi, %rax
        &[0x48, 0xc1, 0xe0, 0x01], // shl $1, %rax
        &[0x31, 0xc9],             // xor %ecx, %ecx (kills RFLAGS)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert!(f1.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f1.blocks[0].instructions[1].bytes,
        vec![0x48, 0x8d, 0x04, 0x3f] // lea (%rdi, %rdi, 1), %rax
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. `mov %r12, %r9; shl $2, %r9; xor %ecx, %ecx`
    //    -> `lea 0x0(,%r12,4), %r9; xor %ecx, %ecx`.
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x4d, 0x89, 0xe1],       // mov %r12, %r9
        &[0x49, 0xc1, 0xe1, 0x02], // shl $2, %r9
        &[0x31, 0xc9],             // xor %ecx, %ecx
    ]);
    opt_x86(&mut f2);
    assert!(f2.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f2.blocks[0].instructions[1].bytes,
        vec![0x4e, 0x8d, 0x0c, 0xa5, 0x00, 0x00, 0x00, 0x00] // lea 0x0(,%r12,4), %r9
    );

    // 3. `mov %rbp, %r8; add %r13, %r8; xor %ecx, %ecx` (base=rbp -> mod=1 disp8=0)
    //    -> `lea 0x0(%rbp, %r13, 1), %r8; xor %ecx, %ecx`.
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x49, 0x89, 0xe8], // mov %rbp, %r8
        &[0x4d, 0x01, 0xe8], // add %r13, %r8
        &[0x31, 0xc9],       // xor %ecx, %ecx
    ]);
    opt_x86(&mut f3);
    assert!(f3.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f3.blocks[0].instructions[1].bytes,
        vec![0x4e, 0x8d, 0x44, 0x2d, 0x00] // lea 0x0(%rbp, %r13, 1), %r8
    );

    // 4. Chain with Pass 2 (Rule A):
    //    `mov %rdi, %rax; add $0x20, %rax; vmovups (%rax), %ymm0; xor %eax, %eax`
    //    -> Pass 1d makes `lea 0x20(%rdi), %rax` -> Pass 2 folds into `vmovups 0x20(%rdi), %ymm0`!
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8],       // mov %rdi, %rax
        &[0x48, 0x83, 0xc0, 0x20], // add $0x20, %rax
        &[0xc5, 0xfc, 0x10, 0x00], // vmovups (%rax), %ymm0
        &[0x31, 0xc0],             // xor %eax, %eax (kills %rax and RFLAGS)
    ]);
    opt_x86(&mut f4);
    assert_eq!(
        f4.bytes,
        vec![
            0xc5, 0xfc, 0x10, 0x47, 0x20, // vmovups 0x20(%rdi), %ymm0
            0x31, 0xc0, // xor %eax, %eax
        ]
    );

    // 5. `mov %rsp, %rax; sub $0x10, %rax; xor %ecx, %ecx` -> `lea -0x10(%rsp), %rax`.
    let mut f5 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xe0],       // mov %rsp, %rax
        &[0x48, 0x83, 0xe8, 0x10], // sub $0x10, %rax
        &[0x31, 0xc9],             // xor %ecx, %ecx
    ]);
    opt_x86(&mut f5);
    assert!(f5.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f5.blocks[0].instructions[1].bytes,
        vec![0x48, 0x8d, 0x44, 0x24, 0xf0] // lea -0x10(%rsp), %rax
    );

    // 6. Negative: RFLAGS live after `add` (region ends without killing flags) -> unchanged!
    let mut f6 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8],       // mov %rdi, %rax
        &[0x48, 0x83, 0xc0, 0x20], // add $0x20, %rax
    ]);
    let f6_before = f6.bytes.clone();
    opt_x86(&mut f6);
    assert_eq!(f6.bytes, f6_before);
}

#[test]
fn x86_peephole_folds_mov_into_mem_addressing_and_preserves_self_test() {
    // 1. VEX memory op base replacement with 2-byte -> 3-byte VEX promotion:
    //    `mov %r9, %rax; vmovups 0x20(%rax), %ymm0; xor %eax, %eax`
    //    -> `vmovups 0x20(%r9), %ymm0; xor %eax, %eax`.
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x4c, 0x89, 0xc8],             // mov %r9, %rax
        &[0xc5, 0xfc, 0x10, 0x40, 0x20], // vmovups 0x20(%rax), %ymm0
        &[0x31, 0xc0],                   // xor %eax, %eax (kills %rax)
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert!(f1.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f1.blocks[0].instructions[1].bytes,
        vec![0xc4, 0xc1, 0x7c, 0x10, 0x41, 0x20] // vmovups 0x20(%r9), %ymm0
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Self-overwriting scalar load at end of region + `%rbp` (`mod=1 disp8=0`):
    //    `mov %rbp, %rax; mov (%rax), %rax` -> `mov 0(%rbp), %rax`.
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xe8], // mov %rbp, %rax
        &[0x48, 0x8b, 0x00], // mov (%rax), %rax
    ]);
    opt_x86(&mut f2);
    assert_eq!(f2.bytes, vec![0x48, 0x8b, 0x45, 0x00]); // mov 0(%rbp), %rax

    // 3. `mov 0x18(%rsp), %rcx; test %rcx, %rcx; xor %ecx, %ecx`
    // Both TEST inputs are the temporary. Keep the original instruction pair.
    let mut f3 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x4c, 0x24, 0x18], // mov 0x18(%rsp), %rcx
        &[0x48, 0x85, 0xc9],             // test %rcx, %rcx
        &[0x31, 0xc9],                   // xor %ecx, %ecx (kills %rcx)
    ]);
    let f3_orig = f3.clone();
    opt_x86(&mut f3);
    assert_eq!(f3.bytes, f3_orig.bytes);
    assert_eq!(f3.bytes, replay_x86(&f3_orig));

    // 4. Negative: `mov %rdi, %rax; add (%rax), %rax; xor %eax, %eax`
    //    (`add` reads `%rax` as accumulator as well as address -> MUST NOT fold!).
    let mut f4 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xf8], // mov %rdi, %rax
        &[0x48, 0x03, 0x00], // add (%rax), %rax
        &[0x31, 0xc0],       // xor %eax, %eax
    ]);
    let f4_before = f4.bytes.clone();
    opt_x86(&mut f4);
    assert_eq!(f4.bytes, f4_before);

    // 5. Negative: `%rsp` cannot be substituted into a SIB index (`(%rdi, %rax, 2)`).
    let mut f5 = make_x86_single_block_fragment(&[
        &[0x48, 0x89, 0xe0],       // mov %rsp, %rax
        &[0x48, 0x8b, 0x0c, 0x47], // mov (%rdi, %rax, 2), %rcx
        &[0x31, 0xc0],             // xor %eax, %eax
    ]);
    let f5_before = f5.bytes.clone();
    opt_x86(&mut f5);
    assert_eq!(f5.bytes, f5_before);
}

#[test]
fn x86_peephole_elides_dead_rsp_loads_and_folds_vex_load_across_vpack_vperm() {
    // 1. Dead stack-frame GPR loads (`mov 0x48(%rsp), %rax; mov 0x50(%rsp), %rax`):
    //    first load is dead and eliminated!
    let mut f1 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x44, 0x24, 0x48], // mov 0x48(%rsp), %rax (DEAD!)
        &[0x48, 0x8b, 0x44, 0x24, 0x50], // mov 0x50(%rsp), %rax
    ]);
    let f1_orig = f1.clone();
    opt_x86(&mut f1);
    assert!(f1.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f1.blocks[0].instructions[1].bytes,
        vec![0x48, 0x8b, 0x44, 0x24, 0x50]
    );
    assert_eq!(f1.bytes, replay_x86(&f1_orig));

    // 2. Non-stack load (`mov 0x48(%rdi), %rax; mov 0x50(%rdi), %rax`) MUST NOT be deleted
    //    (arbitrary pointer loads may trap).
    let mut f2 = make_x86_single_block_fragment(&[
        &[0x48, 0x8b, 0x47, 0x48], // mov 0x48(%rdi), %rax
        &[0x48, 0x8b, 0x47, 0x50], // mov 0x50(%rdi), %rax
    ]);
    let f2_before = f2.bytes.clone();
    opt_x86(&mut f2);
    assert_eq!(f2.bytes, f2_before);

    // 3. Rule B folds `vmovups 0x20(%r9), %ymm15; vpmaddwd %ymm15, %ymm9, %ymm9` even when
    //    `dst (%ymm9) != load.dst (%ymm15)` and `vpackssdw` sits between it and the overwrite
    //    of `%ymm15` (`vmovups 0x40(%r9), %ymm15`).
    let mut f3 = make_x86_single_block_fragment(&[
        &[0xc4, 0x41, 0x7c, 0x10, 0x79, 0x20], // vmovups 0x20(%r9), %ymm15
        &[0xc4, 0x41, 0x35, 0xf5, 0xcf],       // vpmaddwd %ymm15, %ymm9, %ymm9
        &[0xc5, 0xf5, 0x6b, 0xc2], // vpackssdw %ymm2, %ymm1, %ymm0 (does not read ymm15)
        &[0xc4, 0x41, 0x7c, 0x10, 0x79, 0x40], // vmovups 0x40(%r9), %ymm15 (kills ymm15!)
    ]);
    opt_x86(&mut f3);
    assert!(f3.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        f3.blocks[0].instructions[1].bytes,
        vec![0xc4, 0x41, 0x35, 0xf5, 0x49, 0x20] // vpmaddwd 0x20(%r9), %ymm9, %ymm9
    );
}

#[test]
fn carry_fold_observes_flags_aliases_and_live_temporaries() {
    use super::x86::peephole::fuse_carry;
    let mut f = make_x86_single_block_fragment(&[
        &[0x0f, 0x92, 0xc0],
        &[0x0f, 0xb6, 0xc0],
        &[0x4a, 0x8d, 0x14, 0x0a],
        &[0x48, 0x8d, 0x04, 0x02],
    ]);
    let r = &mut f.blocks[0].instructions;
    assert!(!fuse_carry(r, false, 0));
    assert!(!fuse_carry(r, true, 1 << 2));
    assert!(fuse_carry(r, true, 1));
    assert_eq!(r[2].bytes, [0x4c, 0x11, 0xca]);
    assert_eq!(r[3].bytes, [0x48, 0x89, 0xd0]);
    let mut f = make_x86_single_block_fragment(&[
        &[0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0],
        &[0x49, 0x2b, 0xd2],
        &[0x48, 0x2b, 0xd0],
    ]);
    let r = &mut f.blocks[0].instructions;
    assert!(!fuse_carry(r, true, 1));
    r[1].bytes[0] = 0x48;
    r[1].bytes[2] = 0xd0;
    assert!(!fuse_carry(r, true, 0));
    r[1].bytes = (vec![0x49, 0x2b, 0xd2]).into();
    assert!(fuse_carry(r, true, 0));
    assert_eq!(r[1].bytes, [0x4c, 0x19, 0xd2]);
    assert!(r[0].bytes.is_empty() && r[2].bytes.is_empty());
}

#[test]
fn emitted_score_counts_memory_and_register_dependencies() {
    let measure = |rows: &[&[u8]]| {
        super::cost::estimate(
            &make_x86_single_block_fragment(rows),
            &crate::pgo_layout::PgoProfile::empty(),
        )
    };
    let serial = measure(&[&[0x48, 0x89, 0xc1], &[0x48, 0x89, 0xca]]);
    let parallel = measure(&[&[0x48, 0x89, 0xc1], &[0x48, 0x89, 0xc2]]);
    assert!(serial.critical > parallel.critical);
    let memory = measure(&[&[0x48, 0x8b, 0x04, 0x24], &[0x48, 0x89, 0x04, 0x24], &[]]);
    assert!(
        memory.loads > 0
            && memory.stores == memory.loads
            && memory.instructions == 2 * memory.loads
    );
}

#[test]
fn high_limb_carry_through_flag_preserving_bmi2() {
    let mut f = make_x86_single_block_fragment(&[
        &[0x41, 0x0f, 0x92, 0xc0],
        &[0x45, 0x0f, 0xb6, 0xc0],
        &[0x49, 0x8d, 0x04, 0x02],
        &[0x4a, 0x8d, 0x04, 0x00],
        &[0x48, 0x89, 0x14, 0x24],
        &[0x48, 0x89, 0x44, 0x24, 8],
        &[0x41, 0xb8, 64, 0, 0, 0],
        &[0xc4, 0x62, 0xbb, 0xf7, 0xc8],
        &[0x48, 0x21, 0xc8],
    ]);
    let rows = &mut f.blocks[0].instructions;
    let d = super::x86::decode::decode_liveness(&rows[7].bytes);
    assert_eq!((d.reads, d.writes), ((1 << 8) | 1, 1 << 9));
    assert!(super::x86::peephole::fuse_carry(rows, false, 0xffff));
    assert_eq!(rows[2].bytes, [0x4c, 0x11, 0xd0]);
}

#[test]
fn carry_survives_independent_spill_traffic_only() {
    use super::x86::peephole::fuse_carry;
    let mut f = make_x86_single_block_fragment(&[
        &[0x0f, 0x92, 0xc0],
        &[0x0f, 0xb6, 0xc0],
        &[0x48, 0x8b, 0x14, 0x24], // reload rdx
        &[0x4a, 0x8d, 0x14, 0x0a], // lea rdx,[rdx+r9]
        &[0x4c, 0x89, 0x14, 0x24], // store r10
        &[0x48, 0x8d, 0x04, 0x02], // lea rax,[rdx+rax]
    ]);
    let rows = &mut f.blocks[0].instructions;
    for bad in [
        vec![0x48, 0x01, 0xcb],
        vec![0x48, 0x89, 0x04, 0x24],
        vec![0x48, 0x89, 0x14, 0x24],
        vec![0x48, 0x8b, 0x14, 0x24],
        vec![0x0f, 0x0b],
    ] {
        rows[4].bytes = (bad).into();
        assert!(!fuse_carry(rows, true, 1));
    }
    rows[4].bytes = (vec![0x4c, 0x89, 0x14, 0x24]).into();
    assert!(fuse_carry(rows, true, 1));
    assert_eq!(rows[3].bytes, [0x4c, 0x11, 0xca]);
    assert_eq!(rows[2].bytes, [0x48, 0x8b, 0x14, 0x24]);
    assert_eq!(rows[4].bytes, [0x4c, 0x89, 0x14, 0x24]);
}

#[test]
fn fused_product_ends_carry_lifetime_but_preserves_its_inputs() {
    use super::{aarch64::decode::REG_FLAGS, x86::decode::decode_liveness};
    for m in [0xe1, 0xe9] {
        let d = decode_liveness(&[0x49, 0xf7, m]);
        assert_eq!(d.reads, 1 | (1 << 9));
        assert_eq!(d.writes, REG_FLAGS | 5);
    }
    assert!(decode_liveness(&[0x49, 0xf7, 0xf1]).is_barrier);
}

#[test]
fn carry_into_distinct_high_sum_respects_liveness_and_aliasing() {
    use super::x86::peephole::fuse_carry;
    for (destination, expected) in [
        (0, [0x48, 0x11, 0xd8]),
        (1, [0x48, 0x11, 0xd9]),
        (2, [0x48, 0x11, 0xda]),
        (3, [0x48, 0x11, 0xd3]),
        (6, [0x48, 0x11, 0xde]),
    ] {
        let mut f = make_x86_single_block_fragment(&[
            &[0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0],
            &[0x48, 0x8d, 0x0c, 0x1a],                 // rcx = rdx + rbx
            &[0x48, 0x8d, destination << 3 | 4, 0x01], // dst = rcx + rax
        ]);
        let rows = &mut f.blocks[0].instructions;
        assert!(!fuse_carry(rows, false, 0));
        if destination != 1 {
            assert!(!fuse_carry(rows, true, 2));
        }
        if destination != 0 {
            assert!(!fuse_carry(rows, true, 1));
        }
        assert!(fuse_carry(rows, true, 1 << destination));
        assert!(rows[0].bytes.is_empty());
        if destination == 2 || destination == 3 {
            assert!(rows[1].bytes.is_empty());
        } else {
            assert_eq!(rows[1].bytes, [0x48, 0x89, 0xd0 | destination]);
        }
        assert_eq!(rows[2].bytes, expected);
    }
}

#[test]
fn forward_stack_lanes_preserves_stores_and_checks_source_liveness() {
    let instructions: &[&[u8]] = &[
        &[0x48, 0x8d, 0x8c, 0x24, 0, 2, 0, 0], // lea rcx,[rsp+512]
        &[0xc5, 0xf8, 0x11, 0x84, 0x24, 0, 2, 0, 0],
        &[0xc5, 0xf8, 0x11, 0x8c, 0x24, 16, 2, 0, 0],
        &[0xc5, 0x78, 0x11, 0x8c, 0x24, 32, 2, 0, 0],
        &[0xc5, 0x78, 0x11, 0x9c, 0x24, 48, 2, 0, 0],
        &[0xc5, 0xfc, 0x10, 1],        // ymm0 <- [rcx]
        &[0xc5, 0x7c, 0x10, 0x51, 32], // ymm10 <- [rcx+32]
        &[0xc5, 0xfc, 0x10, 9],        // xmm0 no longer contains the first lane
    ];
    let mut fragment = make_x86_single_block_fragment(instructions);
    let rows = &mut fragment.blocks[0].instructions;
    assert!(super::x86::peephole::forward_stack_lanes(rows));
    for (row, original) in rows[..5].iter().zip(instructions) {
        assert_eq!(row.bytes, *original);
    }
    assert_eq!(rows[5].bytes, [0xc4, 0xe3, 0x7d, 0x18, 0xc1, 1]);
    assert_eq!(rows[6].bytes, [0xc4, 0x43, 0x35, 0x18, 0xd3, 1]);
    assert_eq!(rows[7].bytes, instructions[7]);
}

#[test]
fn forward_stack_lanes_requires_complete_uninterrupted_stack_coverage() {
    let original: [&[u8]; 4] = [
        &[0x48, 0x8d, 0x0c, 0x24],
        &[0xc5, 0xf8, 0x11, 0x04, 0x24],
        &[0xc5, 0xf8, 0x11, 0x4c, 0x24, 16],
        &[0xc5, 0xfc, 0x10, 1],
    ];
    let cases: &[(usize, &[u8])] = &[
        (0, &[0x48, 0x8d, 0x24, 0x24]),           // writes rsp
        (0, &[0x4a, 0x8d, 0x0c, 0x24]),           // indexed
        (1, &[0xc5, 0xfc, 0x11, 0x04, 0x24]),     // wide store
        (2, &[0xc5, 0xf8, 0x11, 0x4c, 0x24, 15]), // overlap
        (2, &[0xc5, 0xf8, 0x11, 0x4c, 0x24, 17]), // gap
        (3, &[0xc5, 0xfc, 0x10, 2]),              // different pointer
        (3, &[0xc5, 0xfc, 0x28, 1]),              // aligned load can fault
        (3, &[0xc5, 0xfc, 0x10, 0x41, 0xf0]),     // negative offset
        (3, &[0xc5, 0xfc, 0x10, 1, 0x90]),        // compound span
    ];
    for &(index, replacement) in cases {
        let mut instructions = original;
        instructions[index] = replacement;
        let mut fragment = make_x86_single_block_fragment(&instructions);
        assert!(!super::x86::peephole::forward_stack_lanes(
            &mut fragment.blocks[0].instructions
        ));
    }
    let mut instructions = original.to_vec();
    instructions.insert(3, &[0x48, 0x89, 0xd1]); // clobber rcx
    let mut fragment = make_x86_single_block_fragment(&instructions);
    assert!(!super::x86::peephole::forward_stack_lanes(
        &mut fragment.blocks[0].instructions
    ));
}

#[test]
fn forward_stack_lanes_crosses_only_disjoint_copy_stores() {
    // The source spans [rsp+64, rsp+128). Put the output at rsp+32
    // and vary its signed displacement, including one-byte overlaps.
    let original: [&[u8]; 9] = [
        &[0x48, 0x8d, 0x54, 0x24, 64], // lea rdx,[rsp+64]
        &[0x48, 0x8d, 0x4c, 0x24, 32], // lea rcx,[rsp+32]
        &[0xc5, 0xf8, 0x11, 0x44, 0x24, 64],
        &[0xc5, 0xf8, 0x11, 0x4c, 0x24, 80],
        &[0xc5, 0xf8, 0x11, 0x54, 0x24, 96],
        &[0xc5, 0xf8, 0x11, 0x5c, 0x24, 112],
        &[0xc5, 0xfc, 0x10, 2],
        &[0xc5, 0xfc, 0x11, 0x41, 0],
        &[0xc5, 0xfc, 0x10, 0x42, 32],
    ];
    for (base, disp, forward) in [
        (0x41, 0, true),
        (0x41, 1, false),
        (0x41, 95, false),
        (0x41, 96, true),
        (0x41, 0xf0, true),
        (0x40, 0, false),
    ] {
        let mut insns = original;
        let store = [0xc5, 0xfc, 0x11, base, disp];
        insns[7] = &store;
        let mut fragment = make_x86_single_block_fragment(&insns);
        let rows = &mut fragment.blocks[0].instructions;
        assert!(super::x86::peephole::forward_stack_lanes(rows));
        assert_eq!(rows[6].bytes, [0xc4, 0xe3, 0x7d, 0x18, 0xc1, 1]);
        assert_eq!(rows[7].bytes, store);
        if forward {
            assert_eq!(rows[8].bytes, [0xc4, 0xe3, 0x6d, 0x18, 0xc3, 1]);
        } else if base == 0x40 {
            // Unknown destination: both halves must still come from memory.
            assert_eq!(
                rows[8].bytes,
                [
                    0xc5, 0xf8, 0x10, 0x42, 32, 0xc4, 0xe3, 0x7d, 0x18, 0x42, 48, 1
                ]
            );
        } else {
            assert_eq!(rows[8].bytes, original[8]);
        }
    }
    for replacement in [0x54, 0x64] {
        // redefine rdx or rsp
        let mut insns = original;
        let lea = [0x48, 0x8d, replacement, 0x24, 32];
        insns[1] = &lea;
        let mut fragment = make_x86_single_block_fragment(&insns);
        assert!(!super::x86::peephole::forward_stack_lanes(
            &mut fragment.blocks[0].instructions
        ));
    }
}

#[test]
fn stack_lane_setup_may_cross_simd_only_before_the_first_store() {
    let lea = &[0x48, 0x8d, 0x14, 0x24][..]; // rdx = rsp
    let extract = &[0xc4, 0xe3, 0x7d, 0x19, 0xc0, 1][..]; // vextractf128 xmm0,ymm0,1
    let low = &[0xc5, 0xf8, 0x11, 4, 0x24][..];
    let high = &[0xc5, 0xf8, 0x11, 0x4c, 0x24, 16][..];
    let load = &[0xc5, 0xfc, 0x10, 2][..];
    let mut fragment = make_x86_single_block_fragment(&[lea, extract, low, high, load]);
    let rows = &mut fragment.blocks[0].instructions;
    assert!(super::x86::peephole::forward_stack_lanes(rows));
    assert_eq!(rows[1].bytes, extract);
    assert_eq!(rows[4].bytes, [0xc4, 0xe3, 0x7d, 0x18, 0xc1, 1]);

    for instructions in [
        [lea, low, extract, high, load],
        [lea, low, high, extract, load],
        [lea, &[0xc5, 0xf9, 0x7e, 0xc2], low, high, load], // vmovd edx,xmm0
        [lea, &[0x48, 0x89, 0xca], low, high, load],       // mov rdx,rcx
        [lea, &[0x48, 0x83, 0xec, 0x10], low, high, load], // sub rsp,16
        [lea, &[0xc5, 0xf8, 0x10, 0xc0, 0x90], low, high, load], // compound span
    ] {
        let mut fragment = make_x86_single_block_fragment(&instructions);
        assert!(!super::x86::peephole::forward_stack_lanes(
            &mut fragment.blocks[0].instructions
        ));
    }
}

#[test]
fn split_stack_reload_keeps_extended_registers_and_checks_disp8() {
    let mut instructions: Vec<&[u8]> = vec![&[0x4c, 0x8d, 0x24, 0x24]]; // lea r12,[rsp]
    let stores: Vec<_> = (0..10)
        .map(|i| [0xc5, 0xf8, 0x11, 0x84, 0x24, i * 16, 0, 0, 0])
        .collect();
    for store in &stores {
        instructions.push(store);
    }
    instructions.extend_from_slice(&[
        &[0xc4, 0xc1, 0x7c, 0x10, 0x0c, 0x24], // ymm1 <- [r12]
        &[0xc5, 0xfc, 0x11, 0x08],             // [rax] <- ymm1, unknown alias
    ]);
    for disp in [32, 112] {
        let load = [0xc4, 0x41, 0x7c, 0x10, 0x54, 0x24, disp]; // ymm10 <- [r12+disp]
        let mut sequence = instructions.clone();
        sequence.push(&load);
        let mut fragment = make_x86_single_block_fragment(&sequence);
        let rows = &mut fragment.blocks[0].instructions;
        assert!(super::x86::peephole::forward_stack_lanes(rows));
        let reload = &rows.last().unwrap().bytes;
        if disp == 32 {
            assert_eq!(
                reload.as_slice(),
                [
                    0xc4, 0x41, 0x78, 0x10, 0x54, 0x24, 32, 0xc4, 0x43, 0x2d, 0x18, 0x54, 0x24, 48,
                    1,
                ]
            );
        } else {
            assert_eq!(reload.as_slice(), load);
        }
    }
}

#[test]
fn stack_copies_with_interleaved_addresses_split_both_reloads() {
    let mut instructions: Vec<&[u8]> = vec![
        &[0x48, 0x8d, 0x14, 0x24],     // rdx = rsp
        &[0x48, 0x8d, 0x4c, 0x24, 64], // rcx = rsp+64
    ];
    let stores: Vec<_> = (0..8)
        .map(|i| [0xc5, 0xf8, 0x11, 0x44, 0x24, i * 16])
        .collect();
    for (group, base) in [2, 1].into_iter().enumerate() {
        for store in &stores[group * 4..group * 4 + 4] {
            instructions.push(store);
        }
        instructions.push(if base == 2 {
            &[0xc5, 0xfc, 0x10, 2]
        } else {
            &[0xc5, 0xfc, 0x10, 1]
        });
        instructions.push(&[0xc5, 0xfc, 0x11, 0]);
        instructions.push(if base == 2 {
            &[0xc5, 0xfc, 0x10, 0x42, 32]
        } else {
            &[0xc5, 0xfc, 0x10, 0x41, 32]
        });
    }
    let mut fragment = make_x86_single_block_fragment(&instructions);
    let rows = &mut fragment.blocks[0].instructions;
    assert!(super::x86::peephole::forward_stack_lanes(rows));
    for (index, operand) in [(8, 0x42), (15, 0x41)] {
        assert_eq!(
            rows[index].bytes,
            [
                0xc5, 0xf8, 0x10, operand, 32, 0xc4, 0xe3, 0x7d, 0x18, operand, 48, 1
            ]
        );
    }
}

#[test]
fn x86_conditional_self_move_requires_full_width_and_equal_registers() {
    for condition in 0x40u8..=0x4f {
        for destination in 0u8..16 {
            for source in 0u8..16 {
                let rex = 0x48 | ((destination >> 3) << 2) | (source >> 3);
                let modrm = 0xc0 | ((destination & 7) << 3) | (source & 7);
                let bytes = [rex, 0x0f, condition, modrm];
                let original = make_x86_single_block_fragment(&[&bytes]);
                let optimized =
                    replay_optimized_source(&original, Architecture::X86_64, None, None).unwrap();
                if cfg!(feature = "elide-self-cmov") && destination == source {
                    assert!(optimized.bytes.is_empty());
                    assert_eq!(optimized.byte_count, 0);
                } else {
                    assert_eq!(optimized.bytes, bytes);
                }
            }
        }
    }
}

#[test]
fn x86_conditional_self_move_preserves_noncanonical_and_effectful_rows() {
    for bytes in [
        &[0x0f, 0x43, 0xc0][..],
        &[0x45, 0x0f, 0x43, 0xc0],
        &[0x48, 0x0f, 0x43, 0x00],
        &[0x48, 0x0f, 0x43, 0xc0, 0x90],
        &[0x48, 0x0f, 0x43],
        &[0x48, 0x0f, 0xaf, 0xc0],
    ] {
        let original = make_x86_single_block_fragment(&[bytes]);
        let optimized =
            replay_optimized_source(&original, Architecture::X86_64, None, None).unwrap();
        assert_eq!(optimized.bytes, bytes);
    }
}

#[cfg(feature = "elide-self-cmov")]
#[test]
fn x86_conditional_self_move_keeps_live_flags_and_updates_offsets() {
    let compare = [0x48, 0x83, 0xf8, 0x01];
    let dependent = [0x48, 0x0f, 0x42, 0xc1];
    let source = make_x86_single_block_fragment(&[&compare, &[0x4d, 0x0f, 0x43, 0xc0], &dependent]);
    let mut fragment = source.clone();
    opt_x86(&mut fragment);
    assert_eq!(fragment.bytes, [compare, dependent].concat());
    assert_eq!(fragment.blocks[0].byte_count, 8);
    assert_eq!(fragment.blocks[0].instructions[2].offset, 4);
    assert_eq!(fragment.bytes, replay_x86(&source));
}

#[test]
fn x86_dead_vector_load_elision_respects_vmovss_and_vmovsd_vvvv_read() {
    // `vmovups (%rsp), %xmm0` (stack load into xmm0)
    let load_xmm0: &[u8] = &[0xc5, 0xf8, 0x10, 0x04, 0x24];
    // `vpxor %xmm0, %xmm0, %xmm0` (kills xmm0)
    let kill_xmm0: &[u8] = &[0xc5, 0xf9, 0xef, 0xc0];
    // Positive control: `vmovups %xmm2, %xmm5` (`pp=0`, 2-op move, does NOT read xmm0).
    let full_move: &[u8] = &[0xc5, 0xf8, 0x10, 0xea];
    // Negative twin 1: `vmovsd %xmm2, %xmm0, %xmm5` (`0x10`, `pp=3`, `vvvv=0` reads xmm0).
    let merge_vmovsd_0x10: &[u8] = &[0xc5, 0xfb, 0x10, 0xea];
    // Negative twin 2: `vmovss %xmm5, %xmm0, %xmm2` (`0x11`, `pp=2`, `vvvv=0` reads xmm0).
    let merge_vmovss_0x11: &[u8] = &[0xc5, 0xfa, 0x11, 0xea];

    // Positive control: `load_xmm0` is dead before `kill_xmm0` and is elided.
    let mut pos = make_x86_single_block_fragment(&[load_xmm0, full_move, kill_xmm0]);
    assert!(super::x86::peephole::optimize_x86_64_region(
        &mut pos.blocks[0].instructions,
        true,
        0,
    ));
    assert!(
        pos.blocks[0].instructions[0].bytes.is_empty(),
        "dead stack vector load before unrelated 2-op vmovups should be elided"
    );

    // Negative twins: `vmovsd` (`0x10`, `pp=3`) and `vmovss` (`0x11`, `pp=2`) read `vvvv = xmm0`,
    // so `load_xmm0` is live and must be preserved.
    for merge_insn in [merge_vmovsd_0x10, merge_vmovss_0x11] {
        let mut neg = make_x86_single_block_fragment(&[load_xmm0, merge_insn, kill_xmm0]);
        super::x86::peephole::optimize_x86_64_region(&mut neg.blocks[0].instructions, true, 0);
        assert_eq!(
            neg.blocks[0].instructions[0].bytes, load_xmm0,
            "stack load into xmm0 must not be elided when read as vvvv by scalar merge move"
        );
    }
}

#[test]
fn x86_liveness_sees_the_input_copy_and_variable_shift_count() {
    use super::aarch64::decode::REG_FLAGS;
    use super::x86::decode::decode_liveness;
    // mov r10, rdi; shr r10, cl. A masked count of zero leaves flags live.
    let pair = [0x49, 0x89, 0xfa, 0x49, 0xd3, 0xea];
    let effects = decode_liveness(&pair);
    assert_eq!(effects.reads, (1 << 7) | (1 << 1) | REG_FLAGS);
    assert_eq!(effects.writes, (1 << 10) | REG_FLAGS);
    assert!(decode_x86_64(&pair).is_barrier);
    assert!(decode_liveness(&pair[..5]).is_barrier);
    assert!(decode_liveness(&[0x48, 0xd3, 0x28]).is_barrier);
    let fixed = decode_liveness(&[0x49, 0xd1, 0xea]);
    assert_eq!(fixed.reads, 1 << 10);
    assert_eq!(fixed.writes, (1 << 10) | REG_FLAGS);
}

#[test]
fn x86_decode_fails_closed_on_16bit_prefix_and_tracks_partial_movb_and_zero_shift_flags() {
    use super::aarch64::decode::REG_FLAGS;

    // 1. 0x66 without REX.W selects 16-bit operands/immediates -> must decode as BARRIER
    // (matching Omega `decode_x86_64_insn`), while 0x66 + REX.W stays 64-bit.
    assert!(decode_x86_64(&[0x66, 0x31, 0xc0]).is_barrier); // xor %ax, %ax
    assert!(decode_x86_64(&[0x66, 0xb8, 0x01, 0x00]).is_barrier); // mov $1, %ax
    assert!(decode_x86_64(&[0x66, 0x8b, 0x00]).is_barrier); // mov (%rax), %ax
    assert!(decode_x86_64(&[0x66, 0x89, 0xd8]).is_barrier); // mov %bx, %ax
    let xor_rax_66 = decode_x86_64(&[0x66, 0x48, 0x31, 0xc0]); // xor %rax, %rax (REX.W overrides 0x66)
    assert!(!xor_rax_66.is_barrier);
    assert_eq!(xor_rax_66.reads, 0);
    assert_eq!(xor_rax_66.writes, 1 | REG_FLAGS);

    // 2. 8-bit register-writing `movb` (`0x8a` / `0x88` reg-reg) preserves upper 56 bits of destination,
    // so the destination register must appear in `reads`.
    let movb_register_register = decode_x86_64(&[0x40, 0x88, 0xd8]); // movb %bl, %al
    assert!(!movb_register_register.is_barrier);
    assert_ne!(
        movb_register_register.reads & (1 << 0),
        0,
        "movb %bl, %al must read %rax"
    );
    assert_ne!(
        movb_register_register.reads & (1 << 3),
        0,
        "movb %bl, %al must read %rbx"
    );
    assert_eq!(movb_register_register.writes, 1 << 0);

    let movb_memory_register = decode_x86_64(&[0x40, 0x8a, 0x06]); // movb (%rsi), %al
    assert!(!movb_memory_register.is_barrier);
    assert_ne!(
        movb_memory_register.reads & (1 << 0),
        0,
        "movb (%rsi), %al must read %rax"
    );
    assert_ne!(
        movb_memory_register.reads & (1 << 6),
        0,
        "movb (%rsi), %al must read %rsi"
    );
    assert_eq!(movb_memory_register.writes, 1 << 0);

    // 3. `0xc1` shifts by masked count 0 leave RFLAGS untouched; nonzero shifts write RFLAGS.
    let shl_nonzero = decode_x86_64(&[0x48, 0xc1, 0xe1, 3]); // shlq $3, %rcx
    assert!(!shl_nonzero.is_barrier);
    assert_ne!(shl_nonzero.writes & REG_FLAGS, 0);

    for zero_shift in [
        &[0x48, 0xc1, 0xe1, 0][..],  // shlq $0, %rcx
        &[0x48, 0xc1, 0xe1, 64][..], // shlq $64, %rcx (64 & 63 == 0)
        &[0xc1, 0xe1, 32][..],       // shll $32, %ecx (32 & 31 == 0)
    ] {
        let d = decode_x86_64(zero_shift);
        assert!(!d.is_barrier);
        assert_eq!(
            d.writes & REG_FLAGS,
            0,
            "zero-count 0xc1 shift must not claim to overwrite RFLAGS"
        );
    }

    // 4. Memory-operand `imul` (`0x0f 0xaf`, `0x6b`, `0x69`) reports 4-byte access without REX.W and 8-byte with REX.W.
    use super::aarch64::decode::{MemAccess, MemLoc};
    for (bytes, expected_size) in [
        (&[0x0f, 0xaf, 0x44, 0x24, 0x08][..], 4u8), // imul eax, [rsp+8]
        (&[0x48, 0x0f, 0xaf, 0x44, 0x24, 0x08][..], 8u8), // imul rax, [rsp+8]
        (&[0x6b, 0x44, 0x24, 0x08, 0x03][..], 4u8), // imul eax, [rsp+8], 3
        (&[0x48, 0x6b, 0x44, 0x24, 0x08, 0x03][..], 8u8), // imul rax, [rsp+8], 3
        (&[0x69, 0x44, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00][..], 4u8), // imul eax, [rsp+8], 1
        (
            &[0x48, 0x69, 0x44, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00][..],
            8u8,
        ), // imul rax, [rsp+8], 1
    ] {
        let d = decode_x86_64(bytes);
        assert!(!d.is_barrier);
        assert_eq!(
            d.mem,
            MemAccess::Load(MemLoc::BaseOffset {
                base: 4,
                offset: 8,
                size: expected_size,
            })
        );
    }
}

#[test]
fn aarch64_decode_tracks_rd_reads_on_bsl_bit_bif_saba_and_rejects_prfm() {
    use super::aarch64::decode::simd_reg;

    // Positive controls: `orr v0.16b, v1.16b, v2.16b` and `eor v0.16b, v1.16b, v2.16b` overwrite v0 without reading it.
    for pure_bitwise in [0x4ea2_1c20u32, 0x6e22_1c20u32] {
        let d = decode_aarch64(pure_bitwise);
        assert!(!d.is_barrier);
        assert_eq!(d.reads, simd_reg(1) | simd_reg(2));
        assert_eq!(d.writes, simd_reg(0));
    }

    // Negative twins: `bsl`, `bit`, `bif`, `saba`, and `uaba` all read their destination `v0` as an input.
    for rd_reading in [
        0x6e62_1c20u32, // bsl v0.16b, v1.16b, v2.16b
        0x6ea2_1c20u32, // bit v0.16b, v1.16b, v2.16b
        0x6ee2_1c20u32, // bif v0.16b, v1.16b, v2.16b
        0x4e22_7c20u32, // saba v0.16b, v1.16b, v2.16b
        0x6e22_7c20u32, // uaba v0.16b, v1.16b, v2.16b
    ] {
        let d = decode_aarch64(rd_reading);
        assert!(!d.is_barrier);
        assert_eq!(
            d.reads,
            simd_reg(0) | simd_reg(1) | simd_reg(2),
            "NEON instruction {rd_reading:#010x} must include destination v0 in reads"
        );
        assert_eq!(d.writes, simd_reg(0));
    }

    // `prfm pldl1keep, [x1, x2]` must fail closed as a barrier instead of decoding as a GPR load.
    assert!(decode_aarch64(0xf8a2_6820).is_barrier);
}

#[test]
fn x86_spill_reload_invalidates_cached_slot_across_vmovntdq_and_cmov_rsp_escape() {
    use super::spill_reload::eliminate_redundant_spill_reloads;
    use super::x86::peephole::{VexMemEffect, classify_vex_simd_mem};

    // 1. `vmovntdq` (`VEX.66.0F.E7`) is a memory-only store, never `NoneOrLoad`.
    let vmovntdq_sp = [0xc5, 0xf9, 0xe7, 0x44, 0x24, 0x10]; // vmovntdq %xmm0, 16(%rsp)
    let vmovntdq_rax = [0xc5, 0xf9, 0xe7, 0x00]; // vmovntdq %xmm0, (%rax)
    let vmovntdq_reg_invalid = [0xc5, 0xf9, 0xe7, 0xc0];
    assert_eq!(
        classify_vex_simd_mem(&vmovntdq_sp),
        Some(VexMemEffect::StoreSp {
            offset: 16,
            size: 16
        })
    );
    assert_eq!(
        classify_vex_simd_mem(&vmovntdq_rax),
        Some(VexMemEffect::StoreOther)
    );
    assert_eq!(classify_vex_simd_mem(&vmovntdq_reg_invalid), None);

    let store_sp = [0x48, 0x89, 0x44, 0x24, 0x10]; // mov %rax, 16(%rsp)
    let load_sp = [0x48, 0x8b, 0x4c, 0x24, 0x10]; // mov 16(%rsp), %rcx
    let vmovdqu_load_sp = [0xc5, 0xfa, 0x6f, 0x44, 0x24, 0x10]; // vmovdqu 16(%rsp), %xmm0

    // Positive twin: VEX load does not overwrite `[rsp + 16]`, so reload forwards `mov %rax, %rcx`.
    let mut pos = make_x86_single_block_fragment(&[&store_sp, &vmovdqu_load_sp, &load_sp]);
    assert!(eliminate_redundant_spill_reloads(
        &mut pos,
        Architecture::X86_64,
        None
    ));
    assert_eq!(pos.blocks[0].instructions[2].bytes, vec![0x48, 0x89, 0xc1]);

    // Negative twin: `vmovntdq %xmm0, 16(%rsp)` overwrites `[rsp + 16]`, so reload must remain.
    let mut neg = make_x86_single_block_fragment(&[&store_sp, &vmovntdq_sp, &load_sp]);
    assert!(!eliminate_redundant_spill_reloads(
        &mut neg,
        Architecture::X86_64,
        None
    ));
    assert_eq!(neg.blocks[0].instructions[2].bytes, load_sp);

    // Negative twin: `cmove %rsp, %rbx` escapes `%rsp`, so an indirect store `mov %rdx, (%rbx)` must flush.
    let cmove_rsp = [0x48, 0x0f, 0x44, 0xdc]; // cmove %rsp, %rbx
    let store_rbx = [0x48, 0x89, 0x13]; // mov %rdx, (%rbx)
    let mut cmov_neg =
        make_x86_single_block_fragment(&[&store_sp, &cmove_rsp, &store_rbx, &load_sp]);
    assert!(!eliminate_redundant_spill_reloads(
        &mut cmov_neg,
        Architecture::X86_64,
        None
    ));
    assert_eq!(cmov_neg.blocks[0].instructions[3].bytes, load_sp);
}

#[test]
fn aarch64_spill_reload_detects_multi_word_and_extended_reg_sp_escape() {
    use super::spill_reload::eliminate_redundant_spill_reloads;

    let str_sp = 0xf900_0be1u32.to_le_bytes(); // str x1, [sp, #16]
    let ldr_sp = 0xf940_0be4u32.to_le_bytes(); // ldr x4, [sp, #16]
    let str_x2 = 0xf900_0043u32.to_le_bytes(); // str x3, [x2]
    let movz_x2_16 = 0xd280_0202u32.to_le_bytes(); // movz x2, #16
    let add_x2_sp_x2 = 0x8b22_63e2u32.to_le_bytes(); // add x2, sp, x2 (extended reg)
    let add_x2_x5_x2 = 0x8b02_00a2u32.to_le_bytes(); // add x2, x5, x2 (non-SP)

    let mut multi_escape = Vec::with_capacity(8);
    multi_escape.extend_from_slice(&movz_x2_16);
    multi_escape.extend_from_slice(&add_x2_sp_x2);

    let mut multi_non_escape = Vec::with_capacity(8);
    multi_non_escape.extend_from_slice(&movz_x2_16);
    multi_non_escape.extend_from_slice(&add_x2_x5_x2);

    // Negative twin: earlier multi-word row containing `add x2, sp, x2` escapes SP,
    // so a later `[x2]` store invalidates `[sp, #16]`.
    let mut neg = make_x86_single_block_fragment(&[&multi_escape, &str_sp, &str_x2, &ldr_sp]);
    assert!(!eliminate_redundant_spill_reloads(
        &mut neg,
        Architecture::Aarch64,
        None
    ));
    assert_eq!(neg.blocks[0].instructions[3].bytes, ldr_sp);

    // Positive twin: without SP escape (`add x2, x5, x2`), `[x2]` store cannot alias `[sp, #16]` -> forwards `mov x4, x1`.
    let mut pos = make_x86_single_block_fragment(&[&multi_non_escape, &str_sp, &str_x2, &ldr_sp]);
    assert!(eliminate_redundant_spill_reloads(
        &mut pos,
        Architecture::Aarch64,
        Some(&private_slot_frame(MachineId::new(1).unwrap(), 16, 8))
    ));
    assert_eq!(
        pos.blocks[0].instructions[3].bytes,
        0xaa01_03e4u32.to_le_bytes()
    );
}

#[test]
fn x86_peephole_respects_vmovntdq_read_and_fails_closed_on_vmaskmovdqu_and_high_byte_movzx() {
    use super::spill_reload::eliminate_redundant_spill_reloads;
    use super::x86::decode::decode_x86_64;
    use super::x86::peephole::{
        classify_vex_simd_mem, decode_vex_simd_gpr_reads, optimize_x86_64_region,
    };

    // 1. `vmovntdq (%rsi), %xmm1` (`c5 f9 e7 0e`) reads `%xmm1` and writes memory,
    //    so `vmovdqu (%rdi), %xmm1; vpaddd %xmm1, %xmm0, %xmm2` must NOT fold away `%xmm1`.
    let vmovdqu_xmm1_rdi = [0xc5, 0xfa, 0x6f, 0x0f]; // vmovdqu (%rdi), %xmm1
    let vpaddd_xmm2_xmm0_xmm1 = [0xc5, 0xf9, 0xfe, 0xd1]; // vpaddd %xmm1, %xmm0, %xmm2
    let vmovntdq_rsi_xmm1 = [0xc5, 0xf9, 0xe7, 0x0e]; // vmovntdq %xmm1, (%rsi)
    let vpxor_xmm1_zero = [0xc5, 0xf1, 0xef, 0xc9]; // vpxor %xmm1, %xmm1, %xmm1 (kills %xmm1)

    let mut nt_neg = make_x86_single_block_fragment(&[
        &vmovdqu_xmm1_rdi,
        &vpaddd_xmm2_xmm0_xmm1,
        &vmovntdq_rsi_xmm1,
    ]);
    assert!(!optimize_x86_64_region(
        &mut nt_neg.blocks[0].instructions,
        false,
        u16::MAX
    ));
    assert_eq!(nt_neg.blocks[0].instructions[0].bytes, vmovdqu_xmm1_rdi);

    // Positive twin: when `%xmm1` is overwritten by `vpxor`, the load folds into `vpaddd`.
    let mut nt_pos = make_x86_single_block_fragment(&[
        &vmovdqu_xmm1_rdi,
        &vpaddd_xmm2_xmm0_xmm1,
        &vpxor_xmm1_zero,
    ]);
    assert!(optimize_x86_64_region(
        &mut nt_pos.blocks[0].instructions,
        false,
        u16::MAX
    ));
    assert!(nt_pos.blocks[0].instructions[0].bytes.is_empty());

    // 2. `vmaskmovdqu %xmm2, %xmm1` (`c5 f9 f7 ca`) implicitly reads `%rdi` and stores to `(%rdi)`,
    //    so VEX memory/GPR analyzers fail closed, vector load folding refuses, and spill reload flushes.
    let vmaskmovdqu_xmm1_xmm2 = [0xc5, 0xf9, 0xf7, 0xca];
    assert_eq!(classify_vex_simd_mem(&vmaskmovdqu_xmm1_xmm2), None);
    assert_eq!(decode_vex_simd_gpr_reads(&vmaskmovdqu_xmm1_xmm2), None);

    let mut mask_neg = make_x86_single_block_fragment(&[
        &vmovdqu_xmm1_rdi,
        &vpaddd_xmm2_xmm0_xmm1,
        &vmaskmovdqu_xmm1_xmm2,
    ]);
    assert!(!optimize_x86_64_region(
        &mut mask_neg.blocks[0].instructions,
        false,
        u16::MAX
    ));
    assert_eq!(mask_neg.blocks[0].instructions[0].bytes, vmovdqu_xmm1_rdi);

    let store_sp = [0x48, 0x89, 0x44, 0x24, 0x10]; // mov %rax, 16(%rsp)
    let load_sp = [0x48, 0x8b, 0x4c, 0x24, 0x10]; // mov 16(%rsp), %rcx
    let mut mask_spill =
        make_x86_single_block_fragment(&[&store_sp, &vmaskmovdqu_xmm1_xmm2, &load_sp]);
    assert!(!eliminate_redundant_spill_reloads(
        &mut mask_spill,
        Architecture::X86_64,
        None
    ));
    assert_eq!(mask_spill.blocks[0].instructions[2].bytes, load_sp);

    // 3. `movzx`/`movsx` 8-bit without REX (`ah`..`bh`, rm >= 4) must decode as a barrier,
    //    while low-byte (`al`) and REX-prefixed (`spl`) forms decode normally.
    assert!(decode_x86_64(&[0x0f, 0xb6, 0xc4]).is_barrier); // movzbl %ah, %eax
    assert!(decode_x86_64(&[0x0f, 0xbe, 0xc5]).is_barrier); // movsbl %ch, %eax
    let movzx_al = decode_x86_64(&[0x0f, 0xb6, 0xc0]); // movzbl %al, %eax
    assert!(!movzx_al.is_barrier);
    assert_eq!(movzx_al.reads, 1u128 << 0);
    assert_eq!(movzx_al.writes, 1u128 << 0);
    let movzx_spl = decode_x86_64(&[0x40, 0x0f, 0xb6, 0xc4]); // movzbl %spl, %eax
    assert!(!movzx_spl.is_barrier);
    assert_eq!(movzx_spl.reads, 1u128 << 4);
    assert_eq!(movzx_spl.writes, 1u128 << 0);
}

#[test]
fn aarch64_fail_closed_encoders_and_unallocated_immediate_and_bitfield_encodings() {
    use super::aarch64::decode::{
        PairRegClass, SingleRegClass, decode_aarch64, encode_ldp_stp, encode_post_index_pair,
        encode_post_index_single,
    };

    // 1. encode_ldp_stp rejects OOB registers and duplicate load targets, allowing duplicate store targets.
    assert!(encode_ldp_stp(true, PairRegClass::X, 32, 1, 31, 0).is_none());
    assert!(encode_ldp_stp(true, PairRegClass::X, 0, 32, 31, 0).is_none());
    assert!(encode_ldp_stp(true, PairRegClass::X, 0, 1, 32, 0).is_none());
    assert!(encode_ldp_stp(true, PairRegClass::X, 3, 3, 31, 0).is_none());
    assert!(encode_ldp_stp(false, PairRegClass::X, 3, 3, 31, 0).is_some());

    // 2. encode_post_index_single rejects OOB registers and GPR writeback aliasing (SIMD may share number).
    assert!(encode_post_index_single(true, SingleRegClass::X, 32, 1, 8).is_none());
    assert!(encode_post_index_single(true, SingleRegClass::X, 0, 32, 8).is_none());
    assert!(encode_post_index_single(true, SingleRegClass::X, 5, 5, 8).is_none());
    assert!(encode_post_index_single(false, SingleRegClass::W, 5, 5, 4).is_none());
    assert!(encode_post_index_single(true, SingleRegClass::Q, 5, 5, 16).is_some());

    // 3. encode_post_index_pair rejects OOB registers, duplicate load targets, and GPR writeback aliasing.
    assert!(encode_post_index_pair(true, PairRegClass::X, 32, 1, 2, 16).is_none());
    assert!(encode_post_index_pair(true, PairRegClass::X, 0, 0, 2, 16).is_none());
    assert!(encode_post_index_pair(true, PairRegClass::X, 2, 1, 2, 16).is_none());
    assert!(encode_post_index_pair(false, PairRegClass::X, 0, 2, 2, 16).is_none());
    assert!(encode_post_index_pair(true, PairRegClass::Q, 2, 3, 2, 32).is_some());

    // 4. Unallocated 32-bit logical immediate (sf=0, N=1), mov-wide (sf=0, hw>=2), and bitfield (sf != N).
    assert!(decode_aarch64(0x1240_0000).is_barrier);
    assert!(!decode_aarch64(0x9240_0000).is_barrier);
    assert!(decode_aarch64(0x52c0_0020).is_barrier);
    assert!(!decode_aarch64(0xd2c0_0020).is_barrier);
    assert!(decode_aarch64(0x5340_1c20).is_barrier); // ubfm w0, w1 with sf=0, N=1 (unallocated)
    assert!(decode_aarch64(0xd300_1c20).is_barrier); // ubfm x0, x1 with sf=1, N=0 (unallocated)
    assert!(!decode_aarch64(0x5300_1c20).is_barrier); // ubfm w0, w1, #0, #7 (uxtb)
    assert!(!decode_aarch64(0xd340_1c20).is_barrier); // ubfm x0, x1, #0, #7
}

#[test]
fn x86_vector_loops_reuse_only_proven_byte_counts() {
    use selected_instructions::SelectedInstructionKind;
    let physical = isa_x86_64::validated_x86_64_physical_register_model();
    let operands = ["rdi", "rax", "rcx"].map(|name| physical.model().view_named(name).unwrap().id);
    let key = MachineAlternativeKey {
        family: MachineAlternativeFamily::VectorZeroBytes,
        variant: 0,
    };
    let encoding = isa_x86_64::encode_x86_64_selected_form(
        physical,
        SelectedInstructionKind::VectorZeroBytes,
        key,
        &operands,
    )
    .unwrap();
    let original = encoding.bytes();
    let optimize = |intervening: &[u8]| {
        let mut fragment = make_x86_single_block_fragment(&[
            &[0xb8, 0, 8, 0, 0], // mov eax, 2048
            original,
            intervening,
            original,
            &[0x0f, 0x94, 0xc2], // sete dl consumes the final CMP
        ]);
        let rows = &mut fragment.blocks[0].instructions;
        rows[1].alternative = key;
        rows[3].alternative = key;
        super::x86::peephole::optimize_x86_64_region(rows, false, u16::MAX);
        assert!(rows[1].bytes.len() < original.len());
        assert!(rows[1].bytes.ends_with(&[0x48, 0x39, 0xc1, 0x72, 0xdb]));
        assert_eq!(rows[4].bytes, [0x0f, 0x94, 0xc2]);
        rows[3].bytes.clone()
    };
    assert!(optimize(&[0x48, 0x8d, 0x7f, 0x10]).len() < original.len()); // lea rdi, [rdi+16]
    assert_eq!(optimize(&[0x48, 0x89, 0xd0]), original); // unknown rdx -> rax
    assert_eq!(optimize(&[0x0f, 0x94, 0xc0]), original); // sete al
    assert_eq!(optimize(&[0x66, 0x89, 0xd0]), original); // mov ax, dx
    assert_eq!(optimize(&[0x48, 0x8b, 0x04, 0x24]), original); // reload count
    assert_eq!(optimize(&[0x0f, 0xa2]), original); // unknown effects
}

#[test]
fn x86_single_span_folds_require_dead_flags_and_exact_operands() {
    use super::x86::peephole::optimize_x86_64_region;

    let optimize = |bytes: &[u8], flags_dead| {
        let mut fragment = make_x86_single_block_fragment(&[bytes]);
        let rows = &mut fragment.blocks[0].instructions;
        optimize_x86_64_region(rows, flags_dead, u16::MAX);
        rows[0].bytes.clone()
    };
    // movabs $0, %r9
    let zero = [0x49, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(optimize(&zero, true), [0x45, 0x31, 0xc9]);
    assert_eq!(optimize(&zero, false), zero);
    let mut high_bit = zero;
    high_bit[9] = 0x80;
    assert_eq!(optimize(&high_bit, true), high_bit);

    // mov %r12, %r9 followed by shl $1, %r9
    let double = [0x4d, 0x89, 0xe1, 0x49, 0xd1, 0xe1];
    assert_eq!(optimize(&double, true), [0x4f, 0x8d, 0x0c, 0x24]);
    assert_eq!(optimize(&double, false), double);
    let mut other_register = double;
    other_register[5] = 0xe2;
    assert_eq!(optimize(&other_register, true), other_register);
    // A scaled index with no base needs a disp32 and would grow this span.
    let quadruple = [0x4d, 0x89, 0xe1, 0x49, 0xc1, 0xe1, 2];
    assert_eq!(optimize(&quadruple, true), quadruple);
    let add = [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0];
    assert_eq!(optimize(&add, true), [0x48, 0x8d, 0x04, 0x37]);
    assert_eq!(optimize(&add, false), add);
}

#[test]
fn aarch64_atomics_and_fences_decode_as_barriers_and_block_scheduler_reordering() {
    use super::aarch64::decode::decode_aarch64;
    use super::aarch64::ldpstp::optimize_aarch64_region;
    use super::scheduler::schedule_region;

    // Every AArch64 atomic & fence opcode must decode conservatively as a barrier.
    let barrier_words: &[(&str, u32)] = &[
        ("ldarb", 0x08df_fc20),
        ("ldarh", 0x48df_fc20),
        ("ldar w", 0x88df_fc20),
        ("ldar x", 0xc8df_fc20),
        ("stlrb", 0x089f_fc20),
        ("stlrh", 0x489f_fc20),
        ("stlr w", 0x889f_fc20),
        ("stlr x", 0xc89f_fc20),
        ("ldaxrb", 0x085f_fd2b),
        ("ldaxrh", 0x485f_fd2b),
        ("ldaxr w", 0x885f_fd2b),
        ("ldaxr x", 0xc85f_fd2b),
        ("stlxrb", 0x0811_fd30),
        ("stlxrh", 0x4811_fd30),
        ("stlxr w", 0x8811_fd30),
        ("stlxr x", 0xc811_fd30),
        ("ldaxp", 0xc87f_9822),
        ("stlxp", 0xc831_9822),
        ("dmb sy", 0xd503_3fbf),
        ("dmb ish", 0xd503_3bbf),
        ("dmb ld", 0xd503_3dbf),
        ("dmb st", 0xd503_3ebf),
        ("clrex", 0xd503_3f5f),
    ];
    for &(mnemonic, word) in barrier_words {
        assert!(
            decode_aarch64(word).is_barrier,
            "AArch64 {mnemonic} ({word:#010x}) must decode as a scheduling barrier"
        );
    }

    // Acquire load / DMB barrier: scheduler must NEVER hoist a non-atomic load above it,
    // even when the post-barrier load has high latency and zero register dependency with
    // the barrier or earlier instructions.
    let add_x6_x7_1 = 0x9100_04e6_u32; // add x6, x7, #1
    let ldr_x4_x2_8 = 0xf940_0444_u32; // ldr x4, [x2, #8]
    let add_x5_x4_1 = 0x9100_0485_u32; // add x5, x4, #1
    for &(label, barrier_word) in &[("ldar x", 0xc8df_fc23_u32), ("dmb sy", 0xd503_3fbf_u32)] {
        let region_words = [add_x6_x7_1, barrier_word, ldr_x4_x2_8, add_x5_x4_1];
        let decoded: Vec<_> = region_words
            .iter()
            .map(|&word| decode_aarch64(word))
            .collect();
        if let Some(order) = schedule_region(&decoded) {
            let barrier_pos = order.iter().position(|&index| index == 1).unwrap();
            let load_pos = order.iter().position(|&index| index == 2).unwrap();
            assert!(
                load_pos > barrier_pos,
                "scheduler hoisted non-atomic load above {label}: order={order:?}"
            );
        }
    }

    // Release store / DMB barrier: scheduler must NEVER sink a non-atomic store below it.
    let str_x0_x2_0 = 0xf900_0040_u32; // str x0, [x2]
    let add_x8_x9_1 = 0x9100_0528_u32; // add x8, x9, #1
    for &(label, barrier_word) in &[("stlr x", 0xc89f_fc61_u32), ("dmb sy", 0xd503_3fbf_u32)] {
        let region_words = [str_x0_x2_0, barrier_word, add_x8_x9_1, add_x6_x7_1];
        let decoded: Vec<_> = region_words
            .iter()
            .map(|&word| decode_aarch64(word))
            .collect();
        if let Some(order) = schedule_region(&decoded) {
            let store_pos = order.iter().position(|&index| index == 0).unwrap();
            let barrier_pos = order.iter().position(|&index| index == 1).unwrap();
            assert!(
                store_pos < barrier_pos,
                "scheduler sunk non-atomic store below {label}: order={order:?}"
            );
        }
    }

    // ldp/stp pairing must NEVER hoist a post-acquire load or sink/hoist a pre-release store
    // across an atomic or fence barrier.
    let ldr_x1_x0_0 = 0xf940_0001_u32; // ldr x1, [x0, #0]
    let ldr_x2_x0_8 = 0xf940_0402_u32; // ldr x2, [x0, #8]
    for &(label, barrier_word) in &[("ldar x", 0xc8df_fc63_u32), ("dmb sy", 0xd503_3fbf_u32)] {
        let before = [Some(ldr_x1_x0_0), Some(barrier_word), Some(ldr_x2_x0_8)];
        let mut words = before;
        assert!(
            !optimize_aarch64_region(&mut words),
            "ldp pairing must not hoist non-atomic load across {label}"
        );
        assert_eq!(words, before);
    }

    let str_x1_x0_0 = 0xf900_0001_u32; // str x1, [x0, #0]
    let str_x2_x0_8 = 0xf900_0402_u32; // str x2, [x0, #8]
    for &(label, barrier_word) in &[("stlr x", 0xc89f_fc63_u32), ("dmb sy", 0xd503_3fbf_u32)] {
        let before = [Some(str_x1_x0_0), Some(barrier_word), Some(str_x2_x0_8)];
        let mut words = before;
        assert!(
            !optimize_aarch64_region(&mut words),
            "stp pairing must not reorder non-atomic stores across {label}"
        );
        assert_eq!(words, before);
    }
}

#[test]
fn x86_64_mmio_and_dma_writes_and_reads_never_reorder_fold_or_eliminate() {
    use selected_instructions::AccessorScalarForm;

    let mmio_read_u64 = MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
        write: false,
        bytes: 8,
    });
    let mmio_write_u64 = MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
        write: true,
        bytes: 8,
    });

    // 1. DMA buffer write (`mov %rax, 0(%rdi)`) followed by MMIO doorbell write
    //    (`mov %rcx, 8(%rdi)`) sharing the same base register `%rdi`, plus a
    //    slow load->use chain that would normally tempt the local scheduler to
    //    reorder the second store ahead of the first.
    let load_rax: &[u8] = &[0x48, 0x8b, 0x06]; // mov (%rsi), %rax (4-cycle load)
    let dma_store: &[u8] = &[0x48, 0x89, 0x07]; // mov %rax, (%rdi)
    let mmio_doorbell: &[u8] = &[0x48, 0x89, 0x4f, 0x08]; // mov %rcx, 8(%rdi)
    let mmio_doorbell_2: &[u8] = &[0x48, 0x89, 0x57, 0x08]; // mov %rdx, 8(%rdi)

    let mut fragment =
        make_x86_single_block_fragment(&[load_rax, dma_store, mmio_doorbell, mmio_doorbell_2]);
    fragment.blocks[0].instructions[0].alternative.family = MachineAlternativeFamily::Load64;
    fragment.blocks[0].instructions[1].alternative.family = MachineAlternativeFamily::Store64;
    fragment.blocks[0].instructions[2].alternative.family = mmio_write_u64;
    fragment.blocks[0].instructions[3].alternative.family = mmio_write_u64;

    optimize_function_fragment(&mut fragment, &mut [], Architecture::X86_64, None, None)
        .expect("x86-64 post_alloc_opt");
    let emitted: Vec<&[u8]> = fragment.blocks[0]
        .instructions
        .iter()
        .map(|row| row.bytes.as_slice())
        .collect();
    assert_eq!(
        emitted,
        vec![load_rax, dma_store, mmio_doorbell, mmio_doorbell_2],
        "DMA store and repeated MMIO doorbell writes must preserve exact count and program order"
    );

    // 2. Repeated MMIO reads (`mov (%rdi), %rax` x2) followed by `add %rax, %rcx`:
    //    neither read may be CSE'd, reordered, or memory-operand-folded into `add`.
    let mmio_load_1: &[u8] = &[0x48, 0x8b, 0x07]; // mov (%rdi), %rax
    let mmio_load_2: &[u8] = &[0x48, 0x8b, 0x17]; // mov (%rdi), %rdx
    let add_rax_rcx: &[u8] = &[0x48, 0x01, 0xc1]; // add %rax, %rcx
    let mut read_fragment =
        make_x86_single_block_fragment(&[mmio_load_1, mmio_load_2, add_rax_rcx]);
    read_fragment.blocks[0].instructions[0].alternative.family = mmio_read_u64;
    read_fragment.blocks[0].instructions[1].alternative.family = mmio_read_u64;
    read_fragment.blocks[0].instructions[2].alternative.family =
        MachineAlternativeFamily::WrappingAddI64;

    optimize_function_fragment(
        &mut read_fragment,
        &mut [],
        Architecture::X86_64,
        None,
        None,
    )
    .expect("x86-64 post_alloc_opt");
    let read_emitted: Vec<&[u8]> = read_fragment.blocks[0]
        .instructions
        .iter()
        .map(|row| row.bytes.as_slice())
        .collect();
    assert_eq!(
        read_emitted,
        vec![mmio_load_1, mmio_load_2, add_rax_rcx],
        "repeated MMIO reads must never be CSE'd, reordered, or folded into ALU ops"
    );
}

#[test]
fn aarch64_mmio_and_dma_accesses_never_pair_into_ldp_stp_or_reorder() {
    use selected_instructions::AccessorScalarForm;

    let mmio_read_u64 = MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
        write: false,
        bytes: 8,
    });
    let mmio_write_u64 = MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
        write: true,
        bytes: 8,
    });

    // Adjacent 64-bit stores to [x0, #0] and [x0, #8] that `aarch64_ldpstp`
    // would pair into `stp x1, x2, [x0]` if they were ordinary RAM stores.
    let str_x1_0 = 0xf900_0001u32.to_le_bytes(); // str x1, [x0, #0]
    let str_x2_8 = 0xf900_0402u32.to_le_bytes(); // str x2, [x0, #8]
    let ldr_x3_0 = 0xf940_0003u32.to_le_bytes(); // ldr x3, [x0, #0]
    let ldr_x4_8 = 0xf940_0404u32.to_le_bytes(); // ldr x4, [x0, #8]

    let mut fragment =
        make_x86_single_block_fragment(&[&str_x1_0, &str_x2_8, &ldr_x3_0, &ldr_x4_8]);
    // First store is a normal DMA buffer store, second is an MMIO doorbell write;
    // the two loads are consecutive MMIO status reads.
    fragment.blocks[0].instructions[0].alternative.family = MachineAlternativeFamily::Store64;
    fragment.blocks[0].instructions[1].alternative.family = mmio_write_u64;
    fragment.blocks[0].instructions[2].alternative.family = mmio_read_u64;
    fragment.blocks[0].instructions[3].alternative.family = mmio_read_u64;

    optimize_function_fragment(&mut fragment, &mut [], Architecture::Aarch64, None, None)
        .expect("aarch64 post_alloc_opt");
    let emitted: Vec<&[u8]> = fragment.blocks[0]
        .instructions
        .iter()
        .map(|row| row.bytes.as_slice())
        .collect();
    assert_eq!(
        emitted,
        vec![
            str_x1_0.as_slice(),
            str_x2_8.as_slice(),
            ldr_x3_0.as_slice(),
            ldr_x4_8.as_slice(),
        ],
        "AArch64 MMIO accesses and DMA-to-MMIO sequences must never be paired into LDP/STP"
    );
}

#[test]
fn spill_reload_does_not_forward_across_mmio_or_port_io_barriers() {
    use selected_instructions::AccessorScalarForm;

    let mmio_read_u64 = MachineAlternativeFamily::AccessorScalarAccess(AccessorScalarForm {
        write: false,
        bytes: 8,
    });

    // x86-64: load [rsp+16] -> r12, MMIO read [rdi] -> rax, reload [rsp+16] -> r12.
    let load_rsp_r12: &[u8] = &[0x4c, 0x8b, 0x64, 0x24, 0x10]; // mov 0x10(%rsp), %r12
    let mmio_load_rax: &[u8] = &[0x48, 0x8b, 0x07]; // mov (%rdi), %rax
    let mut x86_frag = make_x86_single_block_fragment(&[load_rsp_r12, mmio_load_rax, load_rsp_r12]);
    x86_frag.blocks[0].instructions[0].alternative.family = MachineAlternativeFamily::Load64Frame;
    x86_frag.blocks[0].instructions[1].alternative.family = mmio_read_u64;
    x86_frag.blocks[0].instructions[2].alternative.family = MachineAlternativeFamily::Load64Frame;

    optimize_function_fragment(&mut x86_frag, &mut [], Architecture::X86_64, None, None)
        .expect("x86-64 spill_reload");
    assert_eq!(
        x86_frag.blocks[0].instructions[2].bytes.as_slice(),
        load_rsp_r12,
        "x86-64 spill_reload must not elide a reload across an MMIO barrier"
    );

    // AArch64: ldr x19, [sp, #16], MMIO ldr x0, [x1], ldr x19, [sp, #16].
    let ldr_sp_x19 = 0xf940_0bf3u32.to_le_bytes(); // ldr x19, [sp, #16]
    let mmio_ldr_x0 = 0xf940_0020u32.to_le_bytes(); // ldr x0, [x1, #0]
    let mut aarch64_frag =
        make_x86_single_block_fragment(&[&ldr_sp_x19, &mmio_ldr_x0, &ldr_sp_x19]);
    aarch64_frag.blocks[0].instructions[0].alternative.family =
        MachineAlternativeFamily::Load64Frame;
    aarch64_frag.blocks[0].instructions[1].alternative.family = mmio_read_u64;
    aarch64_frag.blocks[0].instructions[2].alternative.family =
        MachineAlternativeFamily::Load64Frame;

    optimize_function_fragment(
        &mut aarch64_frag,
        &mut [],
        Architecture::Aarch64,
        None,
        None,
    )
    .expect("aarch64 spill_reload");
    assert_eq!(
        aarch64_frag.blocks[0].instructions[2].bytes.as_slice(),
        ldr_sp_x19.as_slice(),
        "AArch64 spill_reload must not elide a reload across an MMIO barrier"
    );
}

#[test]
fn spill_reload_invalidates_address_taken_spill_slot_absent_from_stable_address_loans() {
    use machine_code::LocalStorageFrameSlot;
    use selected_instructions::{LocalStorageSlotId, MachineAlternativeFamily, VirtualRegisterId};

    let address_taken_spill = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let private_spill = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(1),
    };
    // Spill slots are always excluded from `stable_address_loans` by frame-admission.
    let mut frame_layout = test_frame(
        MachineId::new(1).unwrap(),
        vec![
            LocalStorageFrameSlot {
                id: address_taken_spill,
                frame_offset_bytes: 0x10,
                size_bytes: 8,
                alignment_bytes: 8,
            },
            LocalStorageFrameSlot {
                id: private_spill,
                frame_offset_bytes: 0x20,
                size_bytes: 8,
                alignment_bytes: 8,
            },
        ],
    );

    let lea_spill: &[u8] = &[0x48, 0x8d, 0x74, 0x24, 0x10]; // lea 0x10(%rsp), %rsi
    let load_taken: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10]; // mov 0x10(%rsp), %rbx
    let load_private: &[u8] = &[0x4c, 0x8b, 0x64, 0x24, 0x20]; // mov 0x20(%rsp), %r12
    let store_via_rsi: &[u8] = &[0x48, 0x89, 0x06]; // mov %rax, (%rsi)

    let mut fragment = make_x86_single_block_fragment(&[
        lea_spill,
        load_taken,
        load_private,
        store_via_rsi,
        load_taken,
        load_private,
    ]);
    fragment.blocks[0].instructions[0].alternative.family = MachineAlternativeFamily::FrameAddress;

    let mut unknown = fragment.clone();
    assert!(!super::spill_reload::eliminate_redundant_spill_reloads(
        &mut unknown,
        Architecture::X86_64,
        Some(&frame_layout),
    ));
    assert_eq!(
        unknown.blocks[0].instructions[4].bytes.as_slice(),
        load_taken
    );
    assert_eq!(
        unknown.blocks[0].instructions[5].bytes.as_slice(),
        load_private
    );

    // Once the owner distinguishes the two logical slots, the address
    // affects only its home. Neither instruction bytes nor stable loans
    // identify which spill was used for this address.
    frame_layout.set_allocated_facts(Box::new([false, true]), Box::new([]));
    assert!(
        super::spill_reload::eliminate_redundant_spill_reloads(
            &mut fragment,
            Architecture::X86_64,
            Some(&frame_layout),
        ),
        "private non-address-taken spill slot reload should still be elided"
    );
    assert_eq!(
        fragment.blocks[0].instructions[4].bytes.as_slice(),
        load_taken,
        "spill slot whose address was materialized by FrameAddress must be invalidated by non-SP store"
    );
    assert!(
        fragment.blocks[0].instructions[5].bytes.is_empty(),
        "distinct non-address-taken spill slot reload must still be elided"
    );
}

#[test]
fn spill_reload_detects_x86_64_rsp_store_and_barrier_escapes() {
    let load_rbx: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10]; // mov 0x10(%rsp), %rbx
    let store_non_sp: &[u8] = &[0x48, 0x89, 0x07]; // mov %rax, (%rdi)
    let escape_insns: &[(&str, &[u8])] = &[
        ("mov %rsp, (%rdi)", &[0x48, 0x89, 0x27]),
        ("16-bit mov %sp, %ax", &[0x66, 0x89, 0xe0]),
        ("16-bit mov %sp, (%rdi)", &[0x66, 0x89, 0x27]),
        ("16-bit lea (%rsp), %ax", &[0x66, 0x8d, 0x04, 0x24]),
        (
            "legacy SSE movq %rsp, %xmm0",
            &[0x66, 0x48, 0x0f, 0x6e, 0xc4],
        ),
        ("REX push %rsp", &[0x48, 0x54]),
        ("xchg %rax, %rsp", &[0x48, 0x94]),
        ("vmovq %rsp, %xmm0", &[0xc4, 0xe1, 0xf9, 0x6e, 0xc4]),
        (
            "vpinsrq $1, %rsp, %xmm0, %xmm0",
            &[0xc4, 0xe3, 0xf9, 0x22, 0xc4, 0x01],
        ),
    ];
    for &(label, escape_insn) in escape_insns {
        let mut fragment =
            make_x86_single_block_fragment(&[escape_insn, load_rbx, store_non_sp, load_rbx]);
        assert!(
            !super::spill_reload::eliminate_redundant_spill_reloads(
                &mut fragment,
                Architecture::X86_64,
                None,
            ),
            "{label}: must mark stack escaped so non-SP store invalidates cached reload"
        );
        assert_eq!(
            fragment.blocks[0].instructions[3].bytes.as_slice(),
            load_rbx,
            "{label}: reload after non-SP store must be preserved"
        );
    }
}

#[test]
fn x86_peephole_does_not_elide_mov_r32_self_after_multi_insn_span_or_zero_count_shift() {
    // Multi-instruction span: `mov eax, ecx` followed by `add rax, rdx` (writes upper 32 bits!).
    let multi_span: &[u8] = &[0x89, 0xc8, 0x48, 0x01, 0xd0];
    let trunc_eax: &[u8] = &[0x89, 0xc0]; // mov eax, eax
    let mut frag_multi = make_x86_single_block_fragment(&[multi_span, trunc_eax]);
    optimize_function_fragment(&mut frag_multi, &mut [], Architecture::X86_64, None, None)
        .expect("x86 peephole multi-insn span");
    assert_eq!(
        frag_multi.blocks[0].instructions[1].bytes.as_slice(),
        trunc_eax,
        "must not elide mov eax, eax after multi-instruction span"
    );

    // `shl eax, 0` does not perform a 32-bit zero-extending write on x86-64.
    let shl_zero: &[u8] = &[0xc1, 0xe0, 0x00];
    let mut frag_zero = make_x86_single_block_fragment(&[shl_zero, trunc_eax]);
    optimize_function_fragment(&mut frag_zero, &mut [], Architecture::X86_64, None, None)
        .expect("x86 peephole shl 0");
    assert_eq!(
        frag_zero.blocks[0].instructions[1].bytes.as_slice(),
        trunc_eax,
        "must not elide mov eax, eax after shl eax, 0"
    );

    // Positive control: `shl eax, 1` zero-extends eax to 64 bits so `mov eax, eax` is dead.
    let shl_one: &[u8] = &[0xc1, 0xe0, 0x01];
    let mut frag_one = make_x86_single_block_fragment(&[shl_one, trunc_eax]);
    optimize_function_fragment(&mut frag_one, &mut [], Architecture::X86_64, None, None)
        .expect("x86 peephole shl 1");
    assert!(
        frag_one.blocks[0].instructions[1].bytes.is_empty(),
        "shl eax, 1 zero-extends eax, so trailing mov eax, eax should still be elided"
    );
}

#[test]
fn aarch64_decode_and_ramp_registers_harden_bitmasks_and_partial_vector_ins() {
    use super::aarch64::decode::{REG_FLAGS, REG_SP, decode_aarch64, gpr_or_zr, simd_reg};

    // Flag-setting MTE `subps x0, x0, x1` (`S = 1`) must decode as a barrier,
    // while `udiv x0, x1, x2` decodes cleanly.
    assert!(decode_aarch64(0xbac1_0000).is_barrier);
    let udiv = decode_aarch64(0x9ac2_0820);
    assert!(!udiv.is_barrier);
    assert_eq!(udiv.reads, gpr_or_zr(1) | gpr_or_zr(2));
    assert_eq!(udiv.writes, gpr_or_zr(0));

    // Bit 31 set (`0x9e20_2000`) must not falsely match `fcmp`, while `fcmp d0, d1` decodes cleanly.
    assert!(decode_aarch64(0x9e20_2000).is_barrier);
    let fcmp = decode_aarch64(0x1e61_2000);
    assert!(!fcmp.is_barrier);
    assert_eq!(fcmp.reads, simd_reg(0) | simd_reg(1));
    assert_eq!(fcmp.writes, REG_FLAGS);

    // `ins v0.d[1], x1` preserves lane 0 of `v0`, so `registers` must include `v0` in `reads`.
    let (ins_reads, ins_writes) = super::aarch64::ramp::registers(0x4e18_1c20).unwrap();
    assert_eq!(ins_reads, gpr_or_zr(1) | simd_reg(0));
    assert_eq!(ins_writes, simd_reg(0));

    // `ins v0.d[1], xzr` and `fmov xzr, d0` must not treat XZR (31) as `REG_SP`.
    let (ins_zr_reads, _) = super::aarch64::ramp::registers(0x4e18_1fe0).unwrap();
    assert_eq!(ins_zr_reads & REG_SP, 0);
    assert_eq!(ins_zr_reads, simd_reg(0));
    let (_, fmov_zr_writes) = super::aarch64::ramp::registers(0x9e66_001f).unwrap();
    assert_eq!(fmov_zr_writes, 0);
}

#[test]
fn x86_64_loop_reload_promotion_preserves_header_live_in_and_foreign_call_inputs() {
    use machine_code::{
        FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
        FunctionFragmentConditionalBranchPredicate,
    };
    use semantic_vocabulary::{BoundaryMachineId, InvocationSite, OperationId};
    use target_vocabulary::CallSiteOwner;

    let make_cond_branch = |id: u32, offset: u64, src: u32, taken: u32, fall: u32| {
        let mut row = make_row(
            id,
            offset,
            vec![0x75, 0x00],
            FunctionFragmentControlProvenance::None,
        );
        row.branch = Some(std::sync::Arc::new(
            FunctionFragmentBranchEvidence::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: FunctionFragmentConditionalBranchPredicate::NonZeroV1,
                    source_block: SelectedBlockId(src),
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(taken),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(fall),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(
                        selected_instructions::MachineEncodedEffects::fallthrough_v1(
                            vec![],
                            vec![],
                        ),
                    ),
                    decoded_register_reads: std::sync::Arc::from([]),
                },
            ),
        ));
        row
    };

    // Block 0 (preheader): `mov $0, %edi` (live-in argument for call inside loop).
    // Block 1 (loop header): uses rax/rcx/rdx/rsi/r8/r9/r10/r11, reloads `0x58(%rsp)` into `%rcx`,
    //   calls Machine(2) (which implicitly reads `%rdi`), tests `%rax`, branches back to block 1.
    // Block 2 (exit): `ret`.
    // Without `!live_in[header]`, `%rdi` was the only caller-saved GPR absent from `used_gprs` and
    // `exit_live_in`, so promotion hoisted `mov 0x58(%rsp), %rdi` into block 0 and clobbered `%rdi`.
    let mov_edi_0: &[u8] = &[0xbf, 0x00, 0x00, 0x00, 0x00];
    let load_rcx_58: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x58];
    let mov_r8_rsi: &[u8] = &[0x49, 0x89, 0xf0];
    let mov_r9_rdx: &[u8] = &[0x49, 0x89, 0xd1];
    let mov_r10_r11: &[u8] = &[0x4d, 0x89, 0xda];
    let call_rel32: &[u8] = &[0xe8, 0x00, 0x00, 0x00, 0x00];
    let test_rax: &[u8] = &[0x48, 0x85, 0xc0];
    let ret: &[u8] = &[0xc3];

    let build_loop_fragment = |use_r11: bool| {
        let mut offset = 0u64;
        let mut bytes = Vec::new();
        let push = |rows: &mut Vec<FunctionFragmentInstructionSpan>,
                    offset: &mut u64,
                    bytes: &mut Vec<u8>,
                    id: u32,
                    insn: &[u8],
                    control: FunctionFragmentControlProvenance| {
            rows.push(make_row(id, *offset, insn.to_vec(), control));
            bytes.extend_from_slice(insn);
            *offset += insn.len() as u64;
        };

        let b0_start = offset;
        let mut b0 = Vec::new();
        push(
            &mut b0,
            &mut offset,
            &mut bytes,
            0,
            mov_edi_0,
            FunctionFragmentControlProvenance::None,
        );
        let b0_len = offset - b0_start;

        let b1_start = offset;
        let mut b1 = Vec::new();
        push(
            &mut b1,
            &mut offset,
            &mut bytes,
            1,
            load_rcx_58,
            FunctionFragmentControlProvenance::None,
        );
        push(
            &mut b1,
            &mut offset,
            &mut bytes,
            2,
            mov_r8_rsi,
            FunctionFragmentControlProvenance::None,
        );
        push(
            &mut b1,
            &mut offset,
            &mut bytes,
            3,
            mov_r9_rdx,
            FunctionFragmentControlProvenance::None,
        );
        if use_r11 {
            push(
                &mut b1,
                &mut offset,
                &mut bytes,
                4,
                mov_r10_r11,
                FunctionFragmentControlProvenance::None,
            );
        }
        push(
            &mut b1,
            &mut offset,
            &mut bytes,
            5,
            call_rel32,
            FunctionFragmentControlProvenance::InternalCall {
                owner: CallSiteOwner::Operation(OperationId::new(1).unwrap()),
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
        );
        push(
            &mut b1,
            &mut offset,
            &mut bytes,
            6,
            test_rax,
            FunctionFragmentControlProvenance::None,
        );
        let br = make_cond_branch(7, offset, 1, 1, 2);
        bytes.extend_from_slice(&br.bytes);
        offset += br.bytes.len() as u64;
        b1.push(br);
        let b1_len = offset - b1_start;

        let b2_start = offset;
        let mut b2 = Vec::new();
        push(
            &mut b2,
            &mut offset,
            &mut bytes,
            8,
            ret,
            FunctionFragmentControlProvenance::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
        );
        let b2_len = offset - b2_start;

        FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: offset,
            bytes,
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: b0_start,
                    byte_count: b0_len,
                    instructions: b0,
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: b1_start,
                    byte_count: b1_len,
                    instructions: b1,
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: b2_start,
                    byte_count: b2_len,
                    instructions: b2,
                },
            ],
        }
    };

    // Case 1: Only `%rdi` is unused by explicit loop body instructions, and `%rdi` is live-in
    // to the loop header (bit 7). Promotion must refuse to clobber `%rdi`.
    let mut frag_blocked = build_loop_fragment(true);
    let successors = super::spill_reload::build_successors(&frag_blocked).unwrap();
    let escape = private_slot_facts(0x58, 8);
    let live_in = vec![0u32, 1u32 << 7, (1u32 << 0) | (1u32 << 2)];
    assert!(
        !super::spill_reload::promote_loop_invariant_reloads(
            &mut frag_blocked,
            &successors,
            &live_in,
            &escape,
        ),
        "must not promote into %rdi when %rdi is live-in to the loop header"
    );
    assert_eq!(frag_blocked.blocks[0].instructions.len(), 1);
    assert_eq!(
        frag_blocked.blocks[0].instructions[0].bytes.as_slice(),
        mov_edi_0
    );

    // Case 2: `%r10`/`%r11` are free while `%rdi` is live-in to the header. Promotion may use
    // `%r10` (never `%rdi`), keeping `mov $0, %edi` intact in block 0.
    let mut frag_ok = build_loop_fragment(false);
    let succs_ok = super::spill_reload::build_successors(&frag_ok).unwrap();
    let escape_ok = private_slot_facts(0x58, 8);
    assert!(
        super::spill_reload::promote_loop_invariant_reloads(
            &mut frag_ok,
            &succs_ok,
            &live_in,
            &escape_ok,
        ),
        "should still promote into a genuinely dead caller-saved register such as %r10"
    );
    assert_eq!(
        frag_ok.blocks[0].instructions[0].bytes.as_slice(),
        mov_edi_0
    );
    // Hoisted load must target `%r10` (`4c 8b 54 24 58`), never `%rdi` (`48 8b 7c 24 58`).
    assert_eq!(
        frag_ok.blocks[0].instructions[1].bytes.as_slice(),
        &[0x4c, 0x8b, 0x54, 0x24, 0x58]
    );

    // Case 3: `NormalizedForeignCall` without a direct call fixup (Linux `syscall` reads `%r10`;
    // table dispatch may read `%r10`/`%r11`) must keep all GPRs live.
    let syscall_row = make_row(
        9,
        0,
        vec![0x0f, 0x05],
        FunctionFragmentControlProvenance::NormalizedForeignCall {
            invocation_site: InvocationSite::Operation(OperationId::new(2).unwrap()),
            boundary: BoundaryMachineId::new(1).unwrap(),
            ordinal: 0,
        },
    );
    assert_eq!(
        super::x86_64_row_liveness_transfer(
            &syscall_row,
            super::DEFAULT_X86_RETURN_LIVE,
            None,
            false,
        ),
        (0, 0xffff),
        "NormalizedForeignCall without direct fixup (syscall/table dispatch) must keep r10/r11 live"
    );

    // Case 4 (IPRA x86-64): direct internal call liveness transfer must preserve
    // all GPRs when `ipra_enabled` is true (so caller-saved registers kept live
    // across a direct call by IPRA stay live in `live_in`/`live_out`), and
    // `optimize_function_fragment` with `preserve_unwritten_volatiles = true`
    // must not hoist loop-invariant stack reloads into unwritten caller-saved GPRs.
    let callee_machine = MachineId::new(42).unwrap();
    let internal_call_row = make_row(
        10,
        0,
        vec![0xe8, 0x00, 0x00, 0x00, 0x00],
        FunctionFragmentControlProvenance::InternalCall {
            owner: target_vocabulary::CallSiteOwner::Operation(OperationId::new(3).unwrap()),
            target: selected_instructions::SelectedCallTarget::Machine(callee_machine),
        },
    );
    let (keep_without_ipra, _) = super::x86_64_row_liveness_transfer(
        &internal_call_row,
        super::DEFAULT_X86_RETURN_LIVE,
        None,
        false,
    );
    let (keep_with_ipra, _) = super::x86_64_row_liveness_transfer(
        &internal_call_row,
        super::DEFAULT_X86_RETURN_LIVE,
        None,
        true,
    );
    assert_eq!(keep_without_ipra, 0);
    assert_eq!(
        keep_with_ipra, 0xffff,
        "direct internal call must preserve live-after GPRs when IPRA is enabled"
    );

    let mut ipra_callee_fragment = build_loop_fragment(false);
    let mut ipra_controls = crate::pgo_layout::ResolvedControls::unchanged_owned(
        machine_code::EncodedControlIndex::new(&[]).unwrap(),
    );
    super::optimize_function_fragment(
        &mut ipra_callee_fragment,
        &mut [],
        Architecture::X86_64,
        Some(super::PlacementContext {
            controls: &mut ipra_controls,
            contracts: None,
            value_ranges: None,
            next_machine: None,
            preserve_unwritten_volatiles: true,
            ipra_enabled: true,
        }),
        None,
    )
    .unwrap();
    assert_eq!(
        ipra_callee_fragment.blocks[0].instructions.len(),
        1,
        "x86-64 IPRA callee must not hoist loop reloads into unwritten caller-saved GPRs"
    );
}

#[test]
fn x86_64_backward_liveness_preserves_win64_rsi_and_rdi_restores() {
    // Win64 treats `%rsi` (bit 6) and `%rdi` (bit 7) as callee-saved non-volatile
    // GPRs. Both `compute_x86_64_live_in_out_into` exit masks and
    // `x86_64_call_arg_live_mask` must include bits 6 and 7 so dead-write
    // elimination never drops a Win64 non-volatile restore before a call or exit.
    let mov_r12_rsi = [0x4c, 0x89, 0xe6]; // mov %r12, %rsi
    let mov_r13_rdi = [0x4c, 0x89, 0xef]; // mov %r13, %rdi
    let mov_r12_rcx = [0x4c, 0x89, 0xe1]; // mov %r12, %rcx (volatile on both ABIs)

    let mut rows = vec![
        make_row(
            0,
            0,
            mov_r12_rsi.to_vec(),
            FunctionFragmentControlProvenance::None,
        ),
        make_row(
            1,
            3,
            mov_r13_rdi.to_vec(),
            FunctionFragmentControlProvenance::None,
        ),
        make_row(
            2,
            6,
            mov_r12_rcx.to_vec(),
            FunctionFragmentControlProvenance::None,
        ),
    ];
    let live_mask = super::X86_64_CALLEE_SAVED_UNION_AND_RSP;
    assert_ne!(live_mask & (1u32 << 6), 0);
    assert_ne!(live_mask & (1u32 << 7), 0);
    assert_eq!(live_mask & (1u32 << 1), 0);

    super::x86::peephole::optimize_with_branch(&mut rows, true, live_mask as u16, None);
    assert_eq!(
        rows[0].bytes.as_slice(),
        mov_r12_rsi,
        "must preserve Win64 callee-saved %rsi restore"
    );
    assert_eq!(
        rows[1].bytes.as_slice(),
        mov_r13_rdi,
        "must preserve Win64 callee-saved %rdi restore"
    );
    assert!(
        rows[2].bytes.is_empty(),
        "volatile %rcx write should still be eliminated"
    );

    let exit_controls = [
        FunctionFragmentControlProvenance::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
        FunctionFragmentControlProvenance::Crash {
            psi_edge: EdgeId::new(2).unwrap(),
            cause: terminal_psi::CrashCause::Trap,
        },
    ];
    for control in exit_controls {
        let fragment = FunctionFragment {
            machine: MachineId::new(901).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 9,
            bytes: [mov_r12_rsi, mov_r13_rdi, mov_r12_rcx].concat(),
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 9,
                    instructions: vec![
                        make_row(
                            0,
                            0,
                            mov_r12_rsi.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        make_row(
                            1,
                            3,
                            mov_r13_rdi.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        make_row(
                            2,
                            6,
                            mov_r12_rcx.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 9,
                    byte_count: 0,
                    instructions: vec![make_row(3, 9, Vec::new(), control)],
                },
            ],
        };
        let mut scratch = super::LivenessScratch::default();
        let mut row_transfers = Vec::new();
        super::compute_x86_64_live_in_out_into(
            &fragment,
            None,
            super::DEFAULT_X86_RETURN_LIVE,
            false,
            &mut scratch,
            &mut row_transfers,
        );
        assert_ne!(
            scratch.blocks[1].exit_live & (1u32 << 6),
            0,
            "exit_live must keep Win64 callee-saved %rsi live"
        );
        assert_ne!(
            scratch.blocks[1].exit_live & (1u32 << 7),
            0,
            "exit_live must keep Win64 callee-saved %rdi live"
        );
        assert_ne!(
            scratch.blocks[0].live_out & (1u32 << 6),
            0,
            "predecessor live_out must keep Win64 callee-saved %rsi live"
        );
        assert_ne!(
            scratch.blocks[0].live_out & (1u32 << 7),
            0,
            "predecessor live_out must keep Win64 callee-saved %rdi live"
        );
    }
}

#[test]
fn post_alloc_opt_resolves_and_replays_selected_microarch_profile() {
    use selected_instruction_analyses::simd_cost::MicroarchModel;
    use selected_instructions::SelectedProgramContracts;
    use target::{Architecture, MicroarchProfile};

    let skylake_contracts =
        SelectedProgramContracts::default().with_microarch_profile(MicroarchProfile::X86_64Skylake);
    let alder_lake_contracts = SelectedProgramContracts::default()
        .with_microarch_profile(MicroarchProfile::X86_64AlderLakeP);
    let neoverse_n2_contracts = SelectedProgramContracts::default()
        .with_microarch_profile(MicroarchProfile::Arm64NeoverseN2);

    assert_eq!(
        super::resolve_microarch_model(Architecture::X86_64, Some(&skylake_contracts)),
        &MicroarchModel::X86_64_SKYLAKE
    );
    assert_eq!(
        super::resolve_microarch_model(Architecture::X86_64, Some(&alder_lake_contracts)),
        &MicroarchModel::X86_64_ALDER_LAKE_P
    );
    assert_eq!(
        super::resolve_microarch_model(Architecture::Aarch64, Some(&neoverse_n2_contracts)),
        &MicroarchModel::ARM64_NEOVERSE_N2
    );
    // Incompatible profile falls back safely to the architecture default.
    assert_eq!(
        super::resolve_microarch_model(Architecture::X86_64, Some(&neoverse_n2_contracts)),
        &MicroarchModel::X86_64_ZEN4
    );

    // Scheduling and replay with explicit Skylake profile are deterministic and match identically.
    // Two independent `lea`s (P1|P5 on Skylake) and two independent `shl`s (P0|P6 on Skylake):
    let lea_r8_r9 = [0x4d, 0x8d, 0x04, 0x49]; // lea (%r9, %r9, 2), %r8
    let lea_r10_r11 = [0x4d, 0x8d, 0x14, 0x5b]; // lea (%r11, %r11, 2), %r10
    let shl_rcx_1 = [0x48, 0xd1, 0xe1]; // shl $1, %rcx
    let shl_rdx_1 = [0x48, 0xd1, 0xe2]; // shl $1, %rdx
    let original =
        make_x86_single_block_fragment(&[&lea_r8_r9, &lea_r10_r11, &shl_rcx_1, &shl_rdx_1]);
    let mut optimized = original.clone();
    let controls = machine_code::EncodedControlIndex::new(&[]).unwrap();
    let mut resolved = crate::pgo_layout::ResolvedControls::unchanged(&controls);
    optimize_function_fragment(
        &mut optimized,
        &mut [],
        Architecture::X86_64,
        Some(super::PlacementContext {
            controls: &mut resolved,
            contracts: Some(&skylake_contracts),
            value_ranges: None,
            next_machine: None,
            preserve_unwritten_volatiles: false,
            ipra_enabled: false,
        }),
        None,
    )
    .unwrap();
    let mut replay_resolved = crate::pgo_layout::ResolvedControls::unchanged(&controls);
    let replayed = replay_optimized_source(
        &original,
        Architecture::X86_64,
        Some(super::PlacementContext {
            controls: &mut replay_resolved,
            contracts: Some(&skylake_contracts),
            value_ranges: None,
            next_machine: None,
            preserve_unwritten_volatiles: false,
            ipra_enabled: false,
        }),
        None,
    )
    .unwrap();
    assert_eq!(optimized.bytes, replayed.bytes);
}
