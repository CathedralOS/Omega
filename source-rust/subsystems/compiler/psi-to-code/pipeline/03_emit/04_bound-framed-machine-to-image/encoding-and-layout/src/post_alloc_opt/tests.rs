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

pub(super) fn make_row(
    instruction_id: u32,
    offset: u64,
    bytes: Vec<u8>,
    control: FunctionFragmentControlProvenance,
) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(instruction_id),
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

pub(super) fn make_x86_single_block_fragment(instructions_bytes: &[&[u8]]) -> FunctionFragment {
    let mut builder = FragmentBuilder::new(1);
    builder.block(0, |block| {
        block.insns(instructions_bytes);
    });
    builder.finish()
}

pub(super) struct FragmentBuilder {
    machine: MachineId,
    bytes: Vec<u8>,
    blocks: Vec<FunctionFragmentBlockSpan>,
    next_instruction_id: u32,
}

pub(super) struct BlockRowBuilder<'builder> {
    block_id: SelectedBlockId,
    bytes: &'builder mut Vec<u8>,
    instructions: Vec<FunctionFragmentInstructionSpan>,
    next_instruction_id: &'builder mut u32,
}

impl FragmentBuilder {
    pub(super) fn new(machine_raw: u64) -> Self {
        Self {
            machine: MachineId::new(machine_raw).unwrap(),
            bytes: Vec::new(),
            blocks: Vec::new(),
            next_instruction_id: 0,
        }
    }

    pub(super) fn block(
        &mut self,
        block_raw: u32,
        populate: impl FnOnce(&mut BlockRowBuilder<'_>),
    ) -> &mut Self {
        let block_id = SelectedBlockId(block_raw);
        let block_start = self.bytes.len() as u64;
        let mut row_builder = BlockRowBuilder {
            block_id,
            bytes: &mut self.bytes,
            instructions: Vec::new(),
            next_instruction_id: &mut self.next_instruction_id,
        };
        populate(&mut row_builder);
        let instructions = row_builder.instructions;
        let byte_count = self.bytes.len() as u64 - block_start;
        self.blocks.push(FunctionFragmentBlockSpan {
            block: block_id,
            offset: block_start,
            byte_count,
            instructions,
        });
        self
    }

    pub(super) fn finish(self) -> FunctionFragment {
        let byte_count = self.bytes.len() as u64;
        FunctionFragment {
            machine: self.machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            byte_count,
            bytes: self.bytes,
            blocks: self.blocks,
        }
    }
}

impl BlockRowBuilder<'_> {
    pub(super) fn push_raw(
        &mut self,
        bytes: &[u8],
        family: MachineAlternativeFamily,
        control: FunctionFragmentControlProvenance,
    ) -> &mut FunctionFragmentInstructionSpan {
        let offset = self.bytes.len() as u64;
        let instruction_id = *self.next_instruction_id;
        *self.next_instruction_id += 1;
        self.bytes.extend_from_slice(bytes);
        let mut row = make_row(instruction_id, offset, bytes.to_vec(), control);
        row.alternative.family = family;
        self.instructions.push(row);
        self.instructions.last_mut().unwrap()
    }

    pub(super) fn insn(&mut self, bytes: &[u8]) -> &mut FunctionFragmentInstructionSpan {
        self.push_raw(
            bytes,
            MachineAlternativeFamily::Load64,
            FunctionFragmentControlProvenance::None,
        )
    }

    pub(super) fn insns(&mut self, rows: &[&[u8]]) -> &mut Self {
        for &bytes in rows {
            self.insn(bytes);
        }
        self
    }

    pub(super) fn family(
        &mut self,
        bytes: &[u8],
        family: MachineAlternativeFamily,
    ) -> &mut FunctionFragmentInstructionSpan {
        self.push_raw(bytes, family, FunctionFragmentControlProvenance::None)
    }

    pub(super) fn control(
        &mut self,
        bytes: &[u8],
        control: FunctionFragmentControlProvenance,
    ) -> &mut FunctionFragmentInstructionSpan {
        self.push_raw(bytes, MachineAlternativeFamily::Load64, control)
    }

    pub(super) fn internal_call(
        &mut self,
        bytes: &[u8],
        callee_machine: u64,
        operation_raw: u64,
    ) -> &mut FunctionFragmentInstructionSpan {
        self.control(
            bytes,
            FunctionFragmentControlProvenance::InternalCall {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(callee_machine).unwrap(),
                ),
                owner: target_vocabulary::CallSiteOwner::Operation(
                    semantic_vocabulary::OperationId::new(operation_raw).unwrap(),
                ),
            },
        )
    }

    pub(super) fn ret(
        &mut self,
        bytes: &[u8],
        edge_raw: u64,
    ) -> &mut FunctionFragmentInstructionSpan {
        self.control(
            bytes,
            FunctionFragmentControlProvenance::Return {
                psi_return_edge: EdgeId::new(edge_raw).unwrap(),
            },
        )
    }

    pub(super) fn cond_branch(
        &mut self,
        bytes: &[u8],
        predicate: machine_code::FunctionFragmentConditionalBranchPredicate,
        taken_block: u32,
        fallthrough_block: u32,
    ) -> &mut FunctionFragmentInstructionSpan {
        let source_block = self.block_id;
        let row = self.insn(bytes);
        row.branch = Some(std::sync::Arc::new(
            machine_code::FunctionFragmentBranchEvidence::Conditional(
                machine_code::FunctionFragmentConditionalBranchEvidence {
                    predicate,
                    source_block,
                    when_taken_edge: None,
                    when_taken_block: SelectedBlockId(taken_block),
                    when_taken_offset: 0,
                    when_fallthrough_edge: None,
                    when_fallthrough_block: SelectedBlockId(fallthrough_block),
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
            ),
        ));
        row
    }
}

pub(super) fn cond_branch_row(
    instruction_id: u32,
    offset: u64,
    bytes: &[u8],
    predicate: machine_code::FunctionFragmentConditionalBranchPredicate,
    source_block: u32,
    taken_block: u32,
    fallthrough_block: u32,
) -> FunctionFragmentInstructionSpan {
    let mut row = make_row(
        instruction_id,
        offset,
        bytes.to_vec(),
        FunctionFragmentControlProvenance::None,
    );
    row.branch = Some(std::sync::Arc::new(
        machine_code::FunctionFragmentBranchEvidence::Conditional(
            machine_code::FunctionFragmentConditionalBranchEvidence {
                predicate,
                source_block: SelectedBlockId(source_block),
                when_taken_edge: None,
                when_taken_block: SelectedBlockId(taken_block),
                when_taken_offset: 0,
                when_fallthrough_edge: None,
                when_fallthrough_block: SelectedBlockId(fallthrough_block),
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
        ),
    ));
    row
}

pub(super) fn opt_x86(fragment: &mut FunctionFragment) {
    optimize_function_fragment(fragment, &mut [], Architecture::X86_64, None, None).unwrap();
}

pub(super) fn opt_aarch64(fragment: &mut FunctionFragment) {
    optimize_function_fragment(fragment, &mut [], Architecture::Aarch64, None, None).unwrap();
}

pub(super) fn opt_with_frame(
    fragment: &mut FunctionFragment,
    architecture: Architecture,
    frame: Option<&machine_code::FunctionTargetFrameLayout>,
) {
    optimize_function_fragment(fragment, &mut [], architecture, None, frame).unwrap();
}

pub(super) fn replay_x86(fragment: &FunctionFragment) -> Vec<u8> {
    replay_optimized_source(fragment, Architecture::X86_64, None, None)
        .unwrap()
        .bytes
}

pub(super) fn opt_x86_rows(instructions: &[&[u8]]) -> FunctionFragment {
    let mut fragment = make_x86_single_block_fragment(instructions);
    opt_x86(&mut fragment);
    fragment
}

pub(super) fn opt_x86_rows_with_replay(instructions: &[&[u8]]) -> FunctionFragment {
    let original = make_x86_single_block_fragment(instructions);
    let mut optimized = original.clone();
    opt_x86(&mut optimized);
    assert_eq!(optimized.bytes, replay_x86(&original));
    optimized
}

#[track_caller]
pub(super) fn assert_x86_opt_eq(instructions: &[&[u8]], expected: &[u8]) {
    assert_eq!(opt_x86_rows(instructions).bytes, expected);
}

#[track_caller]
pub(super) fn assert_x86_opt_replay(instructions: &[&[u8]], expected: &[u8]) {
    assert_eq!(opt_x86_rows_with_replay(instructions).bytes, expected);
}

#[track_caller]
pub(super) fn assert_x86_unchanged(instructions: &[&[u8]]) {
    let expected = instructions.concat();
    assert_eq!(opt_x86_rows(instructions).bytes, expected);
}

pub(super) fn opt_x86_region_rows(
    instructions: &[&[u8]],
    flags_dead: bool,
    live_out: u16,
) -> Vec<Vec<u8>> {
    let mut fragment = make_x86_single_block_fragment(instructions);
    let rows = &mut fragment.blocks[0].instructions;
    super::x86::peephole::optimize_x86_64_region(rows, flags_dead, live_out);
    rows.iter().map(|row| row.bytes.to_vec()).collect()
}

pub(super) fn opt_x86_region_concat(
    instructions: &[&[u8]],
    flags_dead: bool,
    live_out: u16,
) -> Vec<u8> {
    opt_x86_region_rows(instructions, flags_dead, live_out).concat()
}

fn local_slot(
    id: selected_instructions::LocalStorageSlotId,
    offset: u64,
    size: u32,
) -> machine_code::LocalStorageFrameSlot {
    machine_code::LocalStorageFrameSlot {
        id,
        frame_offset_bytes: offset,
        size_bytes: size,
        alignment_bytes: 8,
    }
}

#[track_caller]
fn assert_aarch64_region_opt(words: &[u32], expected: &[Option<u32>]) {
    let mut slots: Vec<Option<u32>> = words.iter().copied().map(Some).collect();
    assert!(optimize_aarch64_region(&mut slots));
    assert_eq!(slots, expected);
}

#[track_caller]
fn assert_aarch64_region_unchanged(words: &[u32]) {
    let mut slots: Vec<Option<u32>> = words.iter().copied().map(Some).collect();
    assert!(!optimize_aarch64_region(&mut slots));
}

fn schedule_aarch64(words: &[u32]) -> Option<Vec<usize>> {
    let decoded: Vec<_> = words.iter().copied().map(decode_aarch64).collect();
    schedule_region(&decoded)
}

#[test]
fn pairs_adjacent_64bit_loads_and_stores_into_ldp_stp() {
    assert_aarch64_region_opt(
        &[ldr_x(0, 31, 16), ldr_x(1, 31, 24)],
        &[encode_ldp_stp(true, PairRegClass::X, 0, 1, 31, 16), None],
    );
    // Reversed offset order (`off+8` then `off`) still pairs with canonical `(rt_lo, rt_hi)`.
    assert_aarch64_region_opt(
        &[str_x(2, 10, 40), str_x(3, 10, 32)],
        &[encode_ldp_stp(false, PairRegClass::X, 3, 2, 10, 32), None],
    );
}

#[test]
fn pairs_adjacent_128bit_simd_loads_and_stores() {
    assert_aarch64_region_opt(
        &[ldr_q(0, 1, 0), ldr_q(1, 1, 16)],
        &[encode_ldp_stp(true, PairRegClass::Q, 0, 1, 1, 0), None],
    );
    assert_aarch64_region_opt(
        &[str_q(4, 2, 32), str_q(5, 2, 48)],
        &[encode_ldp_stp(false, PairRegClass::Q, 4, 5, 2, 32), None],
    );
}

#[test]
fn rejects_illegal_ldp_same_dest_and_clobbered_base_and_out_of_range() {
    // Same dest (CONSTRAINED UNPREDICTABLE), clobbered base, and offset 512 out of [-512, 504].
    for rejected in [
        [ldr_x(0, 31, 0), ldr_x(0, 31, 8)],
        [ldr_x(1, 1, 0), ldr_x(2, 1, 8)],
        [ldr_x(0, 31, 512), ldr_x(1, 31, 520)],
    ] {
        assert_aarch64_region_unchanged(&rejected);
    }
}

#[test]
fn aliasing_store_blocks_non_adjacent_ldp_pairing_but_disjoint_allows_it() {
    assert_aarch64_region_unchanged(&[ldr_x(0, 1, 0), str_x(9, 5, 0), ldr_x(2, 1, 8)]);
    assert_aarch64_region_opt(
        &[ldr_x(0, 1, 0), str_x(9, 1, 64), ldr_x(2, 1, 8)],
        &[
            encode_ldp_stp(true, PairRegClass::X, 0, 2, 1, 0),
            Some(str_x(9, 1, 64)),
            None,
        ],
    );
}

#[test]
fn folds_post_index_single_and_pair_loads_and_stores() {
    assert_aarch64_region_opt(
        &[ldr_x(0, 1, 0), add_imm(1, 1, 8)],
        &[
            encode_post_index_single(true, SingleRegClass::X, 0, 1, 8),
            None,
        ],
    );
    assert_aarch64_region_opt(
        &[str_q(2, 3, 0), sub_imm(3, 3, 16)],
        &[
            encode_post_index_single(false, SingleRegClass::Q, 2, 3, -16),
            None,
        ],
    );
    assert_aarch64_region_opt(
        &[ldr_x(0, 1, 0), ldr_x(2, 1, 8), add_imm(1, 1, 16)],
        &[
            encode_post_index_pair(true, PairRegClass::X, 0, 2, 1, 16),
            None,
            None,
        ],
    );
}

#[test]
fn rejects_illegal_post_index_base_eq_rt_sp_intervening_use_and_range() {
    assert_aarch64_region_unchanged(&[ldr_x(1, 1, 0), add_imm(1, 1, 8)]);
    assert_aarch64_region_unchanged(&[ldr_x(0, 31, 0), add_imm(31, 31, 16)]);
    assert_aarch64_region_unchanged(&[ldr_x(0, 1, 0), add_reg(4, 1, 5), add_imm(1, 1, 8)]);
    assert_aarch64_region_unchanged(&[ldr_x(0, 1, 0), add_imm(1, 1, 256)]);
}

#[test]
fn list_scheduler_hides_load_and_mul_latency_with_independent_ops() {
    assert_eq!(
        schedule_aarch64(&[
            ldr_x(0, 1, 0),
            add_reg(2, 0, 3),
            add_reg(4, 5, 6),
            add_reg(7, 8, 9),
        ]),
        Some(vec![0, 2, 3, 1])
    );
    assert_eq!(
        schedule_aarch64(&[mul_reg(0, 1, 2), add_reg(3, 0, 4), add_reg(5, 6, 7)]),
        Some(vec![0, 2, 1])
    );
}

#[test]
fn list_scheduler_respects_war_waw_nzcv_flags_and_memory_aliasing() {
    for unreorderable in [
        [subs_reg(4, 5, 6), csel_eq(7, 8, 9), subs_reg(10, 11, 12)],
        [ldr_x(0, 10, 0), add_reg(2, 0, 1), add_reg(1, 5, 6)],
        [str_x(0, 1, 0), ldr_x(2, 3, 0), add_reg(4, 2, 5)],
    ] {
        assert_eq!(schedule_aarch64(&unreorderable), None);
    }
}

#[test]
fn x86_64_list_scheduler_hides_load_latency_and_preserves_rflags() {
    let decoded: Vec<_> = [
        &[0x48, 0x8b, 0x07][..],
        &[0x48, 0x89, 0xc2],
        &[0x4d, 0x89, 0xc8],
    ]
    .into_iter()
    .map(decode_x86_64)
    .collect();
    assert_eq!(schedule_region(&decoded), Some(vec![0, 2, 1]));

    let flag_decoded: Vec<_> = [
        &[0x48, 0x01, 0xd8][..],
        &[0x48, 0x01, 0xd1],
        &[0x4d, 0x01, 0xc8],
    ]
    .into_iter()
    .map(decode_x86_64)
    .collect();
    assert_eq!(schedule_region(&flag_decoded), None);
}

#[test]
fn list_scheduler_serializes_barriers_including_preceding_zero_reg_ops() {
    use super::aarch64::decode::DecodedInsn;

    let load = decode_aarch64(ldr_x(0, 1, 0));
    let dep_add = decode_aarch64(add_reg(2, 0, 3));
    let indep_add = decode_aarch64(add_reg(4, 5, 6));
    assert_eq!(
        schedule_region(&[load, dep_add, indep_add]),
        Some(vec![0, 2, 1])
    );
    assert_eq!(
        schedule_region(&[load, DecodedInsn::BARRIER, indep_add]),
        None
    );
    assert_eq!(
        schedule_region(&[DecodedInsn::pure(0, 0, 1), DecodedInsn::BARRIER, load]),
        None
    );
}

#[test]
fn x86_64_optimize_function_fragment_pins_trailing_flag_setter_before_branch() {
    assert_x86_unchanged(&[
        &[0x48, 0x8b, 0x03],
        &[0x48, 0x89, 0xc1],
        &[0x48, 0x39, 0xf2],
        &[0x75, 0x00],
    ]);
}

#[test]
fn optimize_function_fragment_and_replay_preserve_prologue_epilogue_and_offsets() {
    let prologue = 0xd100_43ff_u32.to_le_bytes(); // sub sp, sp, #16
    let epilogue = 0x9100_43ff_u32.to_le_bytes(); // add sp, sp, #16
    let ret = 0xd65f_03c0_u32.to_le_bytes();
    let body = [
        ldr_x(0, 1, 0).to_le_bytes(),
        ldr_x(2, 1, 8).to_le_bytes(),
        add_reg(3, 0, 2).to_le_bytes(),
        add_reg(4, 5, 6).to_le_bytes(),
    ];

    let mut unframed_builder = FragmentBuilder::new(1);
    unframed_builder.block(0, |block| {
        for word in &body {
            block.insn(word);
        }
        block.ret(&ret, 1);
    });
    let unframed = unframed_builder.finish();

    let mut framed_bytes = prologue.to_vec();
    let mut framed_rows = Vec::new();
    for (row_index, word) in body.iter().enumerate() {
        let offset = framed_bytes.len() as u64;
        framed_bytes.extend_from_slice(word);
        framed_rows.push(make_row(
            row_index as u32,
            offset,
            word.to_vec(),
            FunctionFragmentControlProvenance::None,
        ));
    }
    let epilogue_offset = framed_bytes.len() as u64;
    framed_bytes.extend_from_slice(&epilogue);
    let ret_offset = framed_bytes.len() as u64;
    framed_bytes.extend_from_slice(&ret);
    framed_rows.push(make_row(
        4,
        ret_offset,
        ret.to_vec(),
        FunctionFragmentControlProvenance::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    ));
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

    assert_eq!(framed.byte_count, 24);
    assert_eq!(replayed.byte_count, 16);
    assert_eq!(epilogues[0].function_offset, 16);
    assert_eq!(&framed.bytes[..4], prologue.as_slice());
    assert_eq!(&framed.bytes[16..20], epilogue.as_slice());
    assert_eq!(&framed.bytes[20..24], ret.as_slice());
    let rows = &framed.blocks[0].instructions;
    assert_eq!(rows.len(), 5);
    assert_eq!(
        rows[0].bytes,
        encode_ldp_stp(true, PairRegClass::X, 0, 2, 1, 0)
            .unwrap()
            .to_le_bytes()
    );
    assert!(rows[1].bytes.is_empty());
    assert_eq!(rows[2].bytes, add_reg(3, 0, 2).to_le_bytes());
    assert_eq!(rows[3].bytes, add_reg(4, 5, 6).to_le_bytes());
    for (framed_row, replayed_row) in rows.iter().zip(&replayed.blocks[0].instructions) {
        assert_eq!(framed_row.instruction, replayed_row.instruction);
        assert_eq!(framed_row.bytes, replayed_row.bytes);
    }
}

#[test]
fn x86_64_optimize_function_fragment_preserves_foreign_call_stack_argument_contiguity() {
    use semantic_vocabulary::{BoundaryMachineId, InvocationSite, OperationId};

    let call_op = OperationId::new(8).unwrap();
    let mut builder = FragmentBuilder::new(1);
    builder.block(0, |block| {
        block.insn(&[0x4c, 0x8b, 0x03]); // mov r8, [rbx]
        block
            .insn(&[0x48, 0x8d, 0x44, 0x24, 0x20])
            .provenance
            .operations
            .push(call_op);
        block
            .insn(&[0x44, 0x89, 0x00])
            .provenance
            .operations
            .push(call_op);
        block.insn(&[0x41, 0xb9, 0x78, 0x56, 0x34, 0x12]);
        block
            .control(
                &[0xe8, 0x00, 0x00, 0x00, 0x00],
                FunctionFragmentControlProvenance::NormalizedForeignCall {
                    invocation_site: InvocationSite::Operation(call_op),
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    ordinal: 0,
                },
            )
            .provenance
            .operations
            .push(call_op);
    });
    let original = builder.finish();
    let mut fragment = original.clone();
    opt_x86(&mut fragment);

    let rows = &fragment.blocks[0].instructions;
    let lea_pos = rows
        .iter()
        .position(|row| row.instruction == SelectedInstructionId(1))
        .unwrap();
    let store_pos = rows
        .iter()
        .position(|row| row.instruction == SelectedInstructionId(2))
        .unwrap();
    assert_eq!(store_pos, lea_pos + 1);
    assert_eq!(
        rows[lea_pos].offset + rows[lea_pos].bytes.len() as u64,
        rows[store_pos].offset
    );
    assert_eq!(fragment.bytes, replay_x86(&original));
}

#[test]
fn x86_peephole_elides_redundant_test_and_folds_mov_zero_and_double_sete() {
    assert_x86_opt_replay(
        &[&[0x49, 0x83, 0xe4, 0x01], &[0x4d, 0x85, 0xe4]],
        &[0x49, 0x83, 0xe4, 0x01],
    );
    assert_x86_opt_eq(
        &[&[0xb8, 0, 0, 0, 0], &[0x48, 0x83, 0xc1, 0x01]],
        &[0x31, 0xc0, 0x48, 0x83, 0xc1, 0x01],
    );
    assert_x86_unchanged(&[&[0xb8, 0, 0, 0, 0]]);
    assert_x86_opt_eq(
        &[
            &[0x41, 0x0f, 0x94, 0xc0],
            &[0x45, 0x0f, 0xb6, 0xc0],
            &[0x4d, 0x85, 0xc0],
            &[0x41, 0x0f, 0x94, 0xc0],
            &[0x45, 0x0f, 0xb6, 0xc0],
            &[0x48, 0x83, 0xc0, 0x01],
        ],
        &[
            0x41, 0x0f, 0x95, 0xc0, 0x45, 0x0f, 0xb6, 0xc0, 0x48, 0x83, 0xc0, 0x01,
        ],
    );
}

#[test]
fn x86_64_spill_reload_elides_redundant_loads_and_forwards_stores() {
    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x10];
    let st_rcx: &[u8] = &[0x48, 0x89, 0x4c, 0x24, 0x10];
    let ld_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x10];
    let mov_rcx_rax: &[u8] = &[0x48, 0x89, 0xc8];
    let add_rcx: &[u8] = &[0x48, 0x83, 0xc1, 0x01];

    assert_x86_opt_replay(&[ld_rcx, ld_rcx], ld_rcx);
    assert_x86_opt_eq(&[st_rcx, ld_rcx], st_rcx);
    assert_x86_opt_eq(&[st_rcx, ld_rax], &[st_rcx, mov_rcx_rax].concat());
    assert_x86_unchanged(&[ld_rcx, add_rcx, ld_rcx]);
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
    opt_aarch64(&mut fragment);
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
        let fragment = opt_x86_rows(&[store, indexed, reload]);
        assert_eq!(fragment.blocks[0].instructions[2].bytes, *reload);
    }
    let store = str_x(0, 31, 32).to_le_bytes();
    let indexed = 0xf821_6be2_u32.to_le_bytes(); // str x2, [sp, x1]
    let reload = ldr_x(0, 31, 32).to_le_bytes();
    let mut fragment = make_x86_single_block_fragment(&[&store, &indexed, &reload]);
    opt_aarch64(&mut fragment);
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
        vec![local_slot(
            selected_instructions::LocalStorageSlotId::Spill {
                register: selected_instructions::VirtualRegisterId(0),
            },
            offset,
            size,
        )],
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
    opt_with_frame(&mut fragment, Architecture::X86_64, Some(&frame));
    assert_eq!(fragment.bytes, overwrite.as_slice());

    let partial = &[0x89, 0x54, 0x24, 0x20];
    let mut fragment = make_x86_single_block_fragment(&[store, partial]);
    opt_with_frame(&mut fragment, Architecture::X86_64, Some(&frame));
    assert_eq!(fragment.bytes.len(), store.len() + partial.len());

    let mut fragment = make_x86_single_block_fragment(&[store, &[], overwrite]);
    fragment.blocks[0].instructions[1].alternative.family = MachineAlternativeFamily::MemoryFence;
    opt_with_frame(&mut fragment, Architecture::X86_64, Some(&frame));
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
    opt_with_frame(&mut fragment, Architecture::Aarch64, Some(&frame));
    assert_eq!(fragment.bytes, last);
}

#[test]
fn x86_64_spill_reload_call_clobbers_caller_saved_and_preserves_callee_saved() {
    // `mov 0x10(%rsp), %rbx` (callee-saved), `mov 0x18(%rsp), %rcx` (caller-saved), `call rel32`
    let ld_rbx: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10];
    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x18];
    let call_bytes: &[u8] = &[0xe8, 0, 0, 0, 0];

    let build = |with_escape: bool| {
        let mut builder = FragmentBuilder::new(2);
        builder.block(0, |block| {
            if with_escape {
                block.family(
                    &[0x48, 0x8d, 0x7c, 0x24, 0x10],
                    MachineAlternativeFamily::FrameAddress,
                );
            }
            block.family(ld_rbx, MachineAlternativeFamily::Load64Frame);
            block.family(ld_rcx, MachineAlternativeFamily::Load64Frame);
            block.internal_call(call_bytes, 9, 1).alternative.family =
                MachineAlternativeFamily::CopyI64;
            block.family(ld_rbx, MachineAlternativeFamily::Load64Frame);
            block.family(ld_rcx, MachineAlternativeFamily::Load64Frame);
        });
        builder.finish()
    };

    // Without stack escape: callee-saved `%rbx` reload after call is deleted,
    // while caller-saved `%rcx` reload after call is kept.
    let mut no_escape = build(false);
    let mut frame = private_slot_frame(no_escape.machine, 16, 16);
    frame.contains_call = true;
    opt_with_frame(&mut no_escape, Architecture::X86_64, Some(&frame));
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
    use machine_code::FunctionFragmentConditionalBranchPredicate;

    let ld_rcx: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 0x10];
    let cmp5: &[u8] = &[0x48, 0x83, 0xf9, 0x05];
    let cmp7: &[u8] = &[0x48, 0x83, 0xf9, 0x07];
    let je_stub: &[u8] = &[0x74, 0x00];
    let ret: &[u8] = &[0xc3];

    let mut builder = FragmentBuilder::new(3);
    builder
        .block(0, |block| {
            block.insns(&[ld_rcx, cmp5]);
            block.cond_branch(
                je_stub,
                FunctionFragmentConditionalBranchPredicate::ZeroV1,
                2,
                1,
            );
        })
        .block(1, |block| {
            block.insns(&[ld_rcx, cmp7]);
            block.cond_branch(
                je_stub,
                FunctionFragmentConditionalBranchPredicate::ZeroV1,
                2,
                2,
            );
        })
        .block(2, |block| {
            block.ret(ret, 1);
        });
    let original = builder.finish();
    let mut fragment = original.clone();
    opt_x86(&mut fragment);
    assert!(fragment.blocks[1].instructions[0].bytes.is_empty());
    assert_eq!(fragment.blocks[0].instructions[0].bytes, ld_rcx);
    assert_eq!(fragment.bytes, replay_x86(&original));

    // The taken path stored RDI, while fallthrough stored RAX. Even
    // after eliminating the dead LEA the adjacent reload is required.
    let store_rdi = &[0x48, 0x89, 0x7c, 0x24, 0x10];
    let store_rax = &[0x48, 0x89, 0x44, 0x24, 0x10];
    let address = &[0x48, 0x8d, 0x44, 0x24, 0x10];
    let reload = &[0x48, 0x8b, 0x44, 0x24, 0x10];
    let mut join =
        make_x86_single_block_fragment(&[store_rdi, je_stub, store_rax, address, reload, ret]);
    join.blocks[0].instructions[1] = cond_branch_row(
        1,
        5,
        je_stub,
        FunctionFragmentConditionalBranchPredicate::ZeroV1,
        0,
        2,
        1,
    );
    split_last_block(&mut join, 2);
    split_last_block(&mut join, 2);
    opt_x86(&mut join);
    assert!(join.blocks[1].instructions[1].bytes.is_empty());
    assert_eq!(join.blocks[2].instructions[0].bytes, *reload);
}

#[test]
fn aarch64_spill_reload_elides_same_reg_and_forwards_cross_reg() {
    let ldr_x0 = 0xf940_0be0_u32.to_le_bytes();
    let ldr_x2 = 0xf940_0be2_u32.to_le_bytes();
    let mov_x2_x0 = 0xaa00_03e2_u32.to_le_bytes();

    let mut fragment = make_x86_single_block_fragment(&[&ldr_x0, &ldr_x0, &ldr_x2]);
    fragment.machine = MachineId::new(4).unwrap();

    let original = fragment.clone();
    opt_aarch64(&mut fragment);
    assert_eq!(fragment.blocks[0].instructions[0].bytes, ldr_x0);
    assert!(fragment.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(fragment.blocks[0].instructions[2].bytes, mov_x2_x0);
    assert_eq!(
        fragment.bytes,
        replay_optimized_source(&original, Architecture::Aarch64, None, None)
            .unwrap()
            .bytes
    );
}

#[test]
fn x86_peephole_rule_a_folds_lea_into_scalar_and_vex_mem_ops_with_edge_cases() {
    // 1. Two back-to-back `lea disp(%rdi), %rax; vmovups %ymm0, (%rax)` followed by `xor %eax, %eax`
    assert_x86_opt_replay(
        &[
            &[0x48, 0x8d, 0x47, 0x20],
            &[0xc5, 0xfc, 0x11, 0x00],
            &[0x48, 0x8d, 0x47, 0x40],
            &[0xc5, 0xfc, 0x11, 0x00],
            &[0x31, 0xc0],
        ],
        &[
            0xc5, 0xfc, 0x11, 0x47, 0x20, 0xc5, 0xfc, 0x11, 0x47, 0x40, 0x31, 0xc0,
        ],
    );

    // 2. 2-byte VEX -> 3-byte VEX promotion (`r9`), `r13` temp with SIB, and `r12` temp with `0x30(%rsp)`.
    // After LEA folding, the VEX-aware post-alloc scheduler hoists all three 7-cycle VEX loads
    // ahead of the three 0-cycle `xor` zero-idioms while preserving `vmovups -> vmovd` (WAW on xmm4)
    // and `vmovd -> xor %r12d` (WAR on r12).
    assert_x86_opt_eq(
        &[
            &[0x49, 0x8d, 0x81, 0xb0, 0x05, 0x00, 0x00],
            &[0xc5, 0xfc, 0x10, 0x20],
            &[0x31, 0xc0],
            &[0x4f, 0x8d, 0x2c, 0x60],
            &[0xc4, 0xc1, 0x79, 0x6e, 0x65, 0x00],
            &[0x45, 0x31, 0xed],
            &[0x4c, 0x8d, 0x64, 0x24, 0x30],
            &[0xc4, 0xc1, 0x7a, 0x7e, 0x04, 0x24],
            &[0x45, 0x31, 0xe4],
        ],
        &[
            0xc4, 0xc1, 0x7c, 0x10, 0xa1, 0xb0, 0x05, 0x00, 0x00, 0xc4, 0x81, 0x79, 0x6e, 0x24,
            0x60, 0xc5, 0xfa, 0x7e, 0x44, 0x24, 0x30, 0x31, 0xc0, 0x45, 0x31, 0xed, 0x45, 0x31,
            0xe4,
        ],
    );

    // 3. Scalar load overwriting `%tmp` itself folds even at end of region (`%r8` is dead).
    assert_x86_opt_eq(
        &[&[0x4c, 0x8d, 0x04, 0x38], &[0x4d, 0x8b, 0x00]],
        &[0x4c, 0x8b, 0x04, 0x38],
    );

    // 4-6. Negative: live `%rax`, RIP-relative `lea`, and store reading `%rax` as value stay unchanged.
    assert_x86_unchanged(&[&[0x48, 0x8d, 0x47, 0x20], &[0xc5, 0xfc, 0x11, 0x00]]);
    assert_x86_unchanged(&[
        &[0x48, 0x8d, 0x05, 0x10, 0x00, 0x00, 0x00],
        &[0x48, 0x8b, 0x00],
    ]);
    assert_x86_unchanged(&[
        &[0x48, 0x8d, 0x47, 0x20],
        &[0x48, 0x89, 0x00],
        &[0x31, 0xc0],
    ]);
}

#[test]
fn x86_peephole_rule_b_folds_vex_load_into_alu_and_chains_with_rule_a() {
    // 1. 3-instruction chain (Rule A + Rule B)
    assert_x86_opt_replay(
        &[
            &[0x49, 0x8d, 0x81, 0x30, 0x07, 0x00, 0x00],
            &[0xc5, 0xfc, 0x10, 0x20],
            &[0xc5, 0xf5, 0xf5, 0xe4],
            &[0x31, 0xc0],
        ],
        &[
            0xc4, 0xc1, 0x75, 0xf5, 0xa1, 0x30, 0x07, 0x00, 0x00, 0x31, 0xc0,
        ],
    );

    // 2. Commutative operand swap (`vpaddw`)
    assert_x86_opt_eq(
        &[&[0xc5, 0xfe, 0x6f, 0x17], &[0xc5, 0xed, 0xfd, 0xd3]],
        &[0xc5, 0xe5, 0xfd, 0x17],
    );

    // 3-5. Negatives: non-commutative `vpsubw`, 128-vs-256 width mismatch, live `%ymm4`.
    assert_x86_unchanged(&[&[0xc5, 0xfe, 0x6f, 0x17], &[0xc5, 0xed, 0xf9, 0xd3]]);
    assert_x86_unchanged(&[&[0xc5, 0xfa, 0x6f, 0x17], &[0xc5, 0xe5, 0xfd, 0xd2]]);
    assert_x86_unchanged(&[&[0xc5, 0xfc, 0x10, 0x27], &[0xc5, 0xf5, 0xf5, 0xec]]);
}

#[test]
fn x86_dword_forwarding_preserves_zero_extension_and_invalidates_overlaps() {
    let store: &[u8] = &[0x44, 0x89, 0x54, 0x24, 0xf0]; // [rsp-16] <- r10d
    let reload: &[u8] = &[0x8b, 0x44, 0x24, 0xf0];
    assert_x86_opt_eq(&[store, reload], &[store, &[0x44, 0x89, 0xd0]].concat());
    let self_reload = &[0x44, 0x8b, 0x54, 0x24, 0xf0];
    assert_x86_opt_eq(
        &[store, self_reload],
        &[store, &[0x45, 0x89, 0xd2]].concat(),
    );
    for conflict in [
        &[0x89, 0x4c, 0x24, 0xf2][..], // overlapping store
        &[0x49, 0x83, 0xc2, 1],        // r10 changed
    ] {
        assert_x86_unchanged(&[store, conflict, reload]);
    }
    for different in [
        &[0x48, 0x8b, 0x44, 0x24, 0xf0][..], // wider
        &[0x41, 0x8b, 0x44, 0x24, 0xf0],     // r12 base
        &[0x42, 0x8b, 0x44, 0x24, 0xf0],     // r12 index
    ] {
        assert_x86_unchanged(&[store, different]);
    }
}

#[test]
fn x86_scalar_load_folding_respects_dependencies_and_operand_order() {
    let optimize = |instructions: &[&[u8]], live| opt_x86_region_concat(instructions, false, live);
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
        &[0x4c, 0x89, 0xc8, 0x48, 0x29, 0xd0][..],
        &[0x4d, 0x89, 0xcb, 0x49, 0x01, 0xd3],
        &[0x4c, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0x90],
    ] {
        assert_eq!(optimize(&[load, pair], dead_temp), [load, pair].concat());
    }
    let copy: &[u8] = &[0x4c, 0x89, 0xc8];
    let reverse: &[u8] = &[0x49, 0x89, 0xc1];
    assert_eq!(optimize(&[copy, reverse], u16::MAX), copy);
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
    let reload: &[u8] = &[0x4c, 0x8b, 0x4c, 0x24, 0x18];
    let compare: &[u8] = &[0x49, 0x83, 0xf9, 0xff];
    let overwrite: &[u8] = &[0x45, 0x31, 0xc9];
    assert_x86_opt_replay(
        &[reload, compare, overwrite],
        &[0x48, 0x83, 0x7c, 0x24, 0x18, 0xff, 0x45, 0x31, 0xc9],
    );

    for (opcode, register_form, memory_form) in [(0x81, 0xf9, 0x7c), (0xf7, 0xc1, 0x44)] {
        assert_x86_opt_eq(
            &[
                &[0x47, 0x8b, 0x4c, 0x93, 0x20],
                &[0x41, opcode, register_form, 1, 2, 3, 4],
                overwrite,
            ],
            &[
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
                0xc9,
            ],
        );
    }

    for instructions in [
        &[reload, compare][..],
        &[reload, &[0x41, 0x83, 0xf9, 1], overwrite][..],
        // Keep `add $1, %r9`'s flags live via `setne %al` so dead pure-GPR
        // cleanup retains it while `%r9` stays dead after `add`.
        &[
            reload,
            &[0x49, 0x83, 0xc1, 1],
            &[0x0f, 0x95, 0xc0],
            overwrite,
        ][..],
    ] {
        assert_x86_unchanged(instructions);
    }
}

#[test]
fn x86_peephole_rule_c_folds_mov_mem_into_alu_and_cmp() {
    assert_x86_opt_replay(
        &[
            &[0x48, 0x8b, 0x4c, 0x24, 0x18],
            &[0x48, 0x39, 0xc8],
            &[0x31, 0xc9],
        ],
        &[0x48, 0x3b, 0x44, 0x24, 0x18, 0x31, 0xc9],
    );
    assert_x86_opt_eq(
        &[
            &[0x48, 0x8b, 0x4c, 0x24, 0x18],
            &[0x48, 0x39, 0xc1],
            &[0x31, 0xc9],
        ],
        &[0x48, 0x39, 0x44, 0x24, 0x18, 0x31, 0xc9],
    );
    assert_x86_opt_eq(
        &[
            &[0x48, 0x8b, 0x54, 0x24, 0x20],
            &[0x49, 0x29, 0xd2],
            &[0x31, 0xd2],
        ],
        &[0x4c, 0x2b, 0x54, 0x24, 0x20, 0x31, 0xd2],
    );
    assert_x86_unchanged(&[
        &[0x8b, 0x4c, 0x24, 0x18],
        &[0x48, 0x01, 0xc8],
        &[0x31, 0xc9],
    ]);
    assert_x86_unchanged(&[&[0x48, 0x8b, 0x4c, 0x24, 0x18], &[0x48, 0x39, 0xc8]]);
}

#[test]
fn x86_64_spill_reload_disjoint_spill_slot_survives_non_sp_stores_and_vex_ops_while_escaped_local_invalidates()
 {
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
            local_slot(spill_slot_id, 0x10, 8),
            local_slot(escaped_slot_id, 0x20, 8),
        ],
    );
    layout.stable_address_loans.push(escaped_slot_id);
    // The stable loan must override even an inconsistent grant.
    layout.set_allocated_facts(Box::new([true, true]), Box::new([]));

    let lea_escaped: &[u8] = &[0x48, 0x8d, 0x74, 0x24, 0x20];
    let load_spill_rbx: &[u8] = &[0x48, 0x8b, 0x5c, 0x24, 0x10];
    let load_escaped_r12: &[u8] = &[0x4c, 0x8b, 0x64, 0x24, 0x20];
    let store_non_sp: &[u8] = &[0x48, 0x89, 0x07];
    let vex_alu: &[u8] = &[0xc5, 0xf5, 0xf5, 0xe4];
    let vex_store_non_sp: &[u8] = &[0xc5, 0xfc, 0x11, 0x07];

    let mut builder = FragmentBuilder::new(1);
    builder.block(0, |block| {
        for &(bytes, family) in &[
            (lea_escaped, MachineAlternativeFamily::FrameAddress),
            (load_spill_rbx, MachineAlternativeFamily::Load64Frame),
            (load_escaped_r12, MachineAlternativeFamily::Load64Frame),
            (store_non_sp, MachineAlternativeFamily::Store64),
            (vex_alu, MachineAlternativeFamily::Load64Frame),
            (vex_store_non_sp, MachineAlternativeFamily::Load64Frame),
            (load_spill_rbx, MachineAlternativeFamily::Load64Frame),
            (load_escaped_r12, MachineAlternativeFamily::Load64Frame),
        ] {
            block.family(bytes, family);
        }
    });
    let original = builder.finish();
    let mut fragment = original.clone();
    opt_with_frame(&mut fragment, Architecture::X86_64, Some(&layout));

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
        replay_optimized_source(&original, Architecture::X86_64, None, Some(&layout))
            .unwrap()
            .bytes
    );
}

#[test]
fn x86_peephole_cfg_live_out_gprs_unlocks_rule_c_and_rule_a_before_conditional_branch() {
    use machine_code::FunctionFragmentConditionalBranchPredicate;

    let build_branch = |b0_insns: &[&[u8]], b1_insns: &[&[u8]], b2_insns: &[&[u8]], join: bool| {
        let mut builder = FragmentBuilder::new(1);
        builder.block(0, |block| {
            block.insns(b0_insns);
            block.cond_branch(
                &[0x0f, 0x82, 0, 0, 0, 0],
                FunctionFragmentConditionalBranchPredicate::ZeroV1,
                1,
                2,
            );
        });
        if join {
            builder
                .block(2, |block| {
                    block.insns(b2_insns);
                })
                .block(1, |block| {
                    block.insns(b1_insns);
                    block.ret(&[0xc3], 1);
                });
        } else {
            builder
                .block(1, |block| {
                    block.insns(b1_insns);
                    block.ret(&[0xc3], 1);
                })
                .block(2, |block| {
                    block.insns(b2_insns);
                    block.ret(&[0xc3], 1);
                });
        }
        builder.finish()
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

    // 1. Positive (Rule C): `%rax` overwritten in both successors.
    let mut positive_rule_c = build_cfg(
        &[&[0x48, 0x8b, 0x44, 0x24, 0x18], &[0x48, 0x39, 0xc1]],
        &[&[0x31, 0xc0]],
        &[&[0x48, 0x8b, 0x44, 0x24, 0x20]],
    );
    let positive_rule_c_orig = positive_rule_c.clone();
    opt_x86(&mut positive_rule_c);
    assert!(positive_rule_c.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        positive_rule_c.blocks[0].instructions[1].bytes,
        vec![0x48, 0x3b, 0x4c, 0x24, 0x18]
    );
    assert_eq!(positive_rule_c.bytes, replay_x86(&positive_rule_c_orig));

    // 2. Positive (Rule A): `%rax` dead in both successors.
    let mut positive_rule_a = build_cfg(
        &[&[0x48, 0x8d, 0x47, 0x20], &[0xc5, 0xfc, 0x11, 0x00]],
        &[&[0x31, 0xc0]],
        &[&[0x31, 0xc0]],
    );
    opt_x86(&mut positive_rule_a);
    assert!(positive_rule_a.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        positive_rule_a.blocks[0].instructions[1].bytes,
        vec![0xc5, 0xfc, 0x11, 0x47, 0x20]
    );

    // 3. Negative: `%rax` read in taken successor -> Block 0 must not fold.
    let mut negative = build_cfg(
        &[&[0x48, 0x8b, 0x44, 0x24, 0x18], &[0x48, 0x39, 0xc1]],
        &[&[0x48, 0x01, 0xc2]],
        &[&[0x48, 0x8b, 0x44, 0x24, 0x20]],
    );
    let block0_before: Vec<Vec<u8>> = negative.blocks[0]
        .instructions
        .iter()
        .map(|row| row.bytes.to_vec())
        .collect();
    opt_x86(&mut negative);
    let block0_after: Vec<Vec<u8>> = negative.blocks[0]
        .instructions
        .iter()
        .map(|row| row.bytes.to_vec())
        .collect();
    assert_eq!(
        block0_after, block0_before,
        "expected Rule C not to fold when %rax is live in taken successor"
    );
}

#[test]
fn x86_peephole_elides_dead_mov_r32_self_after_zero_extending_32bit_write() {
    assert_x86_opt_replay(&[&[0x0f, 0xb6, 0x07], &[0x89, 0xc0]], &[0x0f, 0xb6, 0x07]);
    assert_x86_opt_eq(
        &[&[0x45, 0x01, 0xc8], &[0x45, 0x89, 0xc0]],
        &[0x45, 0x01, 0xc8],
    );
    assert_x86_unchanged(&[&[0x48, 0x01, 0xc8], &[0x89, 0xc0]]);
    assert_x86_unchanged(&[&[0x48, 0x0f, 0xbe, 0x07], &[0x89, 0xc0]]);
}

#[test]
fn x86_peephole_elides_redundant_cmp_across_flag_preserving_insns() {
    let cabac = opt_x86_rows_with_replay(&[
        &[0x49, 0x83, 0xf9, 0x16],
        &[0x49, 0x0f, 0x43, 0xf8],
        &[0x4d, 0x8d, 0x41, 0x20],
        &[0x49, 0x83, 0xf9, 0x16],
        &[0x4d, 0x0f, 0x43, 0xc1],
        &[0x48, 0x8d, 0x6b, 0x04],
        &[0x49, 0x83, 0xf9, 0x16],
        &[0x48, 0x0f, 0x42, 0xdd],
    ]);
    assert_eq!(
        cabac.blocks[0].instructions[0].bytes,
        vec![0x49, 0x83, 0xf9, 0x16]
    );
    assert!(cabac.blocks[0].instructions[3].bytes.is_empty());
    assert!(cabac.blocks[0].instructions[6].bytes.is_empty());

    let modified = opt_x86_rows(&[
        &[0x49, 0x83, 0xf9, 0x16],
        &[0x49, 0x0f, 0x43, 0xf8],
        &[0x4d, 0x8d, 0x49, 0x20],
        &[0x49, 0x83, 0xf9, 0x16],
        &[0x4d, 0x0f, 0x43, 0xc1],
    ]);
    assert_eq!(
        modified.blocks[0].instructions[3].bytes,
        vec![0x49, 0x83, 0xf9, 0x16],
        "expected cmp to remain when operand register was modified"
    );

    let after_and = opt_x86_rows(&[
        &[0x49, 0x83, 0xe1, 0x01],
        &[0x48, 0x8d, 0x47, 0x08],
        &[0x4d, 0x85, 0xc9],
    ]);
    assert!(after_and.blocks[0].instructions[2].bytes.is_empty());
}

#[test]
fn x86_folds_same_width_loads_into_integer_multiply() {
    let fold = |load: &[u8], multiply: &[u8], live: u16| {
        let rows = opt_x86_region_rows(&[load, multiply], false, live);
        (rows[0].clone(), rows[1].clone())
    };
    let load = &[0x4c, 0x8b, 0x74, 0x24, 0x20];
    let multiply = &[0x4d, 0x0f, 0xaf, 0xee];
    assert_eq!(
        fold(load, multiply, 1 << 13),
        (Vec::new(), vec![0x4c, 0x0f, 0xaf, 0x6c, 0x24, 0x20])
    );
    assert_eq!(
        fold(load, &[0x4d, 0x6b, 0xf6, 0xed], 1 << 14),
        (Vec::new(), vec![0x4c, 0x6b, 0x74, 0x24, 0x20, 0xed])
    );
    assert_eq!(
        fold(&[0x43, 0x8b, 0x04, 0x88], &[0x69, 0xd0, 1, 2, 3, 4], 1 << 2),
        (Vec::new(), vec![0x43, 0x69, 0x14, 0x88, 1, 2, 3, 4])
    );
    for (instruction, live) in [
        (multiply.as_slice(), u16::MAX),
        (&[0x4d, 0x0f, 0xaf, 0xf6], 0),
        (&[0x45, 0x0f, 0xaf, 0xee], 0),
        (&[0x4d, 0x0f, 0xaf, 0xf5], 0),
    ] {
        assert_eq!(
            fold(load, instruction, live),
            (load.to_vec(), instruction.to_vec())
        );
    }
}

#[test]
fn x86_peephole_folds_mov_and_test_into_single_test() {
    let bit_test = opt_x86_rows_with_replay(&[
        &[0x4d, 0x89, 0xcd],
        &[0x49, 0x83, 0xe5, 0x01],
        &[0x4d, 0x85, 0xed],
        &[0x41, 0x0f, 0x45, 0xc0],
        &[0x45, 0x31, 0xed],
    ]);
    assert!(bit_test.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        bit_test.blocks[0].instructions[1].bytes,
        vec![0x41, 0xf6, 0xc1, 0x01]
    );
    assert!(bit_test.blocks[0].instructions[2].bytes.is_empty());

    let wide_imm = opt_x86_rows(&[
        &[0x48, 0x89, 0xf8],
        &[0x48, 0x81, 0xe0, 0x00, 0x01, 0x00, 0x00],
        &[0x48, 0x0f, 0x45, 0xca],
        &[0x31, 0xc0],
    ]);
    assert!(wide_imm.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        wide_imm.blocks[0].instructions[1].bytes,
        vec![0x48, 0xf7, 0xc7, 0x00, 0x01, 0x00, 0x00]
    );

    let live_dest = opt_x86_rows(&[
        &[0x4d, 0x89, 0xcd],
        &[0x49, 0x83, 0xe5, 0x01],
        &[0x4d, 0x85, 0xed],
        &[0x4c, 0x01, 0xe8],
    ]);
    assert_eq!(
        live_dest.blocks[0].instructions[0].bytes,
        vec![0x4d, 0x89, 0xcd]
    );
    assert_eq!(
        live_dest.blocks[0].instructions[1].bytes,
        vec![0x49, 0x83, 0xe5, 0x01]
    );
    assert!(live_dest.blocks[0].instructions[2].bytes.is_empty());
}

#[test]
fn x86_peephole_mov_zero_to_xor_sees_through_vex_and_vzeroupper_and_respects_live_flags() {
    let mut builder = FragmentBuilder::new(1);
    builder.block(0, |block| {
        block.insns(&[&[0xb8, 0x00, 0x00, 0x00, 0x00], &[0xc5, 0xf8, 0x77]]);
        block.ret(&[0xc3], 1).alternative.family = MachineAlternativeFamily::CopyI64;
    });
    let mut before_return = builder.finish();
    opt_x86(&mut before_return);
    assert_eq!(
        before_return.blocks[0].instructions[0].bytes,
        vec![0x31, 0xc0]
    );

    let before_add = opt_x86_rows(&[
        &[0xba, 0x00, 0x00, 0x00, 0x00],
        &[0xc5, 0xfd, 0xef, 0xc0],
        &[0x48, 0x83, 0xc1, 0x01],
    ]);
    assert_eq!(before_add.blocks[0].instructions[0].bytes, vec![0x31, 0xd2]);

    let live_flags = opt_x86_rows(&[
        &[0x49, 0x83, 0xf9, 0x16],
        &[0xb8, 0x00, 0x00, 0x00, 0x00],
        &[0x48, 0x0f, 0x42, 0xdd],
    ]);
    assert!(
        live_flags.blocks[0]
            .instructions
            .iter()
            .any(|row| row.bytes == vec![0xb8, 0x00, 0x00, 0x00, 0x00]),
        "expected mov $0 to stay when RFLAGS is live for cmovb"
    );
    assert!(
        live_flags.blocks[0]
            .instructions
            .iter()
            .all(|row| row.bytes != vec![0x31, 0xc0]),
        "mov $0 must not be rewritten to xor when RFLAGS is live for cmovb"
    );
}

#[test]
fn x86_peephole_elides_duplicate_mov_imm_dead_writes_and_folds_gpr_copies() {
    let dup = opt_x86_rows_with_replay(&[
        &[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00],
        &[0x4c, 0x89, 0x0f],
        &[0x4d, 0x85, 0xc0],
        &[0x41, 0xb9, 0x04, 0x00, 0x00, 0x00],
        &[0x4c, 0x0f, 0x45, 0xc8],
    ]);
    assert_eq!(
        dup.blocks[0].instructions[0].bytes,
        vec![0x41, 0xb9, 0x04, 0x00, 0x00, 0x00]
    );
    assert!(dup.blocks[0].instructions[3].bytes.is_empty());

    let dead = opt_x86_rows(&[
        &[0xb8, 0x07, 0x00, 0x00, 0x00],
        &[0xb8, 0x09, 0x00, 0x00, 0x00],
    ]);
    assert!(dead.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        dead.blocks[0].instructions[1].bytes,
        vec![0xb8, 0x09, 0x00, 0x00, 0x00]
    );

    let store_copy = opt_x86_rows(&[
        &[0x48, 0x89, 0xf8],
        &[0x48, 0x89, 0x44, 0x24, 0x10],
        &[0x31, 0xc0],
    ]);
    assert!(store_copy.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        store_copy.blocks[0].instructions[1].bytes,
        vec![0x48, 0x89, 0x7c, 0x24, 0x10]
    );

    let alu_copy = opt_x86_rows(&[
        &[0x4c, 0x89, 0xc8],
        &[0x48, 0x01, 0xc1],
        &[0xb8, 0x01, 0x00, 0x00, 0x00],
    ]);
    assert!(alu_copy.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        alu_copy.blocks[0].instructions[1].bytes,
        vec![0x4c, 0x01, 0xc9]
    );

    assert_x86_unchanged(&[&[0x4c, 0x89, 0xc8], &[0x48, 0x01, 0xc1]]);
}

#[test]
fn x86_peephole_folds_mov_plus_alu_into_three_address_lea_when_flags_dead() {
    let shl1 = opt_x86_rows_with_replay(&[
        &[0x48, 0x89, 0xf8],
        &[0x48, 0xc1, 0xe0, 0x01],
        &[0x31, 0xc9],
    ]);
    assert!(shl1.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        shl1.blocks[0].instructions[1].bytes,
        vec![0x48, 0x8d, 0x04, 0x3f]
    );

    for (sequence, expected_lea) in [
        (
            [
                &[0x4d, 0x89, 0xe1][..],
                &[0x49, 0xc1, 0xe1, 0x02],
                &[0x31, 0xc9],
            ],
            &[0x4e, 0x8d, 0x0c, 0xa5, 0x00, 0x00, 0x00, 0x00][..],
        ),
        (
            [&[0x49, 0x89, 0xe8], &[0x4d, 0x01, 0xe8], &[0x31, 0xc9]],
            &[0x4e, 0x8d, 0x44, 0x2d, 0x00],
        ),
        (
            [
                &[0x48, 0x89, 0xe0],
                &[0x48, 0x83, 0xe8, 0x10],
                &[0x31, 0xc9],
            ],
            &[0x48, 0x8d, 0x44, 0x24, 0xf0],
        ),
    ] {
        let optimized = opt_x86_rows(&sequence);
        assert!(optimized.blocks[0].instructions[0].bytes.is_empty());
        assert_eq!(optimized.blocks[0].instructions[1].bytes, expected_lea);
    }

    assert_x86_opt_eq(
        &[
            &[0x48, 0x89, 0xf8],
            &[0x48, 0x83, 0xc0, 0x20],
            &[0xc5, 0xfc, 0x10, 0x00],
            &[0x31, 0xc0],
        ],
        &[0xc5, 0xfc, 0x10, 0x47, 0x20, 0x31, 0xc0],
    );
    assert_x86_unchanged(&[&[0x48, 0x89, 0xf8], &[0x48, 0x83, 0xc0, 0x20]]);
}

#[test]
fn x86_peephole_folds_mov_into_mem_addressing_and_preserves_self_test() {
    let vex_base = opt_x86_rows_with_replay(&[
        &[0x4c, 0x89, 0xc8],
        &[0xc5, 0xfc, 0x10, 0x40, 0x20],
        &[0x31, 0xc0],
    ]);
    assert!(vex_base.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        vex_base.blocks[0].instructions[1].bytes,
        vec![0xc4, 0xc1, 0x7c, 0x10, 0x41, 0x20]
    );

    assert_x86_opt_eq(
        &[&[0x48, 0x89, 0xe8], &[0x48, 0x8b, 0x00]],
        &[0x48, 0x8b, 0x45, 0x00],
    );

    let self_test: &[&[u8]] = &[
        &[0x48, 0x8b, 0x4c, 0x24, 0x18],
        &[0x48, 0x85, 0xc9],
        &[0x31, 0xc9],
    ];
    assert_x86_opt_replay(self_test, &self_test.concat());

    assert_x86_unchanged(&[&[0x48, 0x89, 0xf8], &[0x48, 0x03, 0x00], &[0x31, 0xc0]]);
    assert_x86_unchanged(&[
        &[0x48, 0x89, 0xe0],
        &[0x48, 0x8b, 0x0c, 0x47],
        &[0x31, 0xc0],
    ]);
}

#[test]
fn x86_peephole_elides_dead_rsp_loads_and_folds_vex_load_across_vpack_vperm() {
    let dead_rsp = opt_x86_rows_with_replay(&[
        &[0x48, 0x8b, 0x44, 0x24, 0x48],
        &[0x48, 0x8b, 0x44, 0x24, 0x50],
    ]);
    assert!(dead_rsp.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        dead_rsp.blocks[0].instructions[1].bytes,
        vec![0x48, 0x8b, 0x44, 0x24, 0x50]
    );

    assert_x86_unchanged(&[&[0x48, 0x8b, 0x47, 0x48], &[0x48, 0x8b, 0x47, 0x50]]);

    let vex_fold = opt_x86_rows(&[
        &[0xc4, 0x41, 0x7c, 0x10, 0x79, 0x20],
        &[0xc4, 0x41, 0x35, 0xf5, 0xcf],
        &[0xc5, 0xf5, 0x6b, 0xc2],
        &[0xc4, 0x41, 0x7c, 0x10, 0x79, 0x40],
    ]);
    assert!(vex_fold.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        vex_fold.blocks[0].instructions[1].bytes,
        vec![0xc4, 0x41, 0x35, 0xf5, 0x49, 0x20]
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
    use selected_instruction_analyses::simd_cost::SimdProfile;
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
        &SimdProfile::X86_64_SKYLAKE
    );
    assert_eq!(
        super::resolve_microarch_model(Architecture::X86_64, Some(&alder_lake_contracts)),
        &SimdProfile::X86_64_ALDER_LAKE_P
    );
    assert_eq!(
        super::resolve_microarch_model(Architecture::Aarch64, Some(&neoverse_n2_contracts)),
        &SimdProfile::ARM64_NEOVERSE_N2
    );
    // Incompatible profile falls back safely to the architecture default.
    assert_eq!(
        super::resolve_microarch_model(Architecture::X86_64, Some(&neoverse_n2_contracts)),
        &SimdProfile::X86_64_ZEN4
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

#[test]
fn cfg_dead_stack_store_elimination_and_write_once_slot_dedup() {
    use machine_code::FunctionFragmentConditionalBranchPredicate;

    let store_slot0_rax: &[u8] = &[0x48, 0x89, 0x44, 0x24, 0x10]; // movq %rax, 0x10(%rsp)
    let store_slot0_rdx: &[u8] = &[0x48, 0x89, 0x54, 0x24, 0x10]; // movq %rdx, 0x10(%rsp)
    let store_slot1_rax: &[u8] = &[0x48, 0x89, 0x44, 0x24, 0x18]; // movq %rax, 0x18(%rsp)
    let load_slot0_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x10]; // movq 0x10(%rsp), %rax
    let load_slot1_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x18]; // movq 0x18(%rsp), %rax
    let test_rax: &[u8] = &[0x48, 0x85, 0xc0]; // testq %rax, %rax
    let jz_rel8: &[u8] = &[0x74, 0x00];
    let ret_bytes: &[u8] = &[0xc3];

    // 1. Entry store to non-escaping slot 0x10 is unread on early exit (B1) and
    // overwritten before read on fallthrough (B2) -> entry store eliminated,
    // while B2's store + live `%rax` return reload remain intact.
    let build_cfg = || {
        let mut builder = FragmentBuilder::new(7);
        builder.block(0, |block| {
            block.family(store_slot0_rax, MachineAlternativeFamily::Store64);
            block.insn(test_rax);
            block.cond_branch(
                jz_rel8,
                FunctionFragmentConditionalBranchPredicate::ZeroV1,
                1,
                2,
            );
        });
        builder.block(1, |block| {
            block.ret(ret_bytes, 1);
        });
        builder.block(2, |block| {
            block.family(store_slot0_rdx, MachineAlternativeFamily::Store64);
            block.internal_call(&[0xe8, 0, 0, 0, 0], 9, 1);
            block.family(load_slot0_rax, MachineAlternativeFamily::Load64Frame);
            block.ret(ret_bytes, 2);
        });
        builder.finish()
    };

    let mut private_frag = build_cfg();
    let frame = private_slot_frame(private_frag.machine, 16, 16);
    opt_with_frame(&mut private_frag, Architecture::X86_64, Some(&frame));
    assert!(private_frag.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        private_frag.blocks[2].instructions[0].bytes.as_slice(),
        store_slot0_rdx
    );
    assert_eq!(
        private_frag.blocks[2].instructions[2].bytes.as_slice(),
        load_slot0_rax
    );

    // Negative: without escape proof (frame = None), entry store must stay.
    let mut escaping_frag = build_cfg();
    opt_x86(&mut escaping_frag);
    assert_eq!(
        escaping_frag.blocks[0].instructions[0].bytes.as_slice(),
        store_slot0_rax
    );

    // 2. Write-once duplicate non-escaping 8-byte slots (`0x10` and `0x18` both
    // storing `%rax` in B0): redirect B0's live `%rax` reload of `0x18` to `0x10`
    // and eliminate the now-dead duplicate store to `0x18`.
    let mut dedup_builder = FragmentBuilder::new(8);
    dedup_builder.block(0, |block| {
        block.family(store_slot0_rax, MachineAlternativeFamily::Store64);
        block.family(store_slot1_rax, MachineAlternativeFamily::Store64);
        block.internal_call(&[0xe8, 0, 0, 0, 0], 9, 2);
        block.family(load_slot1_rax, MachineAlternativeFamily::Load64Frame);
        block.ret(ret_bytes, 3);
    });
    let mut dedup_frag = dedup_builder.finish();
    let dedup_frame = private_slot_frame(dedup_frag.machine, 16, 16);
    opt_with_frame(&mut dedup_frag, Architecture::X86_64, Some(&dedup_frame));
    assert_eq!(
        dedup_frag.blocks[0].instructions[0].bytes.as_slice(),
        store_slot0_rax
    );
    assert!(dedup_frag.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(
        dedup_frag.blocks[0].instructions[3].bytes.as_slice(),
        load_slot0_rax
    );

    // 3. Generalized dead pure GPR cleanup deletes dead `mov + shr` chain when
    // flags are dead, and retains `shr` when flags are live.
    let mov_r8_rsi: &[u8] = &[0x49, 0x89, 0xf0]; // movq %rsi, %r8
    let shr_r8_32: &[u8] = &[0x49, 0xc1, 0xe8, 0x20]; // shrq $0x20, %r8
    let movzbl_r8d_dl: &[u8] = &[0x44, 0x0f, 0xb6, 0xc2]; // movzbl %dl, %r8d
    let mut dead_flags_frag =
        make_x86_single_block_fragment(&[mov_r8_rsi, shr_r8_32, movzbl_r8d_dl]);
    super::x86::peephole::optimize_x86_64_region(
        &mut dead_flags_frag.blocks[0].instructions,
        true,
        1 << 8,
    );
    assert!(dead_flags_frag.blocks[0].instructions[0].bytes.is_empty());
    assert!(dead_flags_frag.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(
        dead_flags_frag.blocks[0].instructions[2].bytes.as_slice(),
        movzbl_r8d_dl
    );

    let mut live_flags_frag =
        make_x86_single_block_fragment(&[mov_r8_rsi, shr_r8_32, movzbl_r8d_dl]);
    super::x86::peephole::optimize_x86_64_region(
        &mut live_flags_frag.blocks[0].instructions,
        false,
        1 << 8,
    );
    assert_eq!(
        live_flags_frag.blocks[0].instructions[0].bytes.as_slice(),
        mov_r8_rsi
    );
    assert_eq!(
        live_flags_frag.blocks[0].instructions[1].bytes.as_slice(),
        shr_r8_32
    );
}

#[test]
fn x86_bswap_lzcnt_materialize_bool_div_and_redundant_self_store() {
    let store_slot0_rax: &[u8] = &[0x48, 0x89, 0x44, 0x24, 0x10]; // movq %rax, 0x10(%rsp)
    let store_slot1_rax: &[u8] = &[0x48, 0x89, 0x44, 0x24, 0x18]; // movq %rax, 0x18(%rsp)
    let load_slot0_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x10]; // movq 0x10(%rsp), %rax
    let load_slot1_rax: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0x18]; // movq 0x18(%rsp), %rax
    let bswap_r10d: &[u8] = &[0x41, 0x0f, 0xca]; // bswapl %r10d
    let lzcnt_r11_rdi: &[u8] = &[0xf3, 0x4c, 0x0f, 0xbd, 0xdf]; // lzcntq %rdi, %r11
    let materialize_bool_r8: &[u8] = &[0x41, 0x0f, 0x94, 0xc0, 0x45, 0x0f, 0xb6, 0xc0]; // sete %r8b; movzbl %r8b, %r8d
    let movq_neg1_r12: &[u8] = &[0x49, 0xc7, 0xc4, 0xff, 0xff, 0xff, 0xff]; // movq $-1, %r12
    let divq_rcx: &[u8] = &[0x48, 0xf7, 0xf1]; // divq %rcx
    let movw_cx_slot2: &[u8] = &[0x66, 0x89, 0x4c, 0x24, 0x20]; // movw %cx, 0x20(%rsp)
    let ret_bytes: &[u8] = &[0xc3];

    // `divq` must still fail closed as a liveness/scheduling barrier (can trap on zero).
    assert!(super::x86::decode::decode_liveness(divq_rcx).is_barrier);
    assert!(!super::x86::decode::decode_liveness(bswap_r10d).is_barrier);
    assert!(!super::x86::decode::decode_liveness(lzcnt_r11_rdi).is_barrier);
    assert!(!super::x86::decode::decode_liveness(materialize_bool_r8).is_barrier);
    assert!(!super::x86::decode::decode_liveness(movq_neg1_r12).is_barrier);
    assert!(!super::x86::peephole::is_partial_gpr_write(
        materialize_bool_r8
    ));

    // 1. None of `bswap`, `lzcnt`, `MaterializeBoolean`, `movq $-1, r64`,
    // `divq r64`, or `movw r16, [rsp+0x20]` may block dead-store elimination or
    // write-once duplicate-slot redirection on private slots `0x10`/`0x18`.
    let mut builder = FragmentBuilder::new(9);
    builder.block(0, |block| {
        block.family(store_slot0_rax, MachineAlternativeFamily::Store64);
        block.family(store_slot1_rax, MachineAlternativeFamily::Store64);
        block.insn(bswap_r10d);
        block.insn(lzcnt_r11_rdi);
        block.insn(materialize_bool_r8);
        block.insn(movq_neg1_r12);
        block.insn(divq_rcx);
        block.insn(movw_cx_slot2);
        block.internal_call(&[0xe8, 0, 0, 0, 0], 12, 1);
        block.family(load_slot1_rax, MachineAlternativeFamily::Load64Frame);
        block.ret(ret_bytes, 1);
    });
    let mut frag = builder.finish();
    let frame = private_slot_frame(frag.machine, 16, 24);
    opt_with_frame(&mut frag, Architecture::X86_64, Some(&frame));
    assert_eq!(
        frag.blocks[0].instructions[0].bytes.as_slice(),
        store_slot0_rax
    );
    assert!(
        frag.blocks[0].instructions[1].bytes.is_empty(),
        "duplicate write-once store to 0x18(%rsp) should be eliminated after redirect to 0x10(%rsp)"
    );
    assert_eq!(
        frag.blocks[0].instructions[9].bytes.as_slice(),
        load_slot0_rax
    );

    // 2. Redundant self-store (`movq 0x10(%rsp), %rax; movq %rax, 0x10(%rsp)`)
    // is elided by `forward_reloads`, even without non-escape proofs when no
    // intervening write occurs.
    let mut self_store_builder = FragmentBuilder::new(10);
    self_store_builder.block(0, |block| {
        block.family(load_slot0_rax, MachineAlternativeFamily::Load64Frame);
        block.family(store_slot0_rax, MachineAlternativeFamily::Store64);
        block.ret(ret_bytes, 2);
    });
    let mut self_store_frag = self_store_builder.finish();
    opt_x86(&mut self_store_frag);
    assert_eq!(
        self_store_frag.blocks[0].instructions[0].bytes.as_slice(),
        load_slot0_rax
    );
    assert!(
        self_store_frag.blocks[0].instructions[1].bytes.is_empty(),
        "storing %rax straight back into the exact slot it was loaded from is a no-op"
    );
}

#[test]
fn pcc_records_in_place_pair_and_removed_word() {
    let mut fragment = make_x86_single_block_fragment(&[
        &str_x(2, 10, 32).to_le_bytes(),
        &str_x(3, 10, 40).to_le_bytes(),
    ]);
    let mut scratch = super::PostAllocScratch::default();
    scratch.emit.snapshot(&fragment);
    assert!(
        scratch
            .optimize_function_fragment_tracked(
                &mut fragment,
                &mut [],
                Architecture::Aarch64,
                None,
                None
            )
            .unwrap()
    );
    let mut changes = Vec::new();
    scratch.emit.compare(&fragment, &mut changes);
    assert_eq!(fragment.blocks[0].instructions[0].bytes.len(), 4);
    assert_eq!(changes, [true, true]);
}

#[test]
fn pcc_excludes_new_hoisted_reloads_without_shifting_original_slots() {
    let mut fragment = make_x86_single_block_fragment(&[&[0x90], &[0xc3]]);
    let mut snapshot = super::EmitScratch::default();
    snapshot.snapshot(&fragment);
    let rows = &mut fragment.blocks[0].instructions;
    let mut reload = rows[0].clone();
    reload.instruction = selected_instructions::SelectedInstructionId(2);
    rows.push(reload);
    rows.rotate_right(1);
    let mut rewritten = Vec::new();
    snapshot.compare(&fragment, &mut rewritten);
    assert_eq!(rewritten, [false, false, true]);
    snapshot.snapshot(&fragment);
    snapshot.compare(&fragment, &mut rewritten);
    assert_eq!(rewritten, [false, false, false]);
}

#[test]
fn emit_scratch_inline_8b_and_spilled_spans_match_exact_bytes() {
    // 1. All spans <= 8 bytes stay inline without touching `post_pgo_bytes`.
    let mut inline_frag = FragmentBuilder::new(1);
    inline_frag.block(0, |block| {
        block.insn(&[]); // 0B (id 0)
        block.insn(&[0x90]); // 1B (id 1)
        block.insn(&[0x1f, 0x20, 0x03, 0xd5]); // 4B AArch64 nop (id 2)
        block.insn(&[0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00]); // 8B exact boundary (id 3)
    });
    let mut fragment = inline_frag.finish();
    // Make instruction IDs sparse (0, 1, 2, 7) to test unpopulated gap slots.
    fragment.blocks[0].instructions[3].instruction =
        selected_instructions::SelectedInstructionId(7);

    let mut scratch = super::EmitScratch::default();
    scratch.snapshot(&fragment);
    assert!(
        scratch.post_pgo_bytes.is_empty(),
        "spans <= 8 bytes must never spill into post_pgo_bytes"
    );

    let mut rewritten = Vec::new();
    scratch.compare(&fragment, &mut rewritten);
    assert_eq!(
        rewritten,
        [false, false, false, false, false, false, false, false]
    );

    // Mutate id 2 (4B -> 0B, matching AArch64 adjacent-tail elision) and id 7 (8B -> 8B diff byte).
    fragment.blocks[0].instructions[2].bytes = machine_code::InstructionBytes::empty();
    fragment.blocks[0].instructions[3].bytes = machine_code::InstructionBytes::from_slice(&[
        0x48, 0x8b, 0x84, 0x24, 0x10, 0x01, 0x00, 0x01,
    ]);
    scratch.compare(&fragment, &mut rewritten);
    assert_eq!(
        rewritten,
        [false, false, true, false, false, false, false, true]
    );

    // 2. Mixed <= 8B inline and > 8B spilled spans (9B and 14B), plus fresh hoisted ID 9.
    let nine_bytes: [u8; 9] = [0x48, 0xb8, 1, 2, 3, 4, 5, 6, 7];
    let fourteen_bytes: [u8; 14] = [0x49, 0xba, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21];
    let mut mixed_builder = FragmentBuilder::new(2);
    mixed_builder.block(0, |block| {
        block.insn(&[0x48, 0x89, 0xc7]); // 3B inline (id 0)
        block.insn(&nine_bytes); // 9B spilled (id 1)
        block.insn(&[1, 2, 3, 4, 5, 6, 7, 8]); // 8B inline (id 2)
        block.insn(&fourteen_bytes); // 14B spilled (id 3)
    });
    let mut mixed = mixed_builder.finish();
    scratch.snapshot(&mixed);
    assert_eq!(scratch.post_pgo_bytes.len(), 9 + 14);

    scratch.compare(&mixed, &mut rewritten);
    assert_eq!(rewritten, [false, false, false, false]);

    // Change 1 byte in 9B spilled span (id 1), keep 14B spilled span (id 3) intact,
    // expand 3B inline span (id 0) to 10B, and add hoisted id 5.
    mixed.blocks[0].instructions[0].bytes =
        machine_code::InstructionBytes::from_slice(&[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 1]);
    let mut nine_mod = nine_bytes;
    nine_mod[8] ^= 0xff;
    mixed.blocks[0].instructions[1].bytes = machine_code::InstructionBytes::from_slice(&nine_mod);
    let mut hoisted = mixed.blocks[0].instructions[2].clone();
    hoisted.instruction = selected_instructions::SelectedInstructionId(5);
    mixed.blocks[0].instructions.push(hoisted);

    scratch.compare(&mixed, &mut rewritten);
    assert_eq!(rewritten, [true, true, false, false, true, true]);
}
