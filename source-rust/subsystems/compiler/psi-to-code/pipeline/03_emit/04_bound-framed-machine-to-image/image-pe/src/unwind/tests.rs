// Round-trip and negative unit tests for x64 and ARM64 PE `.pdata`/`.xdata` unwind table emission and decoding.

use crate::test_helpers::{emit_default_pe, read_u16, read_u32 as u32_at};
use crate::unwind_records::{PeFunctionFrame, read_pe_function_frames};
use arena::Handle;
use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    FrameProtocolEffect, FrameProtocolStep, FunctionFrameUnwind,
};
use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalFunctionUnwind, FinalImage, FinalImageMemory, FinalImageSection,
    FinalImageSymbol,
};
use native_object::SymbolKind;
use target::NativeTarget;

fn step(end_offset: u32, effect: FrameProtocolEffect) -> FrameProtocolStep {
    FrameProtocolStep { end_offset, effect }
}

fn adjust(bytes: u32) -> FrameProtocolEffect {
    FrameProtocolEffect::AdjustStack { bytes }
}

fn saved(register: MachineRegister, frame_offset_bytes: u32) -> FrameProtocolEffect {
    FrameProtocolEffect::Register {
        register,
        frame_offset_bytes,
    }
}

fn pair(
    first: MachineRegister,
    second: MachineRegister,
    frame_offset_bytes: u32,
) -> FrameProtocolEffect {
    FrameProtocolEffect::RegisterPair {
        first,
        second,
        frame_offset_bytes,
    }
}

fn push_reg(register: MachineRegister) -> FrameProtocolEffect {
    FrameProtocolEffect::PushPopRegister { register }
}

fn x64_frame(prologue: Vec<FrameProtocolStep>, epilogue_offsets: Vec<u32>) -> FunctionFrameUnwind {
    FunctionFrameUnwind {
        prologue,
        epilogue: Vec::new(),
        epilogue_offsets,
    }
}

fn x64_probed_prologue(pages: u32, base_offset: u32) -> Vec<FrameProtocolStep> {
    let mut prologue = Vec::with_capacity(pages as usize * 2);
    for page in 0..pages {
        prologue.push(step(base_offset + 11 * page + 7, adjust(4_096)));
        prologue.push(step(
            base_offset + 11 * page + 11,
            FrameProtocolEffect::Unchanged,
        ));
    }
    prologue
}

fn arm64_lr_frame(
    frame_bytes: u32,
    lr_offset: u32,
    epilogue_offsets: Vec<u32>,
) -> FunctionFrameUnwind {
    FunctionFrameUnwind {
        prologue: vec![
            step(4, adjust(frame_bytes)),
            step(8, saved(MachineRegister::Aarch64X(30), lr_offset)),
        ],
        epilogue: vec![
            step(4, saved(MachineRegister::Aarch64X(30), lr_offset)),
            step(8, adjust(frame_bytes)),
        ],
        epilogue_offsets,
    }
}

/// An image whose entry is a 16-byte frameless function followed by one
/// framed function of `function_bytes`.
fn image_with(
    target: NativeTarget,
    function_bytes: usize,
    frame: FunctionFrameUnwind,
) -> FinalImage {
    let mut image = FinalImage::with_capacity(
        target,
        FinalImageMemory {
            text: vec![0; 16 + function_bytes],
            ..Default::default()
        },
        Handle::invalid(),
        2,
        0,
        0,
    );
    image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "entry".into(),
        section: FinalImageSection::Text,
        size: 16,
        kind: SymbolKind::Function,
        ..Default::default()
    });
    let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: "framed".into(),
        section: FinalImageSection::Text,
        offset: 16,
        size: function_bytes,
        kind: SymbolKind::Function,
    });
    image
        .function_unwinds
        .push(FinalFunctionUnwind { symbol, frame });
    image
}

fn emit_frame(
    target: NativeTarget,
    function_bytes: usize,
    frame: FunctionFrameUnwind,
) -> Result<ExecutableImageOutput, Diagnostic> {
    emit_default_pe(image_with(target, function_bytes, frame))
}

/// The exception directory's (rva, size).
fn exception_directory(bytes: &[u8]) -> (u32, u32) {
    let pe_offset = u32_at(bytes, 0x3c) as usize;
    let entry = pe_offset + 24 + 112 + 3 * 8;
    (u32_at(bytes, entry), u32_at(bytes, entry + 4))
}

fn file_offset(bytes: &[u8], rva: u32) -> usize {
    let pe_offset = u32_at(bytes, 0x3c) as usize;
    let optional_size = read_u16(bytes, pe_offset + 20) as usize;
    let sections = usize::from(read_u16(bytes, pe_offset + 6));
    (0..sections)
        .map(|index| pe_offset + 24 + optional_size + 40 * index)
        .find_map(|header| {
            let start = u32_at(bytes, header + 12);
            (rva >= start && rva < start + u32_at(bytes, header + 8))
                .then(|| (rva - start) as usize + u32_at(bytes, header + 20) as usize)
        })
        .unwrap()
}

fn second_x64_chained_parent_offset(bytes: &[u8]) -> usize {
    let (directory_rva, _) = exception_directory(bytes);
    let second_row = file_offset(bytes, directory_rva) + 12;
    let chained_info = file_offset(bytes, u32_at(bytes, second_row + 8));
    let slot_count = usize::from(bytes[chained_info + 2]);
    chained_info + 4 + 2 * slot_count.next_multiple_of(2)
}

#[test]
fn x64_rows_release_the_frame_and_reload_each_saved_register() {
    let frame = x64_frame(
        vec![
            step(7, adjust(4_096)),
            step(11, FrameProtocolEffect::Unchanged),
            step(15, adjust(40)),
            step(19, saved(MachineRegister::X86Rbx, 0)),
            step(24, saved(MachineRegister::X86R12, 8)),
        ],
        vec![40],
    );
    let output = emit_frame(NativeTarget::windows_x64(), 64, frame).expect("emit image");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1050,
            frame_bytes: 4_136,
            saved: vec![(MachineRegister::X86Rbx, 0), (MachineRegister::X86R12, 8)],
            epilogue_offsets: Vec::new(),
        }]
    );
    // UNWIND_INFO v1, 24-byte prologue, codes last instruction first:
    // SAVE_NONVOL r12 @24 (slot 1), SAVE_NONVOL rbx @19 (slot 0),
    // ALLOC_SMALL 40 @15, ALLOC_LARGE 4096 @7 (512 eightbytes).
    let (directory, _) = exception_directory(&output.bytes);
    let row = file_offset(&output.bytes, directory);
    let info = file_offset(&output.bytes, u32_at(&output.bytes, row + 8));
    assert_eq!(
        &output.bytes[info..info + 4 + 2 * 7],
        &[
            0x01, 24, 7, 0, 24, 0xc4, 1, 0, 19, 0x34, 0, 0, 15, 0x42, 7, 0x01, 0, 2,
        ]
    );
}

#[test]
fn x64_prologue_past_255_bytes_continues_in_chained_rows() {
    // 64 probed pages: each `sub rsp, 4096` (7 bytes) then `cmp byte [rsp], 0` (4 bytes).
    let mut prologue = x64_probed_prologue(64, 0);
    prologue.push(step(712, saved(MachineRegister::X86Rsi, 262_136)));
    let output = emit_frame(
        NativeTarget::windows_x64(),
        800,
        x64_frame(prologue, Vec::new()),
    )
    .expect("emit image");
    assert_eq!(
        exception_directory(&output.bytes).1,
        3 * 12,
        "712 prologue bytes need three rows of at most 255"
    );
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 800,
            frame_bytes: 262_144,
            saved: vec![(MachineRegister::X86Rsi, 262_136)],
            epilogue_offsets: Vec::new(),
        }]
    );
}

#[test]
fn arm64_rows_give_one_code_per_prologue_word_and_scope_each_epilogue() {
    let frame = FunctionFrameUnwind {
        prologue: vec![
            step(4, adjust(4_096)),
            step(8, FrameProtocolEffect::Unchanged),
            step(12, adjust(32)),
            step(16, saved(MachineRegister::Aarch64X(19), 8)),
            step(20, saved(MachineRegister::Aarch64V(8), 16)),
            step(24, saved(MachineRegister::Aarch64X(30), 24)),
        ],
        epilogue: vec![
            step(4, saved(MachineRegister::Aarch64X(30), 24)),
            step(8, saved(MachineRegister::Aarch64V(8), 16)),
            step(12, saved(MachineRegister::Aarch64X(19), 8)),
            step(16, adjust(4_096)),
            step(20, adjust(32)),
        ],
        epilogue_offsets: vec![40, 76],
    };
    let output = emit_frame(NativeTarget::windows_arm64(), 100, frame).expect("emit image");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 100,
            frame_bytes: 4_128,
            saved: vec![
                (MachineRegister::Aarch64X(19), 8),
                (MachineRegister::Aarch64X(30), 24),
                (MachineRegister::Aarch64V(8), 16),
            ],
            epilogue_offsets: vec![40, 76],
        }]
    );
    let (directory, size) = exception_directory(&output.bytes);
    assert_eq!(size, 8, "one ARM64 row is a start RVA and an .xdata RVA");
    let row = file_offset(&output.bytes, directory);
    assert_eq!(u32_at(&output.bytes, row), 0x1010);
    let xdata = file_offset(&output.bytes, u32_at(&output.bytes, row + 4));
    // 25 function words, two epilogue scopes, six code words.
    assert_eq!(u32_at(&output.bytes, xdata), 25 | 2 << 22 | 6 << 27);
    assert_eq!(u32_at(&output.bytes, xdata + 4), 10 | 11 << 22);
    assert_eq!(u32_at(&output.bytes, xdata + 8), 19 | 11 << 22);
    // Prologue codes, last instruction first: save_reg lr @24, save_freg d8 @16,
    // save_reg x19 @8, alloc_s 32, nop (probe), alloc_m 4096, end. The epilogue
    // codes follow its instructions in order and end with `end` for the `ret`.
    assert_eq!(
        &output.bytes[xdata + 12..xdata + 12 + 20],
        &[
            0xd2, 0xc3, 0xdc, 0x02, 0xd0, 0x01, 0x02, 0xe3, 0xc1, 0x00, 0xe4, 0xd2, 0xc3, 0xdc,
            0x02, 0xd0, 0x01, 0xc1, 0x00, 0x02,
        ]
    );
    assert_eq!(output.bytes[xdata + 32], 0xe4);
}

#[test]
fn arm64_split_large_frame_round_trips_saved_registers_above_504_bytes() {
    // A 4.2 KiB outgoing area places saved registers past the 504-byte reach
    // of ARM64 `save_reg`/`save_freg`, so the prologue allocates the upper
    // save area first, saves at small offsets, then allocates and probes the
    // lower 4208 bytes.
    let frame = FunctionFrameUnwind {
        prologue: vec![
            step(4, adjust(32)),
            step(8, FrameProtocolEffect::Unchanged),
            step(12, saved(MachineRegister::Aarch64X(19), 8)),
            step(16, saved(MachineRegister::Aarch64V(8), 16)),
            step(20, saved(MachineRegister::Aarch64X(30), 24)),
            step(24, adjust(4_096)),
            step(28, FrameProtocolEffect::Unchanged),
            step(32, adjust(112)),
            step(36, FrameProtocolEffect::Unchanged),
        ],
        epilogue: vec![
            step(4, adjust(4_096)),
            step(8, adjust(112)),
            step(12, saved(MachineRegister::Aarch64X(30), 24)),
            step(16, saved(MachineRegister::Aarch64V(8), 16)),
            step(20, saved(MachineRegister::Aarch64X(19), 8)),
            step(24, adjust(32)),
        ],
        epilogue_offsets: vec![56],
    };
    let output = emit_frame(NativeTarget::windows_arm64(), 84, frame)
        .expect("emit split-allocation large ARM64 frame");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 84,
            frame_bytes: 4_240,
            saved: vec![
                (MachineRegister::Aarch64X(19), 4_216),
                (MachineRegister::Aarch64X(30), 4_232),
                (MachineRegister::Aarch64V(8), 4_224),
            ],
            epilogue_offsets: vec![56],
        }]
    );
}

#[test]
fn arm64_refuses_a_save_its_codes_cannot_reach() {
    let frame = x64_frame(
        vec![
            step(4, adjust(528)),
            step(8, saved(MachineRegister::Aarch64X(30), 520)),
        ],
        Vec::new(),
    );
    let error = emit_frame(NativeTarget::windows_arm64(), 16, frame).unwrap_err();
    assert!(format!("{error:?}").contains("504 bytes"), "{error:?}");
}

#[test]
fn arm64_extended_header_and_large_stack_round_trip() {
    let epilogue_offsets: Vec<u32> = (0..32).map(|index| 32 + index * 16).collect();
    let frame = arm64_lr_frame(65_536, 0, epilogue_offsets.clone());
    let output = emit_frame(NativeTarget::windows_arm64(), 640, frame)
        .expect("emit extended ARM64 unwind image");
    let (directory, size) = exception_directory(&output.bytes);
    assert_eq!(size, 8);
    let row = file_offset(&output.bytes, directory);
    let xdata = file_offset(&output.bytes, u32_at(&output.bytes, row + 4));
    let header = u32_at(&output.bytes, xdata);
    assert_eq!(header & 0x3_ffff, 640 / 4);
    assert_eq!(header >> 22, 0, "extended header zeroes inline counts");
    let extension = u32_at(&output.bytes, xdata + 4);
    assert_eq!(extension & 0xffff, 32, "32 epilogue scopes");
    assert_eq!(
        extension >> 24,
        0,
        "reserved extended-header bits stay zero"
    );
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 640,
            frame_bytes: 65_536,
            saved: vec![(MachineRegister::Aarch64X(30), 0)],
            epilogue_offsets,
        }]
    );
}

#[test]
fn arm64_probes_past_the_code_word_limit_preserve_each_partial_frame() {
    // An upper allocation holds LR. The first .xdata record can fit
    // 338 pairs plus the next adjustment, ending just before its load.
    let link = saved(MachineRegister::Aarch64X(30), 8);
    let last_save = saved(MachineRegister::Aarch64X(19), 0);
    let mut prologue = vec![step(4, adjust(32)), step(8, link)];
    for page in 0..344 {
        prologue.push(step(12 + page * 8, adjust(4096)));
        prologue.push(step(16 + page * 8, FrameProtocolEffect::Unchanged));
    }
    prologue.push(step(2764, last_save));
    let frame = FunctionFrameUnwind {
        prologue,
        epilogue: vec![
            step(4, last_save),
            step(8, adjust(344 * 4096)),
            step(12, link),
            step(16, adjust(32)),
        ],
        epilogue_offsets: vec![2800, 2848],
    };
    let mut bytes = emit_frame(NativeTarget::windows_arm64(), 2880, frame)
        .unwrap()
        .bytes
        .to_vec();
    let (directory, size) = exception_directory(&bytes);
    let table = file_offset(&bytes, directory);
    let start = u32_at(&bytes, table);
    let first = file_offset(&bytes, u32_at(&bytes, table + 4));
    assert_eq!(size, 8 * 8);
    assert_eq!(u32_at(&bytes, first), 679);
    assert_eq!(u32_at(&bytes, first + 4), 255 << 16);
    // Directly inspect the OS-visible rows. Both the load and the
    // following subtraction see the same SP before they execute.
    for page in 339..=344 {
        let row = table + 8 * (page as usize - 338);
        let info = file_offset(&bytes, u32_at(&bytes, row + 4));
        assert_eq!(u32_at(&bytes, row), start + 4 + page * 8);
        assert_eq!(u32_at(&bytes, info), (3 << 27) | 2);
        assert_eq!(
            &bytes[info + 4..info + 13],
            &[0xe5, 0xe0, 1, (page & 255) as u8, 0, 0xd2, 0xc1, 2, 0xe4],
        );
    }
    let last = file_offset(&bytes, u32_at(&bytes, table + 7 * 8 + 4));
    assert_eq!(u32_at(&bytes, table + 7 * 8), start + 2764);
    assert_eq!(u32_at(&bytes, last + 4), (11 << 22) | 9);
    assert_eq!(u32_at(&bytes, last + 8), (11 << 22) | 21);
    assert_eq!(
        read_pe_function_frames(&bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: start,
            end_rva: start + 2880,
            frame_bytes: 344 * 4096 + 32,
            saved: vec![
                (MachineRegister::Aarch64X(19), 0),
                (MachineRegister::Aarch64X(30), 344 * 4096 + 8),
            ],
            epilogue_offsets: vec![2800, 2848],
        }]
    );
    // A bad intermediate LR offset must fail even if the body and
    // both epilogues are still correct.
    let second = file_offset(&bytes, u32_at(&bytes, table + 12));
    // Preserve LR relative to the incoming SP but claim an extra 16 bytes
    // of allocation before the next subtraction has executed.
    bytes[second + 8] = 1;
    assert!(
        read_pe_function_frames(&bytes)
            .unwrap_err()
            .contains("completed prologue")
    );
    bytes[second + 8] = 0;
    bytes[second + 10] = 0xc0;
    assert!(
        read_pe_function_frames(&bytes)
            .unwrap_err()
            .contains("parent saves")
    );
}

#[test]
fn arm64_epilogue_spill_rebases_the_scope_without_splitting_the_epilogue() {
    let mut prologue = vec![step(4, adjust(64))];
    prologue.extend((2..=1019).map(|word| step(word * 4, FrameProtocolEffect::Unchanged)));
    let frame = FunctionFrameUnwind {
        prologue,
        epilogue: vec![step(4, adjust(64))],
        epilogue_offsets: vec![4096],
    };
    let bytes = emit_frame(NativeTarget::windows_arm64(), 4128, frame)
        .unwrap()
        .bytes;
    let (directory, size) = exception_directory(&bytes);
    assert_eq!(size, 16);
    let table = file_offset(&bytes, directory);
    let info = file_offset(&bytes, u32_at(&bytes, table + 12));
    assert_eq!(u32_at(&bytes, info + 4), (3 << 22) | 5);
    assert_eq!(&bytes[info + 8..info + 13], &[0xe5, 4, 0xe4, 4, 0xe4]);
    let frames = read_pe_function_frames(&bytes).unwrap();
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0].epilogue_offsets, [4096]);
}

#[test]
fn arm64_refuses_invalid_epilogue_offsets_and_reserved_bits() {
    let valid_base = arm64_lr_frame(32, 0, vec![24, 44]);

    for (epilogue_offsets, epilogue, expected) in [
        (
            vec![64],
            valid_base.epilogue.clone(),
            "outside its function",
        ),
        (
            vec![72],
            valid_base.epilogue.clone(),
            "outside its function",
        ),
        (vec![34], valid_base.epilogue.clone(), "off a word boundary"),
        (
            vec![48, 32],
            valid_base.epilogue.clone(),
            "unsorted or duplicate",
        ),
        (
            vec![32, 32],
            valid_base.epilogue.clone(),
            "unsorted or duplicate",
        ),
        (vec![32], Vec::new(), "without epilogue unwind steps"),
    ] {
        let frame = FunctionFrameUnwind {
            prologue: valid_base.prologue.clone(),
            epilogue,
            epilogue_offsets,
        };
        let error = emit_frame(NativeTarget::windows_arm64(), 64, frame).unwrap_err();
        assert!(
            error.message.contains(expected),
            "expected `{expected}` in `{}`",
            error.message
        );
    }

    let valid =
        emit_frame(NativeTarget::windows_arm64(), 64, valid_base).expect("emit valid ARM64 image");
    let (directory, _) = exception_directory(&valid.bytes);
    let row = file_offset(&valid.bytes, directory);
    let xdata = file_offset(&valid.bytes, u32_at(&valid.bytes, row + 4));

    let mut reserved_scope = valid.bytes.to_vec();
    let scope0 = u32_at(&reserved_scope, xdata + 4) | (1 << 18);
    reserved_scope[xdata + 4..xdata + 8].copy_from_slice(&scope0.to_le_bytes());
    assert!(
        read_pe_function_frames(&reserved_scope)
            .unwrap_err()
            .contains("reserved bits")
    );

    let mut swapped_scopes = valid.bytes.to_vec();
    let first = u32_at(&swapped_scopes, xdata + 4);
    let second = u32_at(&swapped_scopes, xdata + 8);
    swapped_scopes[xdata + 4..xdata + 8].copy_from_slice(&second.to_le_bytes());
    swapped_scopes[xdata + 8..xdata + 12].copy_from_slice(&first.to_le_bytes());
    assert!(
        read_pe_function_frames(&swapped_scopes)
            .unwrap_err()
            .contains("strictly ascending")
    );
}

#[test]
fn frameless_functions_get_no_row() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        let output = emit_frame(target, 8, FunctionFrameUnwind::default()).expect("emit image");
        assert_eq!(exception_directory(&output.bytes), (0, 0));
        assert_eq!(read_pe_function_frames(&output.bytes).unwrap(), []);
    }
}

#[test]
fn x64_rows_encode_and_decode_save_xmm128_and_far() {
    let frame = x64_frame(
        vec![
            step(4, adjust(64)),
            step(12, saved(MachineRegister::X86Xmm(6), 16)),
            step(21, saved(MachineRegister::X86Xmm(12), 0x10_0000)),
        ],
        vec![40],
    );
    let output = emit_frame(NativeTarget::windows_x64(), 64, frame).expect("emit image");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1050,
            frame_bytes: 64,
            saved: vec![
                (MachineRegister::X86Xmm(6), 16),
                (MachineRegister::X86Xmm(12), 0x10_0000),
            ],
            epilogue_offsets: Vec::new(),
        }]
    );
}

#[test]
fn arm64_rows_encode_and_decode_register_pairs() {
    let pairs = [
        (
            MachineRegister::Aarch64X(19),
            MachineRegister::Aarch64X(20),
            0u32,
        ),
        (
            MachineRegister::Aarch64X(27),
            MachineRegister::Aarch64X(28),
            16,
        ),
        (
            MachineRegister::Aarch64X(29),
            MachineRegister::Aarch64X(30),
            32,
        ),
        (
            MachineRegister::Aarch64V(8),
            MachineRegister::Aarch64V(9),
            48,
        ),
        (
            MachineRegister::Aarch64V(14),
            MachineRegister::Aarch64V(15),
            64,
        ),
    ];
    let mut prologue = vec![step(4, adjust(80))];
    for (index, &(first, second, offset)) in pairs.iter().enumerate() {
        prologue.push(step((index as u32 + 2) * 4, pair(first, second, offset)));
    }
    let mut epilogue: Vec<FrameProtocolStep> = pairs
        .iter()
        .rev()
        .enumerate()
        .map(|(index, &(first, second, offset))| {
            step((index as u32 + 1) * 4, pair(first, second, offset))
        })
        .collect();
    epilogue.push(step(24, adjust(80)));
    let frame = FunctionFrameUnwind {
        prologue,
        epilogue,
        epilogue_offsets: vec![40],
    };
    let output = emit_frame(NativeTarget::windows_arm64(), 68, frame)
        .expect("emit paired ARM64 unwind image");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 68,
            frame_bytes: 80,
            saved: vec![
                (MachineRegister::Aarch64X(19), 0),
                (MachineRegister::Aarch64X(20), 8),
                (MachineRegister::Aarch64X(27), 16),
                (MachineRegister::Aarch64X(28), 24),
                (MachineRegister::Aarch64X(29), 32),
                (MachineRegister::Aarch64X(30), 40),
                (MachineRegister::Aarch64V(8), 48),
                (MachineRegister::Aarch64V(9), 56),
                (MachineRegister::Aarch64V(14), 64),
                (MachineRegister::Aarch64V(15), 72),
            ],
            epilogue_offsets: vec![40],
        }]
    );
}

#[test]
fn arm64_rows_encode_and_decode_lr_pairs_and_reject_even_gpr_with_lr() {
    let lr_pair_frame = |first_reg: u8, offset: u32, frame_bytes: u32, epilogue_offset: u32| {
        let lr_pair = pair(
            MachineRegister::Aarch64X(first_reg),
            MachineRegister::Aarch64X(30),
            offset,
        );
        FunctionFrameUnwind {
            prologue: vec![step(4, adjust(frame_bytes)), step(8, lr_pair)],
            epilogue: vec![step(4, lr_pair), step(8, adjust(frame_bytes))],
            epilogue_offsets: vec![epilogue_offset],
        }
    };
    for (first_reg, offset, frame_bytes) in [(19u8, 0u32, 32u64), (27u8, 504u32, 528u64)] {
        let output = emit_frame(
            NativeTarget::windows_arm64(),
            32,
            lr_pair_frame(first_reg, offset, frame_bytes as u32, 20),
        )
        .expect("emit save_lrpair ARM64 unwind image");
        assert_eq!(
            read_pe_function_frames(&output.bytes).unwrap(),
            [PeFunctionFrame {
                begin_rva: 0x1010,
                end_rva: 0x1010 + 32,
                frame_bytes,
                saved: vec![
                    (MachineRegister::Aarch64X(first_reg), u64::from(offset)),
                    (MachineRegister::Aarch64X(30), u64::from(offset) + 8),
                ],
                epilogue_offsets: vec![20],
            }]
        );
    }

    // Negative control: x20 + x30 is not encodable by Windows ARM64 save_lrpair.
    assert!(
        emit_frame(
            NativeTarget::windows_arm64(),
            24,
            lr_pair_frame(20, 0, 16, 12)
        )
        .is_err()
    );
}

#[test]
fn x64_push_pop_registers_emit_uwop_push_nonvol_and_round_trip() {
    // push r12 (2B); push rbx (1B); sub rsp, 48 (4B); movups [rsp+16], xmm6 (5B)
    let frame = x64_frame(
        vec![
            step(2, push_reg(MachineRegister::X86R12)),
            step(3, push_reg(MachineRegister::X86Rbx)),
            step(7, adjust(48)),
            step(12, saved(MachineRegister::X86Xmm(6), 16)),
        ],
        vec![32],
    );
    let output =
        emit_frame(NativeTarget::windows_x64(), 64, frame).expect("emit x64 push/pop unwind image");
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1050,
            frame_bytes: 64,
            saved: vec![
                (MachineRegister::X86Rbx, 48),
                (MachineRegister::X86R12, 56),
                (MachineRegister::X86Xmm(6), 16),
            ],
            epilogue_offsets: Vec::new(),
        }]
    );
    // Verify raw UNWIND_INFO bytes: version=1, prolog=12, count=5 codes (padded to 6):
    // 1. SAVE_XMM128 xmm6 @12 (offset=16/16=1) -> [12, 0x68, 1, 0]
    // 2. ALLOC_SMALL 48 @7 (info=48/8-1=5)     -> [7, 0x52]
    // 3. PUSH_NONVOL rbx @3 (info=3)           -> [3, 0x30]
    // 4. PUSH_NONVOL r12 @2 (info=12)          -> [2, 0xc0]
    let (directory_rva, _) = exception_directory(&output.bytes);
    let pdata_offset = file_offset(&output.bytes, directory_rva);
    let unwind_offset = file_offset(&output.bytes, u32_at(&output.bytes, pdata_offset + 8));
    assert_eq!(
        &output.bytes[unwind_offset..unwind_offset + 16],
        &[
            1, 12, 5, 0, // header: v1, prolog=12, 5 unwind code slots, no frame reg
            12, 0x68, 1, 0, // UWOP_SAVE_XMM128 xmm6, 16
            7, 0x52, // UWOP_ALLOC_SMALL 48
            3, 0x30, // UWOP_PUSH_NONVOL rbx
            2, 0xc0, // UWOP_PUSH_NONVOL r12
            0, 0, // 4-byte alignment padding
        ]
    );

    // Negative control: PushPopRegister is rejected on ARM64.
    let invalid_arm64 = x64_frame(vec![step(4, push_reg(MachineRegister::X86Rbx))], Vec::new());
    assert!(emit_frame(NativeTarget::windows_arm64(), 16, invalid_arm64).is_err());
}

#[test]
fn unwind_reader_rejects_out_of_range_arm64_save_reg_bad_x64_chain_and_truncated_sections() {
    // 1. ARM64 `save_reg` (`0xd0..=0xd3`): index 11 (`X30`) is valid; index 12 (`0xd3 0x00`) must error.
    {
        let output = emit_frame(
            NativeTarget::windows_arm64(),
            32,
            arm64_lr_frame(32, 24, vec![16]),
        )
        .expect("emit arm64 image");
        assert!(read_pe_function_frames(&output.bytes).is_ok());

        let mut bad = output.bytes.to_vec();
        let (dir_rva, _) = exception_directory(&bad);
        let row = file_offset(&bad, dir_rva);
        let xdata = file_offset(&bad, u32_at(&bad, row + 4));
        // Header (4 bytes) + 1 epilogue scope (4 bytes) = code bytes start at xdata + 8.
        // First code is `save_reg lr @24` = `[0xd2, 0xc3]` (index = 11). Mutate to index 12 (`0xd3, 0x03`).
        assert_eq!(bad[xdata + 8], 0xd2);
        bad[xdata + 8] = 0xd3;
        bad[xdata + 9] = 0x03;
        let err = read_pe_function_frames(&bad).expect_err("save_reg index 12 must be rejected");
        assert!(err.contains("save_reg index 12"), "unexpected error: {err}");
    }

    // 2. x64 chained `UNWIND_INFO`: inverted parent range (`parent_begin >= parent_end`) must reject cleanly.
    {
        let output = emit_frame(
            NativeTarget::windows_x64(),
            320,
            x64_frame(x64_probed_prologue(24, 0), Vec::new()),
        )
        .expect("emit chained x64 image");
        assert!(read_pe_function_frames(&output.bytes).is_ok());

        let mut inverted_parent = output.bytes.to_vec();
        assert_eq!(exception_directory(&inverted_parent).1, 2 * 12);
        let parent_off = second_x64_chained_parent_offset(&inverted_parent);
        let parent_end = u32_at(&inverted_parent, parent_off + 4);
        // Set parent_begin == parent_end (empty/inverted parent range).
        inverted_parent[parent_off..parent_off + 4].copy_from_slice(&parent_end.to_le_bytes());
        assert!(
            read_pe_function_frames(&inverted_parent).is_err(),
            "empty chained parent range must be rejected"
        );
    }

    // 3. Truncated image where a section header's `raw + raw_size` exceeds file length must return Err.
    {
        let output = emit_frame(
            NativeTarget::windows_x64(),
            32,
            x64_frame(vec![step(4, adjust(40))], Vec::new()),
        )
        .expect("emit x64 image");
        assert!(
            read_pe_function_frames(&output.bytes[..output.bytes.len() - 64]).is_err(),
            "truncated section backing bytes must return Err rather than panicking"
        );
    }
}

#[test]
fn x64_chained_rows_and_split_alloc_adjust_saved_register_offsets() {
    // 1. Push r12 and rbx in parent row 0, then allocate 64 pages across 3 chained
    //    rows and save rsi at the end. Parent pushes must shift by the child rows'
    //    stack allocations so every saved offset is relative to post-prologue RSP.
    let mut prologue = vec![
        step(2, push_reg(MachineRegister::X86R12)),
        step(3, push_reg(MachineRegister::X86Rbx)),
    ];
    prologue.extend(x64_probed_prologue(64, 3));
    prologue.push(step(715, saved(MachineRegister::X86Rsi, 262_136)));
    let output = emit_frame(
        NativeTarget::windows_x64(),
        800,
        x64_frame(prologue, Vec::new()),
    )
    .expect("emit chained x64 image with pushed registers");
    assert_eq!(
        exception_directory(&output.bytes).1,
        3 * 12,
        "715 prologue bytes span three chained rows"
    );
    assert_eq!(
        read_pe_function_frames(&output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1010 + 800,
            frame_bytes: 262_160,
            saved: vec![
                (MachineRegister::X86Rbx, 262_144),
                (MachineRegister::X86Rsi, 262_136),
                (MachineRegister::X86R12, 262_152),
            ],
            epilogue_offsets: Vec::new(),
        }]
    );

    // 2. Single-row split allocation: save rbx and xmm6 before a second stack
    //    allocation. Unwinding adds the later 4096-byte allocation before reloading
    //    both saves, so their post-prologue RSP offsets shift by +4096.
    let split_frame = x64_frame(
        vec![
            step(4, adjust(32)),
            step(9, saved(MachineRegister::X86Rbx, 8)),
            step(14, saved(MachineRegister::X86Xmm(6), 16)),
            step(21, adjust(4_096)),
        ],
        Vec::new(),
    );
    let split_output = emit_frame(NativeTarget::windows_x64(), 64, split_frame)
        .expect("emit split-alloc x64 image");
    assert_eq!(
        read_pe_function_frames(&split_output.bytes).unwrap(),
        [PeFunctionFrame {
            begin_rva: 0x1010,
            end_rva: 0x1050,
            frame_bytes: 4_128,
            saved: vec![
                (MachineRegister::X86Rbx, 4_104),
                (MachineRegister::X86Xmm(6), 4_112),
            ],
            epilogue_offsets: Vec::new(),
        }]
    );
}

#[test]
fn x64_and_arm64_reject_unsorted_out_of_bounds_and_misaligned_prologues() {
    // 1. Unsorted and past-end x64 prologue steps must return Err rather than underflowing.
    for bad_prologue in [
        vec![
            step(12, adjust(32)),
            step(4, saved(MachineRegister::X86Rbx, 8)),
        ],
        vec![step(40, adjust(32))],
    ] {
        let err = emit_frame(
            NativeTarget::windows_x64(),
            32,
            x64_frame(bad_prologue, Vec::new()),
        )
        .unwrap_err();
        assert!(
            err.message.contains("out-of-order or out-of-bounds"),
            "{err:?}"
        );
    }

    // 2. ARM64 function starting off a 4-byte boundary must be rejected (positive twin at 16 succeeds).
    let arm64_frame = arm64_lr_frame(32, 24, vec![16]);
    let mut misaligned = image_with(NativeTarget::windows_arm64(), 32, arm64_frame.clone());
    misaligned.memory.text.resize(64, 0);
    let symbol_handle = misaligned.function_unwinds[0].symbol;
    misaligned
        .symbol_table
        .symbols
        .get_mut(symbol_handle)
        .offset = 18;
    let err = emit_default_pe(misaligned).unwrap_err();
    assert!(err.message.contains("4-byte boundary"), "{err:?}");

    let aligned = emit_frame(NativeTarget::windows_arm64(), 32, arm64_frame)
        .expect("aligned ARM64 function emits");
    assert!(read_pe_function_frames(&aligned.bytes).is_ok());
}

#[test]
fn unwind_emitter_and_reader_validate_text_bounds_optional_header_and_chained_parent_info() {
    // 1. Unwind emitter rejects a function symbol whose offset + size exceeds .text.
    let mut past_text = image_with(
        NativeTarget::windows_x64(),
        32,
        x64_frame(vec![step(4, adjust(32))], Vec::new()),
    );
    let symbol = past_text.function_unwinds[0].symbol;
    past_text.symbol_table.symbols.get_mut(symbol).size = 64;
    assert!(emit_default_pe(past_text).is_err());

    // 2. Reader rejects non-PE32+ optional magic, truncated optional header, and omitted directory 3.
    let chained = emit_frame(
        NativeTarget::windows_x64(),
        320,
        x64_frame(x64_probed_prologue(24, 0), Vec::new()),
    )
    .expect("emit chained x64 image");
    assert!(read_pe_function_frames(&chained.bytes).is_ok());

    let pe_offset = u32_at(&chained.bytes, 0x3c) as usize;
    let optional_header = pe_offset + 24;
    for (patch_offset, patch_bytes) in [
        (optional_header, 0x010bu16.to_le_bytes().as_slice()),
        (pe_offset + 20, 128u16.to_le_bytes().as_slice()),
        (optional_header + 108, 3u32.to_le_bytes().as_slice()),
    ] {
        let mut mutated = chained.bytes.to_vec();
        mutated[patch_offset..patch_offset + patch_bytes.len()].copy_from_slice(patch_bytes);
        assert!(read_pe_function_frames(&mutated).is_err());
    }

    // 3. Reader rejects chained UNWIND_INFO whose parent UNWIND_INFO RVA does not match the preceding row.
    let mut bad_parent_info = chained.bytes.to_vec();
    let parent_off = second_x64_chained_parent_offset(&bad_parent_info);
    let mutated_info = u32_at(&bad_parent_info, parent_off + 8).wrapping_add(4);
    bad_parent_info[parent_off + 8..parent_off + 12].copy_from_slice(&mutated_info.to_le_bytes());
    assert!(read_pe_function_frames(&bad_parent_info).is_err());
}

#[test]
fn parallel_unwind_preserves_chains_and_first_refusal() {
    use super::{PeIsa, build_unwind_tables};
    for (target, isa, frame) in [
        (
            NativeTarget::windows_x64(),
            PeIsa::X86_64,
            x64_frame(x64_probed_prologue(30, 0), vec![]),
        ),
        (
            NativeTarget::windows_arm64(),
            PeIsa::Aarch64,
            arm64_lr_frame(32, 16, vec![496]),
        ),
    ] {
        let mut image = image_with(target, 512, frame.clone());
        for index in 1..64 {
            let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: "next".into(),
                section: FinalImageSection::Text,
                offset: 16 + index * 512,
                size: 512,
                kind: SymbolKind::Function,
            });
            image.function_unwinds.push(FinalFunctionUnwind {
                symbol,
                frame: frame.clone(),
            });
        }
        image.memory.text.resize(16 + 64 * 512, 0);
        let encode = |image: &FinalImage, workers| {
            image::worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    build_unwind_tables(image, isa, 0x4000)
                        .map(|tables| {
                            (tables.bytes, tables.directory_offset, tables.directory_size)
                        })
                        .map_err(|error| format!("{error:?}"))
                })
        };
        let serial = encode(&image, 1).unwrap();
        assert_eq!(serial, encode(&image, 16).unwrap());
        match isa {
            PeIsa::Aarch64 => image.function_unwinds[33].frame.epilogue_offsets[0] = 600,
            PeIsa::X86_64 => image.function_unwinds[33].frame.prologue[0].end_offset = 600,
        }
        assert_eq!(
            encode(&image, 1).unwrap_err(),
            encode(&image, 16).unwrap_err()
        );
    }
}
