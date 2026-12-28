// Defines the labeled instruction micro-IR and emitters for x86-64 GDT/TSS
// preflight validation, task-register activation (`ltr`), segment reloads, and
// CPU-state checks.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Label {
    Refused,
    Resumed,
    ActRefused,
    ActDone,
    Done,
}

#[derive(Clone, Copy)]
pub(super) enum Step {
    Cs,
    Flags,
    Sgdt,
    WriteLimit,
    WriteBase,
    Lidt,
    ClearBusy,
    Stop,
    Selector(u8),
    Load {
        bits: u8,
        base: u8,
        off: u8,
        dst: u8,
    },
    Mov(u8, u8),
    Imm(u8, u32),
    Bin(u8, u8, u8),
    ImmOp(u8, u8, u32),
    Shift(u8, u8, u8),
    ReadCr4,
    Rdmsr,
    Wrmsr,
    LoadSeg(SegmentRegister, u8),
    ReadSeg(SegmentRegister, u8),
    Push(u8),
    Cont(u8, Label),
    Retf,
    Nop,
    Ltr,
    Str(u8),
    Br(u8, Label),
    End,
}

fn seg_code(segment_register: SegmentRegister) -> u8 {
    match segment_register {
        SegmentRegister::Extra => 0,
        SegmentRegister::Code => 1,
        SegmentRegister::Stack => 2,
        SegmentRegister::Data => 3,
        SegmentRegister::Fs => 4,
        SegmentRegister::Gs => 5,
    }
}

fn push_tss_base_check(
    stream: &mut Vec<(Option<Label>, Step)>,
    access_mask: Option<u32>,
    access_val: u32,
    flags_mask: Option<u32>,
) {
    use Step::*;
    let fail = Br(0x85, Label::Refused);
    stream.push((
        None,
        Load {
            bits: 8,
            base: 9,
            off: 5,
            dst: 0,
        },
    ));
    if let Some(mask) = access_mask {
        stream.push((None, ImmOp(4, 0, mask)));
    }
    stream.extend([(None, ImmOp(7, 0, access_val)), (None, fail)]);
    stream.push((
        None,
        Load {
            bits: 8,
            base: 9,
            off: 6,
            dst: 0,
        },
    ));
    if let Some(mask) = flags_mask {
        stream.push((None, ImmOp(4, 0, mask)));
    }
    stream.extend([
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (
            None,
            Load {
                bits: 16,
                base: 9,
                off: 0,
                dst: 0,
            },
        ),
        (None, ImmOp(7, 0, 103)),
        (None, fail),
        (
            None,
            Load {
                bits: 32,
                base: 9,
                off: 12,
                dst: 0,
            },
        ),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (
            None,
            Load {
                bits: 32,
                base: 9,
                off: 2,
                dst: 10,
            },
        ),
        (None, ImmOp(4, 10, 0x00ff_ffff)),
        (
            None,
            Load {
                bits: 8,
                base: 9,
                off: 7,
                dst: 11,
            },
        ),
        (None, Shift(4, 11, 24)),
        (None, Bin(0x09, 11, 10)),
        (
            None,
            Load {
                bits: 32,
                base: 9,
                off: 8,
                dst: 11,
            },
        ),
        (None, Shift(4, 11, 32)),
        (None, Bin(0x09, 11, 10)),
        (None, Bin(0x39, 6, 10)),
        (None, fail),
    ]);
}

// Verifies ring-0 privilege (`cs & 3 == 0`), interrupts masked (`RFLAGS.IF == 0`),
// optionally CET disabled (`CR4.CET == 0` before `retfq`), live `sgdt` base/limit
// agreement with the caller's GDT, and an in-bounds non-null selector.
fn preflight(desc_bytes: u32, canonical_sel: bool, reject_cet: bool) -> Vec<(Option<Label>, Step)> {
    use Step::*;
    let fail = Br(0x85, Label::Refused);
    let mut stream = vec![
        (None, Cs),
        (None, ImmOp(4, 0, 3)),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (None, Flags),
        (None, ImmOp(4, 0, 0x200)),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
    ];
    if reject_cet {
        stream.extend([
            (None, ReadCr4),
            (None, ImmOp(4, 0, 1 << 23)),
            (None, ImmOp(7, 0, 0)),
            (None, fail),
        ]);
    }
    stream.extend([
        (None, Sgdt),
        (
            None,
            Load {
                bits: 16,
                base: 1,
                off: 0,
                dst: 0,
            },
        ),
        (None, ImmOp(0, 0, 1)),
        (None, Bin(0x39, 8, 0)),
        (None, fail),
        (
            None,
            Load {
                bits: 64,
                base: 1,
                off: 2,
                dst: 0,
            },
        ),
        (None, Bin(0x39, 7, 0)),
        (None, fail),
        (None, Selector(9)),
        (None, Mov(9, 0)),
        (None, ImmOp(4, 0, if canonical_sel { 7 } else { 4 })),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (None, ImmOp(4, 9, 0xffff_fff8)),
        (None, ImmOp(7, 9, 0)),
        (None, Br(0x84, Label::Refused)),
        (None, Mov(9, 0)),
        (None, ImmOp(0, 0, desc_bytes)),
        (None, Bin(0x39, 8, 0)),
        (None, Br(0x87, Label::Refused)),
        (None, Bin(0x01, 7, 9)),
    ]);
    stream
}

pub(super) fn activation() -> Vec<(Option<Label>, Step)> {
    use Step::*;
    let mut stream = preflight(16, false, false);
    push_tss_base_check(&mut stream, Some(0x9f), 0x89, Some(0xef));
    stream.extend([
        (None, Ltr),
        (None, Imm(0, 1)),
        (None, Br(0xe9, Label::Done)),
        (Some(Label::Refused), Imm(0, 0)),
        (Some(Label::Done), End),
    ]);
    stream
}

fn reload(kind: SegmentReload) -> Vec<(Option<Label>, Step)> {
    use Step::*;
    let mut stream = preflight(8, true, kind == SegmentReload::Code);
    let (m5, v5, m6, v6) = match kind {
        SegmentReload::Code => (0xf8, 0x98, 0x60, 0x20),
        SegmentReload::Data => (0xfa, 0x92, 0x20, 0x00),
    };
    stream.extend([
        (
            None,
            Load {
                bits: 8,
                base: 9,
                off: 5,
                dst: 0,
            },
        ),
        (None, ImmOp(4, 0, m5)),
        (None, ImmOp(7, 0, v5)),
        (None, Br(0x85, Label::Refused)),
        (
            None,
            Load {
                bits: 8,
                base: 9,
                off: 6,
                dst: 0,
            },
        ),
        (None, ImmOp(4, 0, m6)),
        (None, ImmOp(7, 0, v6)),
        (None, Br(0x85, Label::Refused)),
    ]);
    match kind {
        SegmentReload::Code => stream.extend([
            (None, Selector(10)),
            (None, Push(10)),
            (None, Cont(10, Label::Resumed)),
            (None, Push(10)),
            (None, Retf),
        ]),
        SegmentReload::Data => {
            stream.push((None, Mov(2, 8)));
            // Save `IA32_FS_BASE` (`0xc000_0100`) and `IA32_GS_BASE` (`0xc000_0101`)
            // because loading a null selector into `fs`/`gs` zeroes the hidden
            // 64-bit base register on x86-64.
            for (msr, saved) in [(0xc000_0100, 10), (0xc000_0101, 11)] {
                stream.extend([
                    (None, Imm(1, msr)),
                    (None, Rdmsr),
                    (None, Mov(0, saved)),
                    (None, Shift(4, 2, 32)),
                    (None, Bin(0x09, 2, saved)),
                ]);
            }
            for register in [
                SegmentRegister::Data,
                SegmentRegister::Extra,
                SegmentRegister::Stack,
            ] {
                stream.push((None, LoadSeg(register, 8)));
            }
            stream.extend([(None, Nop), (None, Imm(0, 0))]);
            for register in [SegmentRegister::Fs, SegmentRegister::Gs] {
                stream.push((None, LoadSeg(register, 0)));
            }
            for (msr, saved) in [(0xc000_0100, 10), (0xc000_0101, 11)] {
                stream.extend([
                    (None, Imm(1, msr)),
                    (None, Mov(saved, 0)),
                    (None, Mov(saved, 2)),
                    (None, Shift(5, 2, 32)),
                    (None, Wrmsr),
                ]);
            }
        }
    }
    stream.extend([
        (Some(Label::Resumed), Imm(0, 1)),
        (None, Br(0xe9, Label::Done)),
        (Some(Label::Refused), Imm(0, 0)),
        (Some(Label::Done), End),
    ]);
    stream
}

pub(super) fn cpu_state_steps(gdt_bytes: u32, preserve_sel: bool) -> Vec<(Option<Label>, Step)> {
    use Step::*;
    let fail = Br(0x85, Label::Refused);
    let mut stream = vec![
        (None, Cs),
        (None, ImmOp(4, 0, 3)),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (None, Flags),
        (None, ImmOp(4, 0, 0x200)),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (None, Sgdt),
        (
            None,
            Load {
                bits: 16,
                base: 1,
                off: 0,
                dst: 0,
            },
        ),
        (None, ImmOp(7, 0, gdt_bytes - 1)),
        (None, fail),
        (
            None,
            Load {
                bits: 64,
                base: 1,
                off: 2,
                dst: 0,
            },
        ),
        (None, Bin(0x39, 7, 0)),
        (None, fail),
        (None, Str(9)),
        (None, Mov(9, 0)),
        (None, ImmOp(4, 0, 7)),
        (None, ImmOp(7, 0, 0)),
        (None, fail),
        (None, ImmOp(7, 9, 0)),
        (None, Br(0x84, Label::Refused)),
        (None, Mov(9, 0)),
        (None, ImmOp(0, 0, 16)),
        (None, ImmOp(7, 0, gdt_bytes)),
        (None, Br(0x87, Label::Refused)),
    ];
    if preserve_sel {
        stream.push((None, Mov(9, 2)));
    }
    stream.push((None, Bin(0x01, 7, 9)));
    push_tss_base_check(&mut stream, None, 0x8b, None);
    stream.extend([
        (None, Imm(0, 1)),
        (None, Br(0xe9, Label::Done)),
        (Some(Label::Refused), Imm(0, 0)),
        (Some(Label::Done), End),
    ]);
    stream
}

pub(super) fn emit(bytes: &mut Vec<u8>, step: Step, patches: &mut Vec<(usize, Label)>) {
    let rex_byte = |wide, reg, base| rex(wide, reg, 0, base);
    let rr = |reg, base| modrm(3, reg, base);
    match step {
        Step::ReadCr4 => bytes.extend([0x0f, 0x20, 0xe0]),
        Step::Rdmsr => bytes.extend([0x0f, 0x32]),
        Step::Wrmsr => bytes.extend([0x0f, 0x30]),
        Step::Nop => bytes.push(0x90),
        Step::Retf => bytes.extend([0x48, 0xcb]),
        Step::Push(reg) => {
            if reg >= 8 {
                bytes.push(0x41);
            }
            bytes.push(0x50 | (reg & 7));
        }
        Step::Cont(reg, lbl) => {
            bytes.extend([rex_byte(true, reg, 0), 0x8d, ((reg & 7) << 3) | 5]);
            patches.push((bytes.len(), lbl));
            bytes.extend([0; 4]);
        }
        Step::LoadSeg(seg, source) => {
            bytes.extend([rex_byte(false, 0, source), 0x8e, rr(seg_code(seg), source)])
        }
        Step::ReadSeg(seg, destination) => {
            bytes.extend([
                rex_byte(false, 0, destination),
                0x8c,
                rr(seg_code(seg), destination),
            ]);
            bytes.extend([
                rex_byte(false, destination, destination),
                0x0f,
                0xb7,
                rr(destination, destination),
            ]);
        }
        Step::Cs => bytes.extend([0x8c, 0xc8]),
        Step::Flags => bytes.extend([0x9c, 0x58]),
        Step::Sgdt => bytes.extend([0x0f, 0x01, 0x01]),
        Step::WriteLimit => bytes.extend([0x66, 0x89, 0x01]),
        Step::WriteBase => bytes.extend([0x48, 0x89, 0x79, 0x02]),
        Step::Lidt => bytes.extend([0x0f, 0x01, 0x19]),
        Step::ClearBusy => bytes.extend([0x41, 0x80, 0x61, 0x05, 0xfd]),
        Step::Stop => bytes.extend(crate::PRIVILEGED_STOP_BYTES),
        Step::Selector(destination) => bytes.extend([
            rex_byte(false, destination, 2),
            0x0f,
            0xb7,
            rr(destination, 2),
        ]),
        Step::Load {
            bits,
            base,
            off: byte_offset,
            dst: destination,
        } => {
            bytes.push(rex_byte(bits == 64, destination, base));
            match bits {
                8 => bytes.extend([0x0f, 0xb6]),
                16 => bytes.extend([0x0f, 0xb7]),
                _ => bytes.push(0x8b),
            }
            bytes.extend([modrm(1, destination, base), byte_offset]);
        }
        Step::Mov(source, destination) => bytes.extend([
            rex_byte(true, source, destination),
            0x89,
            rr(source, destination),
        ]),
        Step::Imm(reg, value) => {
            bytes.extend([rex_byte(false, 0, reg), 0xb8 | (reg & 7)]);
            bytes.extend(value.to_le_bytes());
        }
        Step::Bin(opcode, source, destination) => bytes.extend([
            rex_byte(true, source, destination),
            opcode,
            rr(source, destination),
        ]),
        Step::ImmOp(ext, reg, value) => {
            bytes.extend([rex_byte(true, 0, reg), 0x81, rr(ext, reg)]);
            bytes.extend(value.to_le_bytes());
        }
        Step::Shift(ext, reg, count) => {
            bytes.extend([rex_byte(true, 0, reg), 0xc1, rr(ext, reg), count])
        }
        Step::Ltr => bytes.extend([0x0f, 0x00, 0xda]),
        Step::Str(destination) => {
            bytes.extend([
                rex_byte(false, 0, destination),
                0x0f,
                0x00,
                rr(1, destination),
            ]);
            bytes.extend([
                rex_byte(false, destination, destination),
                0x0f,
                0xb7,
                rr(destination, destination),
            ]);
        }
        Step::Br(cc, lbl) => {
            if cc == 0xe9 {
                bytes.push(0xe9);
            } else {
                bytes.extend([0x0f, cc]);
            }
            patches.push((bytes.len(), lbl));
            bytes.extend([0; 4]);
        }
        Step::End => {}
    }
}

pub(super) fn encode(operation: Operation, registers: &[u8]) -> Result<Vec<u8>, Error> {
    match (operation, registers) {
        (Operation::SegmentReload(kind), [7, 2, 1, 8, 0]) => {
            assemble_labeled_stream(&reload(kind), emit)
        }
        (Operation::SegmentRead(seg), [destination]) if *destination < 16 && *destination != 4 => {
            let mut bytes = Vec::with_capacity(7);
            emit(
                &mut bytes,
                Step::ReadSeg(seg, *destination),
                &mut Vec::new(),
            );
            Ok(bytes)
        }
        (Operation::TaskRegisterActivate, [7, 6, 2, 1, 8, 0]) => {
            assemble_labeled_stream(&activation(), emit)
        }
        (Operation::TaskRegisterRead, [destination]) if *destination < 16 && *destination != 4 => {
            let mut bytes = Vec::with_capacity(8);
            emit(&mut bytes, Step::Str(*destination), &mut Vec::new());
            Ok(bytes)
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}
