// Decodes and validates generated AArch64 entry and frame-transport instruction words from raw bytes.

use calling_conventions::{
    GeneratedEntryControl as Control, GeneratedEntryEvidence, GeneratedEntryInstruction,
    MachineRegister as Register, MachineState as State, MachineStateSet, RegisterSet,
    StateEffectsEvidence,
};

#[derive(Default)]
struct Effects {
    reads: Vec<Register>, // GPR/SIMD registers read; x31 is routed to SP or dropped as XZR
    writes: Vec<Register>, // GPR/SIMD registers written; x31 is routed to SP or dropped as XZR
    used: MachineStateSet, // Architectural state read (e.g., StackPointer)
    clobbered: MachineStateSet, // Architectural state modified (SP, IP, or NZCV flags)
}
impl Effects {
    fn read(&mut self, register: u8, stack: bool, vector: bool) {
        if vector {
            self.reads.push(Register::Aarch64V(register));
        } else if register != 31 {
            self.reads.push(Register::Aarch64X(register));
        } else if stack {
            self.used = self.used.union(MachineStateSet::new([State::StackPointer]));
        }
    }
    fn write(&mut self, register: u8, stack: bool, vector: bool) {
        if vector {
            self.writes.push(Register::Aarch64V(register));
        } else if register != 31 {
            self.writes.push(Register::Aarch64X(register));
        } else if stack {
            self.clobbered = self
                .clobbered
                .union(MachineStateSet::new([State::StackPointer]));
        }
    }
    fn clobber_state(&mut self, state: State) {
        self.clobbered = self.clobbered.union(MachineStateSet::new([state]));
    }
    fn finish(self) -> StateEffectsEvidence {
        StateEffectsEvidence::new(
            RegisterSet::new(self.reads),
            RegisterSet::new(self.writes),
            self.used,
            self.clobbered,
        )
    }
}

fn instruction(word: u32, offset: u32) -> Result<(Effects, Control), String> {
    let mut effects = Effects::default();
    let mut control = Control::FallThrough;
    let source = ((word >> 5) & 31) as u8;
    let destination = (word & 31) as u8;
    if word.to_le_bytes() == crate::ORDINARY_RETURN_BYTES {
        effects.read(30, false, false);
        effects.clobber_state(State::InstructionPointer);
        control = Control::Return;
    } else if word & 0xfc00_0000 == 0x9400_0000 {
        effects.write(30, false, false);
        effects.clobber_state(State::InstructionPointer);
        control = Control::Call {
            field_byte_offset: offset,
        };
    } else if word == 0xd503_201f {
    } else if word >> 31 == 1 && word & 0x1f80_0000 == 0x1100_0000 {
        // 64-bit ADD/SUB immediate: Rd=31 means SP when not setting flags, and XZR (discard) when setting flags.
        let sets_flags = word & (1 << 29) != 0;
        effects.read(source, true, false);
        effects.write(destination, !sets_flags, false);
        if sets_flags {
            effects.clobber_state(State::Flags);
        }
    } else if source == 31
        && matches!(
            word & 0xffe0_0000,
            0xa900_0000 | 0xa940_0000 | 0x6d00_0000 | 0x6d40_0000
        )
    {
        // Frame STP/LDP uses SP without writeback. The mask includes the
        // sign bit of imm7 so only offsets from 0 through 504 are admitted.
        let vector = word & (1 << 26) != 0;
        let load = word & (1 << 22) != 0;
        let second = ((word >> 10) & 31) as u8;
        if load && destination == second {
            return Err("generated AArch64 load pair has overlapping destinations".into());
        }
        effects.read(source, true, false);
        for register in [destination, second] {
            if load {
                effects.write(register, false, vector);
            } else {
                effects.read(register, false, vector);
            }
        }
    } else if matches!(
        word & 0xffc0_0000,
        0x3900_0000
            | 0x3940_0000
            | 0x7900_0000
            | 0x7940_0000
            | 0xb900_0000
            | 0xb940_0000
            | 0xf900_0000
            | 0xf940_0000
            | 0xbd00_0000
            | 0xbd40_0000
            | 0xfd00_0000
            | 0xfd40_0000
            | 0x3d80_0000
            | 0x3dc0_0000
    ) {
        let vector = word & (1 << 26) != 0;
        let load = word & (1 << 22) != 0;
        effects.read(source, true, false);
        if load {
            effects.write(destination, false, vector);
        } else {
            effects.read(destination, false, vector);
        }
    } else if word >> 31 == 1
        && matches!(word & 0x7f80_0000, 0x1280_0000 | 0x5280_0000 | 0x7280_0000)
    {
        // MOVK (0x7280_0000) preserves the other 48 bits of Rd, so it reads Rd before writing it.
        if word & 0x7f80_0000 == 0x7280_0000 {
            effects.read(destination, false, false);
        }
        effects.write(destination, false, false);
    } else if word >> 31 == 1
        && word & 0x7f80_0000 == 0x1200_0000
        && source != 31
        && destination != 31
        && valid_logical_immediate(word)
    {
        effects.read(source, false, false);
        effects.write(destination, false, false);
    } else if word & 0xffe0_ffe0 == 0xaa00_03e0 {
        effects.read(((word >> 16) & 31) as u8, false, false);
        effects.write(destination, false, false);
    } else if word & 0xbfe0_fc00 == 0x8b20_6000 {
        // 64-bit ADD/SUB (extended register, UXTX #0): `Rn` and `Rd` accept `SP`; `Rm` is a GPR.
        effects.read(source, true, false);
        effects.read(((word >> 16) & 31) as u8, false, false);
        effects.write(destination, true, false);
    } else if word & 0xffff_ffe0 == 0xd53b_4400 && destination != 31 {
        // `mrs x<rd>, fpcr` saves FPCR into GPR `rd` (`xzr` is rejected).
        effects.write(destination, false, false);
    } else if word & 0xffff_ffe0 == 0xd51b_4400 {
        // `msr fpcr, x<rt>` installs FPCR from GPR `rt` (or `xzr` for canonical 0).
        effects.read(destination, false, false);
    } else if word & 0xff00_0000 == 0xb400_0000 && destination != 31 {
        // 64-bit `cbz x<rt>, imm19`: conditional branch used to skip serializing `msr fpcr`
        // when caller FPCR is already canonical zero.
        effects.read(destination, false, false);
        effects.clobber_state(State::InstructionPointer);
        let disp = (((word >> 5) & 0x7_ffff) << 13) as i32 >> 11;
        control = Control::Branch {
            target_byte_offset: i64::from(offset) + i64::from(disp),
            conditional: true,
        };
    } else {
        return Err(format!(
            "unsupported generated AArch64 instruction {word:08x}"
        ));
    }
    Ok((effects, control))
}

// Rejects reserved A64 logical-immediate N:imms encodings (element size < 2 or all-ones imms).
fn valid_logical_immediate(word: u32) -> bool {
    let imms = (word >> 10) & 63;
    let size_encoding = ((word >> 16) & 64) | (!imms & 63);
    if size_encoding < 2 {
        return false;
    }
    let length = 31 - size_encoding.leading_zeros();
    let levels = (1 << length) - 1;
    imms & levels != levels
}

pub fn decode_aarch64_generated_entry(
    bytes: &[u8],
    body_call_field: Option<u32>,
) -> Result<GeneratedEntryEvidence, String> {
    if !bytes.len().is_multiple_of(4) {
        return Err("generated AArch64 entry has a partial instruction word".into());
    }
    let mut rows = Vec::with_capacity(bytes.len() / 4);
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let offset = u32::try_from(index * 4).map_err(|_| "generated AArch64 entry exceeds u32")?;
        let (effects, mut control) =
            instruction(u32::from_le_bytes(*word), offset).map_err(|reason| {
                format!("generated AArch64 instruction at byte {offset}: {reason}")
            })?;
        if let Control::Call { field_byte_offset } = control
            && Some(field_byte_offset) != body_call_field
        {
            let word = u32::from_le_bytes(*word);
            // Sign-extend the 26-bit word displacement of BL and scale by 4 bytes (`<< 6 >> 4`).
            let displacement = ((word & 0x03ff_ffff) << 6) as i32 >> 4;
            control = Control::LocalCall {
                target_byte_offset: i64::from(offset) + i64::from(displacement),
            };
        }
        rows.push(GeneratedEntryInstruction {
            byte_offset: offset,
            byte_count: 4,
            effects: effects.finish(),
            control,
        });
    }
    GeneratedEntryEvidence::from_target_instructions(bytes.len(), rows, body_call_field)
        .map_err(str::to_owned)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_link_uses_link_register_and_ip_without_inventing_stack_use() {
        let evidence =
            decode_aarch64_generated_entry(&0x9400_0000u32.to_le_bytes(), Some(0)).unwrap();
        assert!(
            evidence
                .effects
                .registers()
                .as_slice()
                .contains(&Register::Aarch64X(30))
        );
        assert!(
            evidence
                .effects
                .machine_state()
                .contains_all(MachineStateSet::new([State::InstructionPointer]))
        );
        assert!(
            !evidence
                .effects
                .machine_state()
                .contains_all(MachineStateSet::new([State::StackPointer]))
        );
    }

    #[test]
    fn frame_pairs_transfer_both_registers_without_changing_sp() {
        let stack = MachineStateSet::new([State::StackPointer]);
        for (store, load, registers) in [
            (
                0xa900_53f3u32,
                0xa940_53f3u32,
                [Register::Aarch64X(19), Register::Aarch64X(20)],
            ),
            (
                0x6d03_a7e8,
                0x6d43_a7e8,
                [Register::Aarch64V(8), Register::Aarch64V(9)],
            ),
            (
                0xa91f_fbfd,
                0xa95f_fbfd,
                [Register::Aarch64X(29), Register::Aarch64X(30)],
            ),
        ] {
            let save = decode_aarch64_generated_entry(&store.to_le_bytes(), None).unwrap();
            let restore = decode_aarch64_generated_entry(&load.to_le_bytes(), None).unwrap();
            assert_eq!(save.effects.registers_read().as_slice(), registers);
            assert!(save.effects.registers().as_slice().is_empty());
            assert_eq!(restore.effects.registers().as_slice(), registers);
            assert!(restore.effects.registers_read().as_slice().is_empty());
            for entry in [save, restore] {
                assert_eq!(entry.instructions[0].control, Control::FallThrough);
                assert!(entry.effects.machine_state().contains_all(stack));
                assert!(!entry.effects.clobbered_state().contains_all(stack));
            }
        }
    }

    #[test]
    fn frame_pairs_reject_other_addressing_modes_widths_and_overlapping_loads() {
        for word in [
            0xa900_5013u32, // base x0
            0xa93f_d3f3,    // negative offset
            0xa981_53f3,    // pre-indexed store
            0xa8c1_53f3,    // post-indexed load
            0x2900_53f3,    // W pair
            0xad00_27e8,    // Q pair
            0xa940_4ff3,    // ldp x19, x19, [sp]
            0x6d40_23e8,    // ldp d8, d8, [sp]
        ] {
            assert!(
                decode_aarch64_generated_entry(&word.to_le_bytes(), None).is_err(),
                "{word:08x}"
            );
        }
    }

    #[test]
    fn reserved_and_other_instruction_classes_do_not_acquire_entry_authority() {
        for word in [0x9180_0000u32, 0x9200_fc00] {
            assert!(decode_aarch64_generated_entry(&word.to_le_bytes(), None).is_err());
        }
        assert!(decode_aarch64_generated_entry(&0x927c_ec00u32.to_le_bytes(), None).is_ok());
        let stack = decode_aarch64_generated_entry(&0xd100_43ffu32.to_le_bytes(), None).unwrap();
        assert!(
            stack
                .effects
                .clobbered_state()
                .contains_all(MachineStateSet::new([State::StackPointer]))
        );
        assert!(
            !stack
                .effects
                .clobbered_state()
                .contains_all(MachineStateSet::new([State::Flags]))
        );
        assert!(decode_aarch64_generated_entry(&[0, 0, 0], None).is_err());
    }

    #[test]
    fn floating_control_fpcr_decodes_mrs_msr_and_rejects_xzr_read_or_other_sysregs() {
        // `mrs x9, fpcr` (`0xd53b_4409`), `msr fpcr, xzr` (`0xd51b_441f`), `msr fpcr, x9` (`0xd51b_4409`).
        let save = decode_aarch64_generated_entry(&0xd53b_4409u32.to_le_bytes(), None).unwrap();
        assert_eq!(
            save.effects.registers().as_slice(),
            &[Register::Aarch64X(9)]
        );
        assert!(save.effects.registers_read().as_slice().is_empty());

        let canonical =
            decode_aarch64_generated_entry(&0xd51b_441fu32.to_le_bytes(), None).unwrap();
        assert!(canonical.effects.registers().as_slice().is_empty());
        assert!(canonical.effects.registers_read().as_slice().is_empty());

        let restore = decode_aarch64_generated_entry(&0xd51b_4409u32.to_le_bytes(), None).unwrap();
        assert!(restore.effects.registers().as_slice().is_empty());
        assert_eq!(
            restore.effects.registers_read().as_slice(),
            &[Register::Aarch64X(9)]
        );

        // `mrs xzr, fpcr` and non-FPCR system registers (`fpsr` = `0xd53b_4429`) must be rejected.
        for rejected in [0xd53b_441fu32, 0xd53b_4429, 0xd51b_4429] {
            assert!(
                decode_aarch64_generated_entry(&rejected.to_le_bytes(), None).is_err(),
                "{rejected:08x}"
            );
        }

        // `cbz x9, +8` (`0xb400_0049`) skipping `msr fpcr, xzr` (`0xd51b_441f`) to `nop` (`0xd503_201f`).
        let mut guarded = Vec::new();
        guarded.extend_from_slice(&0xb400_0049u32.to_le_bytes());
        guarded.extend_from_slice(&0xd51b_441fu32.to_le_bytes());
        guarded.extend_from_slice(&0xd503_201fu32.to_le_bytes());
        let guarded_ev = decode_aarch64_generated_entry(&guarded, None).unwrap();
        assert!(
            guarded_ev
                .effects
                .registers_read()
                .as_slice()
                .contains(&Register::Aarch64X(9))
        );
        assert!(
            decode_aarch64_generated_entry(&0xb400_005fu32.to_le_bytes(), None).is_err(),
            "cbz xzr must be rejected"
        );
    }
}
