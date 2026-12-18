// Small symbolic-label word assembler for multi-word AArch64 selected forms
// with internal branches (such as byte-sequence loops).

use super::super::{Aarch64SelectedFormEncodingError as Error, enc};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::selected_form_encoding) enum Step<Label> {
    Zero(u8),
    One(u8),
    Cbz(u8, Label),
    Tbnz7(u8, Label),
    LdrbReg(u8, u8, u8),
    AddImm(u8, u8, u16),
    CmpReg(u8, u8),
    CmpImm(u8, u16),
    BCond(u8, Label),
    B(Label),
}

// Assemble a linear sequence of `Step`s into little-endian AArch64 words,
// resolving each symbolic `Label` to a signed instruction-word displacement
// checked against its encoding width (14-bit `tbnz`, 19-bit `cbz`/`b.cond`,
// 26-bit `b`).
pub(in crate::selected_form_encoding) fn assemble<Label: Copy + Eq>(
    plan: &[(Option<Label>, Step<Label>)],
) -> Result<Vec<u8>, Error> {
    let branch_displacement =
        |instruction_word_index: usize, label: Label, bits: u32| -> Result<i32, Error> {
            let target_word_index = plan
                .iter()
                .position(|(step_label, _)| *step_label == Some(label))
                .expect("plan defines every branch label");
            let displacement_words = target_word_index as i64 - instruction_word_index as i64;
            let limit = 1_i64 << (bits - 1);
            if !(-limit..limit).contains(&displacement_words) {
                return Err(if bits == 26 {
                    Error::BranchDisplacementOutsideImm26
                } else {
                    Error::BranchDisplacementOutsideImm19
                });
            }
            Ok(displacement_words as i32)
        };
    let mut bytes = Vec::with_capacity(plan.len() * 4);
    for (instruction_word_index, &(_, step)) in plan.iter().enumerate() {
        let word = match step {
            Step::Zero(rd) => enc::movz(rd, 0, 0),
            Step::One(rd) => enc::movz(rd, 1, 0),
            Step::Cbz(rt, label) => {
                enc::cbz(rt, branch_displacement(instruction_word_index, label, 19)?)
            }
            Step::Tbnz7(rt, label) => {
                0x3738_0000
                    | (((branch_displacement(instruction_word_index, label, 14)? as u32) & 0x3fff)
                        << 5)
                    | u32::from(rt)
            }
            Step::LdrbReg(rd, rn, rm) => enc::rrr(0x3860_6800, rd, rn, rm),
            Step::AddImm(rd, rn, imm) => enc::rri12(0x9100_0000, rd, rn, imm),
            Step::CmpReg(rn, rm) => enc::cmp_reg(rn, rm),
            Step::CmpImm(rn, imm) => enc::cmp_imm(true, rn, imm),
            Step::BCond(cond, label) => enc::b_cond(
                cond,
                branch_displacement(instruction_word_index, label, 19)?,
            ),
            Step::B(label) => enc::b(branch_displacement(instruction_word_index, label, 26)?),
        };
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    Ok(bytes)
}
