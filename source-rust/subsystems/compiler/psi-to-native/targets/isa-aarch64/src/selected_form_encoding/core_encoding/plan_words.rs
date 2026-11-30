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

pub(in crate::selected_form_encoding) fn assemble<Label: Copy + Eq>(
    plan: &[(Option<Label>, Step<Label>)],
) -> Result<Vec<u8>, Error> {
    let labels: Vec<(Label, usize)> = plan
        .iter()
        .enumerate()
        .filter_map(|(i, (lbl, _))| lbl.map(|l| (l, i)))
        .collect();
    let rel = |pos: usize, label: Label, bits: u32| -> Result<i32, Error> {
        let target = labels
            .iter()
            .find(|(l, _)| *l == label)
            .map(|(_, i)| *i)
            .expect("plan defines every branch label");
        let disp = target as i64 - pos as i64;
        let limit = 1_i64 << (bits - 1);
        if !(-limit..limit).contains(&disp) {
            return Err(if bits == 26 {
                Error::BranchDisplacementOutsideImm26
            } else {
                Error::BranchDisplacementOutsideImm19
            });
        }
        Ok(disp as i32)
    };
    let mut bytes = Vec::with_capacity(plan.len() * 4);
    for (pos, &(_, step)) in plan.iter().enumerate() {
        let word = match step {
            Step::Zero(rd) => enc::movz(rd, 0, 0),
            Step::One(rd) => enc::movz(rd, 1, 0),
            Step::Cbz(rt, lbl) => enc::cbz(rt, rel(pos, lbl, 19)?),
            Step::Tbnz7(rt, lbl) => {
                0x3738_0000 | (((rel(pos, lbl, 14)? as u32) & 0x3fff) << 5) | u32::from(rt)
            }
            Step::LdrbReg(rd, rn, rm) => enc::rrr(0x3860_6800, rd, rn, rm),
            Step::AddImm(rd, rn, imm) => enc::rri12(0x9100_0000, rd, rn, imm),
            Step::CmpReg(rn, rm) => enc::cmp_reg(rn, rm),
            Step::CmpImm(rn, imm) => enc::cmp_imm(true, rn, imm),
            Step::BCond(cond, lbl) => enc::b_cond(cond, rel(pos, lbl, 19)?),
            Step::B(lbl) => enc::b(rel(pos, lbl, 26)?),
        };
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    Ok(bytes)
}
