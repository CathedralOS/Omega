use super::super::{Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint, enc};
use register_model::RegisterViewId;
use selected_instructions::{FloatResultPolicyForm, FloatResultPolicyKind, IeeeFloatFormat};
pub(crate) use target_aarch64::form_effects::float_result_policy::effects;

pub(crate) fn footprint(
    form: FloatResultPolicyForm,
    operands: &[RegisterViewId],
) -> Aarch64SelectedFormFootprint {
    let n = form.operand_count();
    Aarch64SelectedFormFootprint {
        register_reads: operands[..n].to_vec(),
        register_writes: operands[n..n + 1].to_vec(),
        writes_nzcv: true,
        encoded: effects(form),
    }
}

pub(crate) fn encode(form: FloatResultPolicyForm, regs: &[u8]) -> Result<Vec<u8>, Error> {
    let inputs = form.operand_count();
    if regs.len() != inputs + 1 || regs.iter().any(|r| *r > 30) {
        return Err(Error::OperandCountMismatch);
    }
    let wide = form.format == IeeeFloatFormat::Binary64;
    let (frac, exp) = if wide { (52_u8, 11_u8) } else { (23, 8) };
    let exp_mask = (1_u16 << exp) - 1;
    let res = regs[inputs];
    let mut w = Vec::with_capacity(20);
    for (i, &g) in regs[..inputs].iter().enumerate() {
        w.push(enc::fmov_to_v(wide, 16 + i as u8, g));
    }
    if form.policy == FloatResultPolicyKind::Trapping {
        w.extend([
            enc::fmov_to_g(wide, res, 16),
            enc::ubfm(wide, res, res, frac, frac + exp - 1),
            enc::cmp_imm(wide, res, exp_mask),
            enc::b_cond(enc::NE, 2),
            enc::BRK_0,
            enc::fmov_to_g(wide, res, 16),
        ]);
    } else {
        let mut patches = Vec::with_capacity(3);
        w.extend([
            enc::fmov_to_g(wide, res, 16),
            enc::ubfm(wide, res, res, 0, 7),
            enc::cmp_imm(wide, res, 0),
        ]);
        patches.push((w.len(), enc::EQ));
        w.push(0);
        for (first, count, imm) in [(frac, exp, exp_mask), (0, frac, 0)] {
            w.extend([
                enc::fmov_to_g(wide, res, 17),
                enc::ubfm(wide, res, res, first, first + count - 1),
                enc::cmp_imm(wide, res, imm),
            ]);
            patches.push((w.len(), enc::NE));
            w.push(0);
        }
        w.extend([
            enc::fmov_to_g(wide, res, 17),
            enc::rri12(if wide { 0xd100_0000 } else { 0x5100_0000 }, res, res, 1),
            enc::b(2),
        ]);
        let retain_raw = w.len();
        w.push(enc::fmov_to_g(wide, res, 17));
        for (pos, cond) in patches {
            w[pos] = enc::b_cond(cond, (retain_raw - pos) as i32);
        }
    }
    Ok(enc::to_bytes(&w))
}
