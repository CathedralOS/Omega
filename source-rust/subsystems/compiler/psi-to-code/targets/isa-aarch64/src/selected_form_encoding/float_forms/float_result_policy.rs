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
    let mut w = enc::WordBuf::<20>::new();
    for (i, &g) in regs[..inputs].iter().enumerate() {
        w.push(enc::fmov_to_v(wide, 16 + i as u8, g));
    }
    if form.policy == FloatResultPolicyKind::Trapping {
        w.extend_slice(&[
            enc::fmov_to_g(wide, res, 16),
            enc::ubfm(wide, res, res, frac, frac + exp - 1),
            enc::cmp_imm(wide, res, exp_mask),
            enc::b_cond(enc::NE, 2),
            enc::BRK_0,
            enc::fmov_to_g(wide, res, 16),
        ]);
    } else {
        w.extend_slice(&[
            enc::fmov_to_g(wide, res, 16),
            enc::ubfm(wide, res, res, 0, 7),
            enc::cmp_imm(wide, res, 0),
            enc::b_cond(enc::EQ, 12),
            enc::fmov_to_g(wide, res, 17),
            enc::ubfm(wide, res, res, frac, frac + exp - 1),
            enc::cmp_imm(wide, res, exp_mask),
            enc::b_cond(enc::NE, 8),
            enc::fmov_to_g(wide, res, 17),
            enc::ubfm(wide, res, res, 0, frac - 1),
            enc::cmp_imm(wide, res, 0),
            enc::b_cond(enc::NE, 4),
            enc::fmov_to_g(wide, res, 17),
            enc::rri12(if wide { 0xd100_0000 } else { 0x5100_0000 }, res, res, 1),
            enc::b(2),
            enc::fmov_to_g(wide, res, 17),
        ]);
    }
    Ok(w.into_bytes())
}
