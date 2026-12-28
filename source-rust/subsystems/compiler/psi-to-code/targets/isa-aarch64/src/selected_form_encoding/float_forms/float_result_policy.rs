// Encodes AArch64 post-operation float result policy checks: trapping on
// non-finite results (`brk #0`) or clamping infinities down to finite extremes.
use super::super::{Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint, enc};
use register_model::RegisterViewId;
use selected_instructions::{FloatResultPolicyForm, FloatResultPolicyKind, IeeeFloatFormat};
pub(crate) use target_aarch64::form_effects::float_result_policy::effects;

pub(crate) fn footprint(
    form: FloatResultPolicyForm,
    operands: &[RegisterViewId],
) -> Aarch64SelectedFormFootprint {
    let input_count = form.operand_count();
    Aarch64SelectedFormFootprint {
        register_reads: operands[..input_count].to_vec(),
        register_writes: operands[input_count..input_count + 1].to_vec(),
        writes_nzcv: true,
        encoded: effects(form),
    }
}

pub(crate) fn encode(form: FloatResultPolicyForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    let inputs = form.operand_count();
    if registers.len() != inputs + 1 || registers.iter().any(|register| *register > 30) {
        return Err(Error::OperandCountMismatch);
    }
    let wide = form.format == IeeeFloatFormat::Binary64;
    let (frac, exp) = if wide { (52_u8, 11_u8) } else { (23, 8) };
    let exp_mask = (1_u16 << exp) - 1;
    let result_register = registers[inputs];
    let mut words = enc::WordBuf::<20>::new();
    // Stage GPR inputs into scratch v16/v17 so we can inspect exponent and
    // fraction bits in `res` even when `res` aliases one of the input GPRs.
    for (index, &input_register) in registers[..inputs].iter().enumerate() {
        words.push(enc::fmov_to_v(wide, 16 + index as u8, input_register));
    }
    if form.policy == FloatResultPolicyKind::Trapping {
        words.extend_slice(&[
            enc::fmov_to_g(wide, result_register, 16),
            enc::ubfm(wide, result_register, result_register, frac, frac + exp - 1),
            enc::cmp_imm(wide, result_register, exp_mask),
            enc::b_cond(enc::NE, 2),
            enc::BRK_0,
            enc::fmov_to_g(wide, result_register, 16),
        ]);
    } else {
        words.extend_slice(&[
            enc::fmov_to_g(wide, result_register, 16),
            enc::ubfm(wide, result_register, result_register, 0, 7),
            enc::cmp_imm(wide, result_register, 0),
            enc::b_cond(enc::EQ, 12),
            enc::fmov_to_g(wide, result_register, 17),
            enc::ubfm(wide, result_register, result_register, frac, frac + exp - 1),
            enc::cmp_imm(wide, result_register, exp_mask),
            enc::b_cond(enc::NE, 8),
            enc::fmov_to_g(wide, result_register, 17),
            enc::ubfm(wide, result_register, result_register, 0, frac - 1),
            enc::cmp_imm(wide, result_register, 0),
            enc::b_cond(enc::NE, 4),
            // Decrementing an IEEE infinity (all-ones exponent, zero fraction)
            // by 1 ULP yields the largest finite float of the same sign.
            enc::fmov_to_g(wide, result_register, 17),
            enc::rri12(
                if wide { 0xd100_0000 } else { 0x5100_0000 },
                result_register,
                result_register,
                1,
            ),
            enc::b(2),
            enc::fmov_to_g(wide, result_register, 17),
        ]);
    }
    Ok(words.into_bytes())
}
