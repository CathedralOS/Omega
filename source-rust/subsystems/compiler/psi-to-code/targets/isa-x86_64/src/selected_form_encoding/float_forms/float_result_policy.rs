// Encodes and validates IEEE float result-policy enforcement (trap on non-finite, or clamp infinity to max finite).

use super::*;
pub(crate) use target_x86_64::form_effects::float_result_policy::effects;

pub(crate) fn footprint(
    form: FloatResultPolicyForm,
    operands: &[RegisterViewId],
) -> X86_64SelectedFormFootprint {
    let inputs = form.operand_count();
    X86_64SelectedFormFootprint {
        register_reads: operands[..inputs].to_vec(),
        register_writes: operands[inputs..inputs + 1].to_vec(),
        writes_rflags: true,
        encoded: effects(form),
    }
}

#[derive(Clone, Copy)]
enum Op {
    Xfer(bool, bool, u8, u8),
    Shift(bool, bool, u8, u8),
    Cmp(bool, u8, u32),
    Jcc(bool, i32),
    Jmp(i32),
    Sub1(bool, u8),
    Crash,
}

impl Op {
    const fn size(self) -> usize {
        match self {
            Self::Xfer(..) | Self::Jmp(_) => 5,
            Self::Shift(..) | Self::Sub1(..) => 4,
            Self::Cmp(..) => 7,
            Self::Jcc(..) => 6,
            Self::Crash => 2,
        }
    }
}

fn encode_bytes(form: FloatResultPolicyForm, registers: &[u8]) -> Vec<u8> {
    let wide = !form.is_binary32();
    let (frac, exp_mask) = if wide { (52u8, 2047u32) } else { (23, 255) };
    let inputs = form.operand_count();
    let destination_gpr = registers[inputs];
    // Stash every input GPR in scratch `xmm3`..`xmm(3 + inputs)` first so we can freely
    // clobber the destination GPR `g` during exponent/significand bit checks even if it aliases an input.
    let mut ops: Vec<Op> = registers[..inputs]
        .iter()
        .enumerate()
        .map(|(input_index, &source_gpr)| Op::Xfer(true, wide, 3 + input_index as u8, source_gpr))
        .collect();
    if form.can_trap() {
        // Shift out the sign bit and fraction to isolate the exponent; trap (`ud2`) if all-ones (NaN or Inf).
        ops.extend([
            Op::Xfer(false, wide, 3, destination_gpr),
            Op::Shift(true, wide, destination_gpr, 1),
            Op::Shift(false, wide, destination_gpr, frac + 1),
            Op::Cmp(wide, destination_gpr, exp_mask),
            Op::Jcc(false, 2),
            Op::Crash,
            Op::Xfer(false, wide, 3, destination_gpr),
        ]);
    } else {
        // Non-trapping clamp: `xmm3` holds the policy flag (low byte non-zero enables clamping) and
        // `xmm4` holds the candidate float. If enabled and the value is `±Inf` (all-ones exponent,
        // zero fraction), subtracting 1 from the raw bit pattern turns `±Inf` into `±MAX_FINITE`.
        let mut branches = Vec::with_capacity(3);
        let s1 = if wide { 56 } else { 24 };
        ops.extend([
            Op::Xfer(false, wide, 3, destination_gpr),
            Op::Shift(true, wide, destination_gpr, s1),
            Op::Shift(false, wide, destination_gpr, s1),
            Op::Cmp(wide, destination_gpr, 0),
        ]);
        branches.push(ops.len());
        ops.push(Op::Jcc(true, 0));
        ops.extend([
            Op::Xfer(false, wide, 4, destination_gpr),
            Op::Shift(true, wide, destination_gpr, 1),
            Op::Shift(false, wide, destination_gpr, frac + 1),
            Op::Cmp(wide, destination_gpr, exp_mask),
        ]);
        branches.push(ops.len());
        ops.push(Op::Jcc(false, 0));
        ops.extend([
            Op::Xfer(false, wide, 4, destination_gpr),
            Op::Shift(true, wide, destination_gpr, if wide { 12 } else { 9 }),
            Op::Cmp(wide, destination_gpr, 0),
        ]);
        branches.push(ops.len());
        ops.push(Op::Jcc(false, 0));
        ops.extend([
            Op::Xfer(false, wide, 4, destination_gpr),
            Op::Sub1(wide, destination_gpr),
            Op::Jmp(5),
        ]);
        let target: usize = ops.iter().map(|operation| operation.size()).sum();
        ops.push(Op::Xfer(false, wide, 4, destination_gpr));
        for branch_index in branches {
            let next: usize = ops[..=branch_index]
                .iter()
                .map(|operation| operation.size())
                .sum();
            if let Op::Jcc(_, displacement) = &mut ops[branch_index] {
                *displacement = (target - next) as i32;
            }
        }
    }
    let mut bytes = Vec::with_capacity(ops.iter().map(|operation| operation.size()).sum());
    let rex = |wide_bit: bool, reg: u8| 0x40 | (u8::from(wide_bit) << 3) | (reg >> 3);
    for instruction in ops {
        match instruction {
            Op::Xfer(save, wide_bit, vec, reg) => bytes.extend([
                0x66,
                rex(wide_bit, reg),
                0x0f,
                if save { 0x6e } else { 0x7e },
                0xc0 | (vec << 3) | (reg & 7),
            ]),
            Op::Shift(left, wide_bit, reg, shift_count) => bytes.extend([
                rex(wide_bit, reg),
                0xc1,
                0xc0 | ((if left { 4 } else { 5 }) << 3) | (reg & 7),
                shift_count,
            ]),
            Op::Cmp(wide_bit, reg, imm) => {
                bytes.extend([rex(wide_bit, reg), 0x81, 0xf8 | (reg & 7)]);
                bytes.extend(imm.to_le_bytes());
            }
            Op::Jcc(eq, disp) => {
                bytes.extend([0x0f, if eq { 0x84 } else { 0x85 }]);
                bytes.extend(disp.to_le_bytes());
            }
            Op::Jmp(disp) => {
                bytes.push(0xe9);
                bytes.extend(disp.to_le_bytes());
            }
            Op::Sub1(wide_bit, reg) => {
                bytes.extend([rex(wide_bit, reg), 0x83, 0xe8 | (reg & 7), 1])
            }
            Op::Crash => bytes.extend([0x0f, 0x0b]),
        }
    }
    bytes
}

fn regs(
    physical: &ValidatedPhysicalRegisterModel,
    form: FloatResultPolicyForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Vec<u8>, Error> {
    validate_request(
        physical,
        Kind::FloatResultPolicy { form },
        alternative,
        operands,
    )?;
    resolve_registers(physical, operands)
}

pub(crate) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    form: FloatResultPolicyForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let registers = regs(physical, form, alternative, operands)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: encode_bytes(form, &registers),
        footprint: footprint(form, operands),
    })
}

pub(crate) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    form: FloatResultPolicyForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let registers = regs(physical, form, alternative, operands)?;
    if bytes != encode_bytes(form, &registers) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: footprint(form, operands),
    })
}
