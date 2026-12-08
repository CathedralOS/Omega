use super::*;
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

fn emit_sse2_xmm_xmm(bytes: &mut Vec<u8>, prefix: Option<u8>, opcode: u8, reg: u8, rm: u8) {
    if let Some(prefix) = prefix {
        bytes.push(prefix);
    }
    let rex = 0x40 | ((reg >> 3) << 2) | (rm >> 3);
    if rex != 0x40 {
        bytes.push(rex);
    }
    bytes.extend([0x0f, opcode, 0xc0 | ((reg & 7) << 3) | (rm & 7)]);
}

fn emit_xor_gpr32_self(bytes: &mut Vec<u8>, dst: u8) {
    if dst >= 8 {
        bytes.push(0x45);
    }
    bytes.extend([0x31, 0xc0 | ((dst & 7) << 3) | (dst & 7)]);
}

fn emit_mov_gpr32_imm1(bytes: &mut Vec<u8>, dst: u8) {
    if dst >= 8 {
        bytes.push(0x41);
    }
    bytes.extend([0xb8 | (dst & 7), 1, 0, 0, 0]);
}

fn emit_setcc_gpr8(bytes: &mut Vec<u8>, cc_opcode: u8, dst: u8) {
    if dst >= 8 {
        bytes.push(0x41);
    } else if dst >= 4 {
        // Explicit REX prefix selects spl/bpl/sil/dil instead of ah/ch/dh/bh.
        bytes.push(0x40);
    }
    bytes.extend([0x0f, cc_opcode, 0xc0 | (dst & 7)]);
}

fn resolve_xmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(view_id)
        .ok_or(Error::UnknownOrNonGpr64View(view_id))?;
    let reg = view
        .name
        .strip_prefix("xmm")
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&n| n <= 15)
        .ok_or(Error::UnknownOrNonGpr64View(view_id))?;
    if view.bits != 128 || !view.allocatable {
        return Err(Error::UnknownOrNonGpr64View(view_id));
    }
    Ok(reg)
}

fn unit_ids_for_views(
    physical: &ValidatedPhysicalRegisterModel,
    names: &[&str],
) -> Vec<register_model::RegisterUnitId> {
    let mut units: Vec<_> = names
        .iter()
        .flat_map(|name| {
            physical
                .model()
                .views
                .iter()
                .find(|v| v.name == *name)
                .map(|v| v.units.clone())
                .unwrap_or_default()
        })
        .collect();
    units.sort_unstable();
    units.dedup();
    units
}

fn canonical_bytes(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(Vec<u8>, X86_64SelectedFormFootprint), Error> {
    guard_canonical(physical)?;
    let mxcsr = unit_ids_for_views(physical, &["mxcsr"]);
    match kind {
        Kind::CopyFloat64 => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::CopyFloat64,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[src_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let src = resolve_xmm(physical, src_v)?;
            let dst = resolve_xmm(physical, dst_v)?;
            let mut bytes = Vec::with_capacity(5);
            if dst != src {
                emit_sse2_xmm_xmm(&mut bytes, Some(0x66), 0x28, dst, src);
            }
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: vec![src_v],
                    register_writes: vec![dst_v],
                    writes_rflags: false,
                    encoded: MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]),
                },
            ))
        }
        Kind::ScalarFloatBinaryReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::ScalarFloatBinaryReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lhs = resolve_xmm(physical, lhs_v)?;
            let rhs = resolve_xmm(physical, rhs_v)?;
            let dst = resolve_xmm(physical, dst_v)?;
            if dst == 4 || dst == 5 {
                // xmm4 and xmm5 are declared clobbers used as scratch when dst aliases rhs.
                return Err(Error::EncodedFormMismatch);
            }
            let opcode = match form.operation {
                FloatOp::Add => 0x58,
                FloatOp::Multiply => 0x59,
                FloatOp::Subtract => 0x5c,
                FloatOp::Minimum => 0x5d,
                FloatOp::Divide => 0x5e,
                FloatOp::Maximum => 0x5f,
                _ => return Err(Error::EncodedFormMismatch),
            };
            let prefix = if form.is_binary32() { 0xf3 } else { 0xf2 };
            let mut bytes = Vec::with_capacity(15);
            if dst == lhs {
                emit_sse2_xmm_xmm(&mut bytes, Some(prefix), opcode, dst, rhs);
            } else if dst != rhs {
                emit_sse2_xmm_xmm(&mut bytes, Some(0x66), 0x28, dst, lhs);
                emit_sse2_xmm_xmm(&mut bytes, Some(prefix), opcode, dst, rhs);
            } else {
                // Preserve exact operand order (lhs op rhs) for non-commutative ops and NaN payloads.
                let scratch = if lhs == 4 { 5 } else { 4 };
                emit_sse2_xmm_xmm(&mut bytes, Some(0x66), 0x28, scratch, rhs);
                emit_sse2_xmm_xmm(&mut bytes, Some(0x66), 0x28, dst, lhs);
                emit_sse2_xmm_xmm(&mut bytes, Some(prefix), opcode, dst, scratch);
            }
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = mxcsr;
            encoded.implicit_unit_clobbers = unit_ids_for_views(physical, &["xmm4", "xmm5"]);
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![dst_v],
                    writes_rflags: false,
                    encoded,
                },
            ))
        }
        Kind::ScalarFloatUnaryReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::ScalarFloatUnaryReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[src_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let src = resolve_xmm(physical, src_v)?;
            let dst = resolve_xmm(physical, dst_v)?;
            let double = !form.is_binary32();
            let (prefix, opcode) = match form.operation {
                FloatOp::SquareRoot => (if double { 0xf2 } else { 0xf3 }, 0x51),
                FloatOp::ConvertFormat => (if double { 0xf3 } else { 0xf2 }, 0x5a),
                _ => return Err(Error::EncodedFormMismatch),
            };
            let mut bytes = Vec::with_capacity(5);
            emit_sse2_xmm_xmm(&mut bytes, Some(prefix), opcode, dst, src);
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
            encoded.implicit_unit_uses = mxcsr;
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: vec![src_v],
                    register_writes: vec![dst_v],
                    writes_rflags: false,
                    encoded,
                },
            ))
        }
        Kind::ScalarFloatCompareReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::ScalarFloatCompareReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lhs = resolve_xmm(physical, lhs_v)?;
            let rhs = resolve_xmm(physical, rhs_v)?;
            let dst = resolve_registers(physical, &[dst_v])?[0];
            let FloatOp::Compare(cmp) = form.operation else {
                return Err(Error::EncodedFormMismatch);
            };
            let ucomi_prefix = (!form.is_binary32()).then_some(0x66);
            let setcc_len = if dst >= 4 { 4u8 } else { 3u8 };
            let mut bytes = Vec::with_capacity(17);
            match cmp {
                Rel::Greater => {
                    emit_xor_gpr32_self(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, lhs, rhs);
                    emit_setcc_gpr8(&mut bytes, 0x97, dst);
                }
                Rel::GreaterOrEqual => {
                    emit_xor_gpr32_self(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, lhs, rhs);
                    emit_setcc_gpr8(&mut bytes, 0x93, dst);
                }
                Rel::Less => {
                    emit_xor_gpr32_self(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, rhs, lhs);
                    emit_setcc_gpr8(&mut bytes, 0x97, dst);
                }
                Rel::LessOrEqual => {
                    emit_xor_gpr32_self(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, rhs, lhs);
                    emit_setcc_gpr8(&mut bytes, 0x93, dst);
                }
                Rel::Equal => {
                    emit_xor_gpr32_self(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, lhs, rhs);
                    // Unordered (NaN) sets PF=1 and ZF=1; skip sete so dst remains 0.
                    bytes.extend([0x7a, setcc_len]);
                    emit_setcc_gpr8(&mut bytes, 0x94, dst);
                }
                Rel::NotEqual => {
                    emit_mov_gpr32_imm1(&mut bytes, dst);
                    emit_sse2_xmm_xmm(&mut bytes, ucomi_prefix, 0x2e, lhs, rhs);
                    // Unordered (NaN) sets PF=1 and ZF=1; skip setne so dst remains 1.
                    bytes.extend([0x7a, setcc_len]);
                    emit_setcc_gpr8(&mut bytes, 0x95, dst);
                }
            }
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = mxcsr;
            encoded.implicit_unit_clobbers = unit_ids_for_views(physical, &["condition_flags"]);
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![dst_v],
                    writes_rflags: true,
                    encoded,
                },
            ))
        }
        _ => Err(Error::AlternativeMismatch),
    }
}

pub(in super::super) fn is_scalar_float_reg(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::CopyFloat64
            | Kind::ScalarFloatBinaryReg { .. }
            | Kind::ScalarFloatUnaryReg { .. }
            | Kind::ScalarFloatCompareReg { .. }
    )
}

pub(in super::super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (bytes, footprint) = canonical_bytes(physical, kind, alternative, operands)?;
    Ok(ValidatedX86_64SelectedFormEncoding { bytes, footprint })
}

pub(in super::super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (expected, footprint) = canonical_bytes(physical, kind, alternative, operands)?;
    if bytes.is_empty() && !expected.is_empty() {
        return Err(Error::MalformedEncoding);
    }
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::validated_x86_64_physical_register_model;
    use selected_instructions::IeeeFloatArithmeticForm;
    use semantic_vocabulary::IeeeFloatFormat;

    fn view(physical: &ValidatedPhysicalRegisterModel, name: &str) -> RegisterViewId {
        physical.model().view_named(name).unwrap().id
    }

    #[test]
    fn copy_float64_encodes_sse2_and_elides_identity() {
        let physical = validated_x86_64_physical_register_model();
        let alt = MachineAlternativeKey {
            family: Family::CopyFloat64,
            variant: 0,
        };
        let xmm0 = view(physical, "xmm0");
        let xmm1 = view(physical, "xmm1");
        let xmm9 = view(physical, "xmm9");

        let same = encode(physical, Kind::CopyFloat64, alt, &[xmm0, xmm0]).unwrap();
        assert!(same.bytes().is_empty());
        assert!(validate(physical, Kind::CopyFloat64, alt, &[xmm0, xmm0], &[]).is_ok());
        assert_eq!(
            validate(physical, Kind::CopyFloat64, alt, &[xmm0, xmm0], &[0x90]),
            Err(Error::EncodedFormMismatch)
        );

        let low = encode(physical, Kind::CopyFloat64, alt, &[xmm1, xmm0]).unwrap();
        assert_eq!(low.bytes(), &[0x66, 0x0f, 0x28, 0xc1]);
        assert!(validate(physical, Kind::CopyFloat64, alt, &[xmm1, xmm0], low.bytes()).is_ok());

        let high = encode(physical, Kind::CopyFloat64, alt, &[xmm1, xmm9]).unwrap();
        assert_eq!(high.bytes(), &[0x66, 0x44, 0x0f, 0x28, 0xc9]);
        assert_eq!(
            validate(physical, Kind::CopyFloat64, alt, &[xmm1, xmm9], &[]),
            Err(Error::MalformedEncoding)
        );
    }

    #[test]
    fn scalar_float_binary_reg_handles_all_sse2_aliasing_cases_without_vex() {
        let physical = validated_x86_64_physical_register_model();
        let form = IeeeFloatArithmeticForm {
            operation: FloatOp::Subtract,
            format: IeeeFloatFormat::Binary64,
        };
        let kind = Kind::ScalarFloatBinaryReg { form };
        let alt = MachineAlternativeKey {
            family: Family::ScalarFloatBinaryReg,
            variant: 0,
        };
        let xmm0 = view(physical, "xmm0");
        let xmm1 = view(physical, "xmm1");
        let xmm2 = view(physical, "xmm2");
        let xmm4 = view(physical, "xmm4");
        let xmm5 = view(physical, "xmm5");
        let xmm10 = view(physical, "xmm10");

        // dst == lhs: single subsd xmm0, xmm1
        let alias_lhs = encode(physical, kind, alt, &[xmm0, xmm1, xmm0]).unwrap();
        assert_eq!(alias_lhs.bytes(), &[0xf2, 0x0f, 0x5c, 0xc1]);
        assert!(validate(physical, kind, alt, &[xmm0, xmm1, xmm0], alias_lhs.bytes()).is_ok());

        // dst distinct from lhs and rhs: movapd xmm2, xmm0; subsd xmm2, xmm1
        let distinct = encode(physical, kind, alt, &[xmm0, xmm1, xmm2]).unwrap();
        assert_eq!(
            distinct.bytes(),
            &[0x66, 0x0f, 0x28, 0xd0, 0xf2, 0x0f, 0x5c, 0xd1]
        );

        // dst == rhs && lhs != xmm4: uses xmm4 scratch
        let alias_rhs = encode(physical, kind, alt, &[xmm0, xmm10, xmm10]).unwrap();
        assert_eq!(
            alias_rhs.bytes(),
            &[
                0x66, 0x41, 0x0f, 0x28, 0xe2, // movapd xmm4, xmm10
                0x66, 0x44, 0x0f, 0x28, 0xd0, // movapd xmm10, xmm0
                0xf2, 0x44, 0x0f, 0x5c, 0xd4, // subsd xmm10, xmm4
            ]
        );

        // dst == rhs && lhs == xmm4: switches scratch to xmm5
        let alias_rhs_xmm4 = encode(physical, kind, alt, &[xmm4, xmm1, xmm1]).unwrap();
        assert_eq!(
            alias_rhs_xmm4.bytes(),
            &[
                0x66, 0x0f, 0x28, 0xe9, // movapd xmm5, xmm1
                0x66, 0x0f, 0x28, 0xcc, // movapd xmm1, xmm4
                0xf2, 0x0f, 0x5c, 0xcd, // subsd xmm1, xmm5
            ]
        );

        // Clobbered scratch registers must be rejected as dst.
        assert_eq!(
            encode(physical, kind, alt, &[xmm0, xmm1, xmm4]),
            Err(Error::EncodedFormMismatch)
        );
        assert_eq!(
            encode(physical, kind, alt, &[xmm0, xmm1, xmm5]),
            Err(Error::EncodedFormMismatch)
        );
    }

    #[test]
    fn scalar_float_unary_and_compare_reg_emit_baseline_sse2_across_all_gpr_tiers() {
        let physical = validated_x86_64_physical_register_model();
        let xmm0 = view(physical, "xmm0");
        let xmm8 = view(physical, "xmm8");
        let rax = view(physical, "rax");
        let rdi = view(physical, "rdi");
        let r12 = view(physical, "r12");

        // sqrtsd xmm8, xmm0
        let sqrt_kind = Kind::ScalarFloatUnaryReg {
            form: IeeeFloatArithmeticForm {
                operation: FloatOp::SquareRoot,
                format: IeeeFloatFormat::Binary64,
            },
        };
        let sqrt_alt = MachineAlternativeKey {
            family: Family::ScalarFloatUnaryReg,
            variant: 0,
        };
        let sqrt_enc = encode(physical, sqrt_kind, sqrt_alt, &[xmm0, xmm8]).unwrap();
        assert_eq!(sqrt_enc.bytes(), &[0xf2, 0x44, 0x0f, 0x51, 0xc0]);

        // f64 Equal into rdi (needs explicit 0x40 REX on sete dil, jp +4)
        let eq_kind = Kind::ScalarFloatCompareReg {
            form: IeeeFloatArithmeticForm {
                operation: FloatOp::Compare(Rel::Equal),
                format: IeeeFloatFormat::Binary64,
            },
        };
        let cmp_alt = MachineAlternativeKey {
            family: Family::ScalarFloatCompareReg,
            variant: 0,
        };
        let eq_rdi = encode(physical, eq_kind, cmp_alt, &[xmm0, xmm8, rdi]).unwrap();
        assert_eq!(
            eq_rdi.bytes(),
            &[
                0x31, 0xff, // xor edi, edi
                0x66, 0x41, 0x0f, 0x2e, 0xc0, // ucomisd xmm0, xmm8
                0x7a, 0x04, // jp +4
                0x40, 0x0f, 0x94, 0xc7, // sete dil
            ]
        );
        assert!(eq_rdi.footprint().writes_rflags);

        // f32 NotEqual into r12 (needs REX.B 0x41 on mov/setne, jp +4)
        let ne_kind = Kind::ScalarFloatCompareReg {
            form: IeeeFloatArithmeticForm {
                operation: FloatOp::Compare(Rel::NotEqual),
                format: IeeeFloatFormat::Binary32,
            },
        };
        let ne_r12 = encode(physical, ne_kind, cmp_alt, &[xmm8, xmm0, r12]).unwrap();
        assert_eq!(
            ne_r12.bytes(),
            &[
                0x41, 0xbc, 0x01, 0x00, 0x00, 0x00, // mov r12d, 1
                0x44, 0x0f, 0x2e, 0xc0, // ucomiss xmm8, xmm0
                0x7a, 0x04, // jp +4
                0x41, 0x0f, 0x95, 0xc4, // setne r12b
            ]
        );

        // f64 Less into rax (swaps operands to ucomisd rhs, lhs + seta al)
        let lt_kind = Kind::ScalarFloatCompareReg {
            form: IeeeFloatArithmeticForm {
                operation: FloatOp::Compare(Rel::Less),
                format: IeeeFloatFormat::Binary64,
            },
        };
        let lt_rax = encode(physical, lt_kind, cmp_alt, &[xmm0, xmm8, rax]).unwrap();
        assert_eq!(
            lt_rax.bytes(),
            &[
                0x31, 0xc0, // xor eax, eax
                0x66, 0x44, 0x0f, 0x2e, 0xc0, // ucomisd xmm8, xmm0
                0x0f, 0x97, 0xc0, // seta al
            ]
        );
    }
}
