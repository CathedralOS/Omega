// Encodes and validates XMM register-resident scalar float copies, VEX arithmetic, comparisons, and zero materialization.

use super::*;
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

fn emit_vex_0f_xmm_xmm(
    bytes: &mut Vec<u8>,
    pp: u8,
    opcode: u8,
    register: u8,
    vvvv: u8,
    rm: u8,
    wide: bool,
) {
    let r_bar = ((!(register >> 3)) & 1) << 7;
    let b_bar = ((!(rm >> 3)) & 1) << 5;
    let vvvv_inv = ((!vvvv) & 0xf) << 3;
    if !wide && rm < 8 {
        // 2-byte VEX: C5 [R_bar vvvv L=0 pp] opcode ModRM
        bytes.extend([
            0xc5,
            r_bar | vvvv_inv | (pp & 3),
            opcode,
            0xc0 | ((register & 7) << 3) | (rm & 7),
        ]);
    } else {
        // 3-byte VEX (map 0F = 1, X_bar = 1): C4 [R_bar 1 B_bar 00001] [W vvvv L=0 pp] opcode ModRM
        bytes.extend([
            0xc4,
            r_bar | 0x40 | b_bar | 0x01,
            (u8::from(wide) << 7) | vvvv_inv | (pp & 3),
            opcode,
            0xc0 | ((register & 7) << 3) | (rm & 7),
        ]);
    }
}

fn emit_xor_gpr32_self(bytes: &mut Vec<u8>, destination: u8) {
    if destination >= 8 {
        bytes.push(0x45);
    }
    bytes.extend([0x31, 0xc0 | ((destination & 7) << 3) | (destination & 7)]);
}

fn emit_mov_gpr32_imm1(bytes: &mut Vec<u8>, destination: u8) {
    if destination >= 8 {
        bytes.push(0x41);
    }
    bytes.extend([0xb8 | (destination & 7), 1, 0, 0, 0]);
}

fn emit_setcc_gpr8(bytes: &mut Vec<u8>, cc_opcode: u8, destination: u8) {
    if destination >= 8 {
        bytes.push(0x41);
    } else if destination >= 4 {
        // Explicit REX prefix selects spl/bpl/sil/dil instead of ah/ch/dh/bh.
        bytes.push(0x40);
    }
    bytes.extend([0x0f, cc_opcode, 0xc0 | (destination & 7)]);
}

fn resolve_xmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    target_x86_64::X86VectorBank::Xmm
        .encoding(physical, view_id)
        .filter(|&index| index < 16)
        .ok_or(Error::UnknownOrNonGpr64View(view_id))
}

struct CanonicalFloatRegUnits {
    mxcsr: Vec<register_model::RegisterUnitId>, // Sorted canonical MXCSR unit IDs for implicit FP uses.
    condition_flags: Vec<register_model::RegisterUnitId>, // Sorted canonical RFLAGS unit IDs for `vucomis{s,d}` defs/clobbers.
}

fn canonical_float_reg_units() -> &'static CanonicalFloatRegUnits {
    static UNITS: std::sync::OnceLock<CanonicalFloatRegUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = crate::x86_64_physical_register_model_ref();
        let sorted_named = |name: &str| {
            physical
                .view_named(name)
                .map(|view| register_model::sorted_units(view.units.iter().copied()))
                .unwrap_or_default()
        };
        CanonicalFloatRegUnits {
            mxcsr: sorted_named("mxcsr"),
            condition_flags: sorted_named("condition_flags"),
        }
    })
}

fn view_units(
    physical: &ValidatedPhysicalRegisterModel,
    name: &str,
) -> Vec<register_model::RegisterUnitId> {
    let canonical = canonical_float_reg_units();
    match name {
        "mxcsr" => canonical.mxcsr.clone(),
        "condition_flags" => canonical.condition_flags.clone(),
        _ => physical
            .model()
            .view_named(name)
            .map(|view| register_model::sorted_units(view.units.iter().copied()))
            .unwrap_or_default(),
    }
}

fn canonical_bytes(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(Vec<u8>, X86_64SelectedFormFootprint), Error> {
    guard_canonical(physical)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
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
            let source = resolve_xmm(physical, src_v)?;
            let destination = resolve_xmm(physical, dst_v)?;
            let mut bytes = Vec::with_capacity(5);
            // Identity moves (`dst == src`) elide to zero bytes while preserving the read/write footprint.
            if destination != source {
                // VEX.128.0F.WIG 28 /r: vmovaps dst, src (avoids AVX-SSE transition stall).
                emit_vex_0f_xmm_xmm(&mut bytes, 0, 0x28, destination, 0, source, false);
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
            let left_operand = resolve_xmm(physical, lhs_v)?;
            let right_operand = resolve_xmm(physical, rhs_v)?;
            let destination = resolve_xmm(physical, dst_v)?;
            let opcode = match form.operation {
                FloatOp::Add => 0x58,
                FloatOp::Multiply => 0x59,
                FloatOp::Subtract => 0x5c,
                FloatOp::Minimum => 0x5d,
                FloatOp::Divide => 0x5e,
                FloatOp::Maximum => 0x5f,
                FloatOp::DirectedBinary { .. }
                | FloatOp::DirectedSquareRoot { .. }
                | FloatOp::DirectedFusedMultiplyAdd { .. }
                | FloatOp::Negate
                | FloatOp::SquareRoot
                | FloatOp::ConvertFormat
                | FloatOp::FromInteger(_)
                | FloatOp::TruncateToInteger { .. }
                | FloatOp::MultiplyThenAdd
                | FloatOp::FusedMultiplyAdd
                | FloatOp::IsNan
                | FloatOp::IsInfinite
                | FloatOp::IsFinite
                | FloatOp::IsNormal
                | FloatOp::IsSubnormal
                | FloatOp::Classify
                | FloatOp::Compare(_) => return Err(Error::EncodedFormMismatch),
            };
            // VEX.LIG.{F3|F2}.0F.WIG opcode /r: 3-address `v{add,sub,mul,div,min,max}{ss,sd} dst, lhs, rhs`.
            // Preserves exact (lhs op rhs) order even when dst == rhs, with zero scratch clobbers.
            let pp = if form.is_binary32() { 2 } else { 3 };
            let mut bytes = Vec::with_capacity(5);
            emit_vex_0f_xmm_xmm(
                &mut bytes,
                pp,
                opcode,
                destination,
                left_operand,
                right_operand,
                false,
            );
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = view_units(physical, "mxcsr");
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
            let source = resolve_xmm(physical, src_v)?;
            let destination = resolve_xmm(physical, dst_v)?;
            let double = !form.is_binary32();
            let (pp, opcode) = match form.operation {
                FloatOp::SquareRoot => (if double { 3 } else { 2 }, 0x51),
                FloatOp::ConvertFormat => (if double { 2 } else { 3 }, 0x5a),
                FloatOp::DirectedBinary { .. }
                | FloatOp::DirectedSquareRoot { .. }
                | FloatOp::DirectedFusedMultiplyAdd { .. }
                | FloatOp::Add
                | FloatOp::Subtract
                | FloatOp::Multiply
                | FloatOp::Divide
                | FloatOp::Minimum
                | FloatOp::Maximum
                | FloatOp::Negate
                | FloatOp::FromInteger(_)
                | FloatOp::TruncateToInteger { .. }
                | FloatOp::MultiplyThenAdd
                | FloatOp::FusedMultiplyAdd
                | FloatOp::IsNan
                | FloatOp::IsInfinite
                | FloatOp::IsFinite
                | FloatOp::IsNormal
                | FloatOp::IsSubnormal
                | FloatOp::Classify
                | FloatOp::Compare(_) => return Err(Error::EncodedFormMismatch),
            };
            let mut bytes = Vec::with_capacity(5);
            // Set vvvv = src to avoid a false dependency on the prior value of dst.
            emit_vex_0f_xmm_xmm(&mut bytes, pp, opcode, destination, source, source, false);
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
            encoded.implicit_unit_uses = view_units(physical, "mxcsr");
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
            let left_operand = resolve_xmm(physical, lhs_v)?;
            let right_operand = resolve_xmm(physical, rhs_v)?;
            let destination = resolve_registers(physical, &[dst_v])?[0];
            let FloatOp::Compare(cmp) = form.operation else {
                return Err(Error::EncodedFormMismatch);
            };
            let ucomi_pp = if form.is_binary32() { 0 } else { 1 };
            let setcc_len = if destination >= 4 { 4u8 } else { 3u8 };
            let mut bytes = Vec::with_capacity(17);
            // `vucomis{s,d}` sets ZF=1, PF=1, CF=1 on unordered (NaN). `Greater`/`GreaterOrEqual`
            // (and swapped `Less`/`LessOrEqual`) use `seta`/`setae` (`CF=0`), which are naturally
            // false on NaN. `Equal`/`NotEqual` pre-seed `dst` (0 or 1) and skip `sete`/`setne` via
            // `jp` when `PF=1` so NaN yields `false` for `==` and `true` for `!=`.
            match cmp {
                Rel::Greater => {
                    emit_xor_gpr32_self(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        left_operand,
                        0,
                        right_operand,
                        false,
                    );
                    emit_setcc_gpr8(&mut bytes, 0x97, destination);
                }
                Rel::GreaterOrEqual => {
                    emit_xor_gpr32_self(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        left_operand,
                        0,
                        right_operand,
                        false,
                    );
                    emit_setcc_gpr8(&mut bytes, 0x93, destination);
                }
                Rel::Less => {
                    emit_xor_gpr32_self(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        right_operand,
                        0,
                        left_operand,
                        false,
                    );
                    emit_setcc_gpr8(&mut bytes, 0x97, destination);
                }
                Rel::LessOrEqual => {
                    emit_xor_gpr32_self(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        right_operand,
                        0,
                        left_operand,
                        false,
                    );
                    emit_setcc_gpr8(&mut bytes, 0x93, destination);
                }
                Rel::Equal => {
                    emit_xor_gpr32_self(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        left_operand,
                        0,
                        right_operand,
                        false,
                    );
                    // Unordered (NaN) sets PF=1 and ZF=1; skip sete so dst remains 0.
                    bytes.extend([0x7a, setcc_len]);
                    emit_setcc_gpr8(&mut bytes, 0x94, destination);
                }
                Rel::NotEqual => {
                    emit_mov_gpr32_imm1(&mut bytes, destination);
                    emit_vex_0f_xmm_xmm(
                        &mut bytes,
                        ucomi_pp,
                        0x2e,
                        left_operand,
                        0,
                        right_operand,
                        false,
                    );
                    // Unordered (NaN) sets PF=1 and ZF=1; skip setne so dst remains 1.
                    bytes.extend([0x7a, setcc_len]);
                    emit_setcc_gpr8(&mut bytes, 0x95, destination);
                }
            }
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = view_units(physical, "mxcsr");
            encoded.implicit_unit_clobbers = view_units(physical, "condition_flags");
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
        Kind::MaterializeScalarFloatImmediate { format: _, bits } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::MaterializeScalarFloatImmediate,
                    variant: 0,
                })
                || bits != 0
            {
                return Err(Error::EncodedFormMismatch);
            }
            let &[dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_xmm(physical, dst_v)?;
            let mut bytes = Vec::with_capacity(5);
            // VEX.128.66.0F.WIG EF /r: vpxor dst, dst, dst (0-latency zero idiom).
            emit_vex_0f_xmm_xmm(
                &mut bytes,
                1,
                0xef,
                destination,
                destination,
                destination,
                false,
            );
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: Vec::new(),
                    register_writes: vec![dst_v],
                    writes_rflags: false,
                    encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![0]),
                },
            ))
        }
        Kind::ScalarFloatCompareFlags { format } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Family::ScalarFloatCompareFlags,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_operand = resolve_xmm(physical, lhs_v)?;
            let right_operand = resolve_xmm(physical, rhs_v)?;
            let ucomi_pp = if format == semantic_vocabulary::IeeeFloatFormat::Binary32 {
                0
            } else {
                1
            };
            let mut bytes = Vec::with_capacity(5);
            emit_vex_0f_xmm_xmm(
                &mut bytes,
                ucomi_pp,
                0x2e,
                left_operand,
                0,
                right_operand,
                false,
            );
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![]);
            encoded.implicit_unit_uses = view_units(physical, "mxcsr");
            encoded.implicit_unit_defs = view_units(physical, "condition_flags");
            Ok((
                bytes,
                X86_64SelectedFormFootprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: Vec::new(),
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
            | Kind::MaterializeScalarFloatImmediate { .. }
            | Kind::ScalarFloatCompareFlags { .. }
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
        bytes: expected,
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
        assert_eq!(low.bytes(), &[0xc5, 0xf8, 0x28, 0xc1]); // vmovaps xmm0, xmm1
        assert!(validate(physical, Kind::CopyFloat64, alt, &[xmm1, xmm0], low.bytes()).is_ok());

        let high = encode(physical, Kind::CopyFloat64, alt, &[xmm1, xmm9]).unwrap();
        assert_eq!(high.bytes(), &[0xc5, 0x78, 0x28, 0xc9]); // vmovaps xmm9, xmm1
        assert_eq!(
            validate(physical, Kind::CopyFloat64, alt, &[xmm1, xmm9], &[]),
            Err(Error::MalformedEncoding)
        );
    }

    #[test]
    fn scalar_float_binary_reg_encodes_three_address_vex_without_clobbers() {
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

        // dst == lhs: vsubsd xmm0, xmm0, xmm1
        let alias_lhs = encode(physical, kind, alt, &[xmm0, xmm1, xmm0]).unwrap();
        assert_eq!(alias_lhs.bytes(), &[0xc5, 0xfb, 0x5c, 0xc1]);
        assert!(
            alias_lhs
                .footprint()
                .encoded
                .implicit_unit_clobbers
                .is_empty()
        );
        assert!(validate(physical, kind, alt, &[xmm0, xmm1, xmm0], alias_lhs.bytes()).is_ok());

        // dst distinct from lhs and rhs: vsubsd xmm2, xmm0, xmm1
        let distinct = encode(physical, kind, alt, &[xmm0, xmm1, xmm2]).unwrap();
        assert_eq!(distinct.bytes(), &[0xc5, 0xfb, 0x5c, 0xd1]);

        // dst == rhs (high reg): 3-byte VEX vsubsd xmm10, xmm0, xmm10
        let alias_rhs = encode(physical, kind, alt, &[xmm0, xmm10, xmm10]).unwrap();
        assert_eq!(alias_rhs.bytes(), &[0xc4, 0x41, 0x7b, 0x5c, 0xd2]);

        // xmm4 and xmm5 are ordinary allocatable destinations (no scratch clobbers).
        let into_xmm4 = encode(physical, kind, alt, &[xmm0, xmm1, xmm4]).unwrap();
        assert_eq!(into_xmm4.bytes(), &[0xc5, 0xfb, 0x5c, 0xe1]);
        let into_xmm5 = encode(physical, kind, alt, &[xmm0, xmm1, xmm5]).unwrap();
        assert_eq!(into_xmm5.bytes(), &[0xc5, 0xfb, 0x5c, 0xe9]);
    }

    #[test]
    fn scalar_float_unary_and_compare_reg_emit_vex_across_all_gpr_tiers() {
        let physical = validated_x86_64_physical_register_model();
        let xmm0 = view(physical, "xmm0");
        let xmm8 = view(physical, "xmm8");
        let rax = view(physical, "rax");
        let rdi = view(physical, "rdi");
        let r12 = view(physical, "r12");

        // vsqrtsd xmm8, xmm0, xmm0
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
        assert_eq!(sqrt_enc.bytes(), &[0xc5, 0x7b, 0x51, 0xc0]);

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
                0xc4, 0xc1, 0x79, 0x2e, 0xc0, // vucomisd xmm0, xmm8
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
                0xc5, 0x78, 0x2e, 0xc0, // vucomiss xmm8, xmm0
                0x7a, 0x04, // jp +4
                0x41, 0x0f, 0x95, 0xc4, // setne r12b
            ]
        );

        // f64 Less into rax (swaps operands to vucomisd rhs, lhs + seta al)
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
                0xc5, 0x79, 0x2e, 0xc0, // vucomisd xmm8, xmm0
                0x0f, 0x97, 0xc0, // seta al
            ]
        );
    }
}
