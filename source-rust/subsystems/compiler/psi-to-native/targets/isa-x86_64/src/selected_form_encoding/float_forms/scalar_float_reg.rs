use super::*;
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

const CMP_EQ: u8 = 0;
const CMP_LT: u8 = 1;
const CMP_LE: u8 = 2;
const CMP_NE: u8 = 4;

#[allow(clippy::too_many_arguments)]
fn emit_vex3(
    bytes: &mut Vec<u8>,
    map: u8,
    pp: u8,
    w: u8,
    r: u8,
    vvvv: u8,
    l: u8,
    b: u8,
    opcode: u8,
    modrm: u8,
) {
    let byte1 = ((!r & 1) << 7) | (1 << 6) | ((!b & 1) << 5) | (map & 0x1f);
    let byte2 = ((w & 1) << 7) | ((!vvvv & 0xf) << 3) | ((l & 1) << 2) | (pp & 3);
    bytes.extend([0xc4, byte1, byte2, opcode, modrm]);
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

fn unit_ids_for_view(
    physical: &ValidatedPhysicalRegisterModel,
    name: &str,
) -> Vec<register_model::RegisterUnitId> {
    let mut units: Vec<_> = physical
        .model()
        .views
        .iter()
        .find(|v| v.name == name)
        .map(|v| v.units.clone())
        .unwrap_or_default();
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
    let mxcsr = unit_ids_for_view(physical, "mxcsr");
    match kind {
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
            let opcode = match form.operation {
                FloatOp::Add => 0x58,
                FloatOp::Multiply => 0x59,
                FloatOp::Subtract => 0x5c,
                FloatOp::Minimum => 0x5d,
                FloatOp::Divide => 0x5e,
                FloatOp::Maximum => 0x5f,
                _ => return Err(Error::EncodedFormMismatch),
            };
            let double = !form.is_binary32();
            let pp = if double { 3 } else { 2 };
            let mut bytes = Vec::with_capacity(5);
            emit_vex3(
                &mut bytes,
                1,
                pp,
                0,
                dst >> 3,
                lhs,
                0,
                rhs >> 3,
                opcode,
                0xc0 | ((dst & 7) << 3) | (rhs & 7),
            );
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = mxcsr;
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
            let (pp, opcode) = match form.operation {
                FloatOp::SquareRoot => (if double { 3 } else { 2 }, 0x51),
                FloatOp::ConvertFormat => (if double { 2 } else { 3 }, 0x5a),
                _ => return Err(Error::EncodedFormMismatch),
            };
            let mut bytes = Vec::with_capacity(5);
            emit_vex3(
                &mut bytes,
                1,
                pp,
                0,
                dst >> 3,
                src,
                0,
                src >> 3,
                opcode,
                0xc0 | ((dst & 7) << 3) | (src & 7),
            );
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
            let (l, r, pred) = match cmp {
                Rel::Equal => (lhs, rhs, CMP_EQ),
                Rel::NotEqual => (lhs, rhs, CMP_NE),
                Rel::Less => (lhs, rhs, CMP_LT),
                Rel::LessOrEqual => (lhs, rhs, CMP_LE),
                Rel::Greater => (rhs, lhs, CMP_LT),
                Rel::GreaterOrEqual => (rhs, lhs, CMP_LE),
            };
            let double = !form.is_binary32();
            let mut bytes = Vec::with_capacity(17);
            // 1) vcmpss/sd xmm4, l, r, pred (6 bytes)
            emit_vex3(
                &mut bytes,
                1,
                if double { 3 } else { 2 },
                0,
                0,
                l,
                0,
                r >> 3,
                0xc2,
                0xc0 | (4 << 3) | (r & 7),
            );
            bytes.push(pred);
            // 2) vpsrld/q xmm4, xmm4, 31/63 (6 bytes)
            emit_vex3(
                &mut bytes,
                1,
                1,
                0,
                0,
                4,
                0,
                0,
                if double { 0x73 } else { 0x72 },
                0xc0 | (2 << 3) | 4,
            );
            bytes.push(if double { 63 } else { 31 });
            // 3) vmovd dst, xmm4 (5 bytes)
            emit_vex3(
                &mut bytes,
                1,
                1,
                0,
                0,
                0,
                0,
                dst >> 3,
                0x7e,
                0xc0 | (4 << 3) | (dst & 7),
            );
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = mxcsr;
            encoded.implicit_unit_clobbers = unit_ids_for_view(physical, "xmm4");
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
        _ => Err(Error::AlternativeMismatch),
    }
}

pub(in super::super) fn is_scalar_float_reg(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::ScalarFloatBinaryReg { .. }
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
    if bytes.is_empty() || bytes[0] != 0xc4 {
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
