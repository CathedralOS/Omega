use super::super::selected_forms::resolve_registers;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::aarch64_physical_register_model_ref;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    IeeeFloatArithmeticOperation as Op, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    MachineEncodedEffects, SelectedInstructionKind as Kind,
};
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;

const fn f_two(double: bool, op: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    0x1e20_0800
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | (op << 12)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_one(double: bool, op: u32, vd: u8, vn: u8) -> u32 {
    0x1e20_4000 | ((double as u32) << 22) | (op << 15) | ((vn as u32) << 5) | vd as u32
}

const fn f_cmp_gt(double: bool, vd: u8, vn: u8, vm: u8) -> u32 {
    0x7ea0_e400 | ((double as u32) << 22) | ((vm as u32) << 16) | ((vn as u32) << 5) | vd as u32
}

const fn fcmp(double: bool, vn: u8, vm: u8) -> u32 {
    0x1e20_2000 | ((double as u32) << 22) | ((vm as u32) << 16) | ((vn as u32) << 5)
}

const fn cset(rd: u8, cond: u8) -> u32 {
    0x9a9f_07e0 | (((cond ^ 1) as u32) << 12) | rd as u32
}

fn resolve_float64(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(view_id)
        .ok_or(Error::UnknownOrNonGpr64View(view_id))?;
    view.name
        .strip_prefix('d')
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&i| i <= 31 && view.bits == 64 && view.allocatable)
        .ok_or(Error::EncodedFormMismatch)
}

fn named_units(name: &str) -> Vec<register_model::RegisterUnitId> {
    let physical = aarch64_physical_register_model_ref();
    let mut out = physical.view_named(name).unwrap().units.clone();
    out.sort_unstable();
    out.dedup();
    out
}

pub(in crate::selected_form_encoding) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    if !matches!(
        kind,
        Kind::ScalarFloatBinaryReg { .. }
            | Kind::ScalarFloatUnaryReg { .. }
            | Kind::ScalarFloatCompareReg { .. }
            | Kind::ScalarFloatCompareFlags { .. }
    ) {
        return None;
    }
    Some(encode(physical, kind, alternative, operands))
}

fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let fpcr = named_units("fpcr");
    match kind {
        Kind::ScalarFloatBinaryReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Fam::ScalarFloatBinaryReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lhs = resolve_float64(physical, lhs_v)?;
            let rhs = resolve_float64(physical, rhs_v)?;
            let dst = resolve_float64(physical, dst_v)?;
            let double = !form.is_binary32();
            let words: Vec<u32> = match form.operation {
                Op::Multiply => vec![f_two(double, 0b0000, dst, lhs, rhs)],
                Op::Divide => vec![f_two(double, 0b0001, dst, lhs, rhs)],
                Op::Add => vec![f_two(double, 0b0010, dst, lhs, rhs)],
                Op::Subtract => vec![f_two(double, 0b0011, dst, lhs, rhs)],
                Op::Minimum | Op::Maximum => {
                    if dst == lhs || dst == rhs {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let (a, b) = if form.operation == Op::Minimum {
                        (rhs, lhs)
                    } else {
                        (lhs, rhs)
                    };
                    vec![
                        f_cmp_gt(double, dst, a, b),
                        enc::rrr(0x2e60_1c00, dst, lhs, rhs),
                    ]
                }
                _ => return Err(Error::EncodedFormMismatch),
            };
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = fpcr;
            Ok(Encoded {
                bytes: enc::to_bytes(&words),
                footprint: Footprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![dst_v],
                    writes_nzcv: false,
                    encoded,
                },
            })
        }
        Kind::ScalarFloatUnaryReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Fam::ScalarFloatUnaryReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[src_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let src = resolve_float64(physical, src_v)?;
            let dst = resolve_float64(physical, dst_v)?;
            let double = !form.is_binary32();
            let word = match form.operation {
                Op::SquareRoot => f_one(double, 0b00_0011, dst, src),
                Op::ConvertFormat => f_one(
                    !double,
                    if double { 0b00_0101 } else { 0b00_0100 },
                    dst,
                    src,
                ),
                _ => return Err(Error::EncodedFormMismatch),
            };
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
            encoded.implicit_unit_uses = fpcr;
            Ok(Encoded {
                bytes: word.to_le_bytes().to_vec(),
                footprint: Footprint {
                    register_reads: vec![src_v],
                    register_writes: vec![dst_v],
                    writes_nzcv: false,
                    encoded,
                },
            })
        }
        Kind::ScalarFloatCompareReg { form } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Fam::ScalarFloatCompareReg,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v, dst_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lhs = resolve_float64(physical, lhs_v)?;
            let rhs = resolve_float64(physical, rhs_v)?;
            let dst = resolve_registers(physical, &[dst_v])?[0];
            if dst > 30 {
                return Err(Error::EncodedFormMismatch);
            }
            let Op::Compare(cmp) = form.operation else {
                return Err(Error::EncodedFormMismatch);
            };
            let cond = match cmp {
                Rel::Equal => 0x0,
                Rel::NotEqual => 0x1,
                Rel::Less => 0x4,
                Rel::LessOrEqual => 0x9,
                Rel::Greater => 0xc,
                Rel::GreaterOrEqual => 0xa,
            };
            let double = !form.is_binary32();
            let words = [fcmp(double, lhs, rhs), cset(dst, cond)];
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = fpcr;
            encoded.implicit_unit_clobbers = named_units("nzcv");
            Ok(Encoded {
                bytes: enc::to_bytes(&words),
                footprint: Footprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![dst_v],
                    writes_nzcv: true,
                    encoded,
                },
            })
        }
        Kind::ScalarFloatCompareFlags { format } => {
            if alternative
                != (MachineAlternativeKey {
                    family: Fam::ScalarFloatCompareFlags,
                    variant: 0,
                })
            {
                return Err(Error::AlternativeMismatch);
            }
            let &[lhs_v, rhs_v] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lhs = resolve_float64(physical, lhs_v)?;
            let rhs = resolve_float64(physical, rhs_v)?;
            let double = matches!(format, semantic_vocabulary::IeeeFloatFormat::Binary64);
            let word = fcmp(double, lhs, rhs);
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![]);
            encoded.implicit_unit_uses = fpcr;
            encoded.implicit_unit_defs = named_units("nzcv");
            Ok(Encoded {
                bytes: word.to_le_bytes().to_vec(),
                footprint: Footprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![],
                    writes_nzcv: true,
                    encoded,
                },
            })
        }
        _ => Err(Error::AlternativeMismatch),
    }
}
