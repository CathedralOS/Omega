// Encodes register-resident AArch64 scalar FP arithmetic, unary ops, and
// comparisons directly on allocator-assigned `d0..d31` views.
use super::super::selected_forms::resolve_gpr64;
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

const fn f_two(double: bool, opcode: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    0x1e20_0800
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | (opcode << 12)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_one(double: bool, opcode: u32, vd: u8, vn: u8) -> u32 {
    0x1e20_4000 | ((double as u32) << 22) | (opcode << 15) | ((vn as u32) << 5) | vd as u32
}

const fn fcsel(double: bool, vd: u8, vn: u8, vm: u8, cond: u8) -> u32 {
    0x1e20_0c00
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | ((cond as u32) << 12)
        | ((vn as u32) << 5)
        | vd as u32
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
    target_aarch64::Aarch64RegisterBank::D
        .encoding(physical, view_id)
        .filter(|_| {
            physical
                .model()
                .view(view_id)
                .is_some_and(|view| view.allocatable)
        })
        .ok_or(Error::EncodedFormMismatch)
}

struct CanonicalAArch64FloatRegUnits {
    fpcr: Vec<register_model::RegisterUnitId>, // Sorted canonical unit IDs for FPCR.
    nzcv: Vec<register_model::RegisterUnitId>, // Sorted canonical unit IDs for NZCV.
}

fn canonical_aarch64_float_reg_units() -> &'static CanonicalAArch64FloatRegUnits {
    static UNITS: std::sync::OnceLock<CanonicalAArch64FloatRegUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = aarch64_physical_register_model_ref();
        CanonicalAArch64FloatRegUnits {
            fpcr: register_model::sorted_units(
                physical.view_named("fpcr").unwrap().units.iter().copied(),
            ),
            nzcv: register_model::sorted_units(
                physical.view_named("nzcv").unwrap().units.iter().copied(),
            ),
        }
    })
}

fn named_units(name: &str) -> Vec<register_model::RegisterUnitId> {
    let canonical = canonical_aarch64_float_reg_units();
    match name {
        "fpcr" => canonical.fpcr.clone(),
        "nzcv" => canonical.nzcv.clone(),
        _ => {
            let physical = aarch64_physical_register_model_ref();
            register_model::sorted_units(physical.view_named(name).unwrap().units.iter().copied())
        }
    }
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
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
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
            let left_operand = resolve_float64(physical, lhs_v)?;
            let right_operand = resolve_float64(physical, rhs_v)?;
            let destination = resolve_float64(physical, dst_v)?;
            let double = !form.is_binary32();
            let mut words = enc::WordBuf::<2>::new();
            match form.operation {
                Op::Multiply => words.push(f_two(
                    double,
                    0b0000,
                    destination,
                    left_operand,
                    right_operand,
                )),
                Op::Divide => words.push(f_two(
                    double,
                    0b0001,
                    destination,
                    left_operand,
                    right_operand,
                )),
                Op::Add => words.push(f_two(
                    double,
                    0b0010,
                    destination,
                    left_operand,
                    right_operand,
                )),
                Op::Subtract => words.push(f_two(
                    double,
                    0b0011,
                    destination,
                    left_operand,
                    right_operand,
                )),
                Op::Minimum | Op::Maximum => {
                    let (first, second) = if form.operation == Op::Minimum {
                        (right_operand, left_operand)
                    } else {
                        (left_operand, right_operand)
                    };
                    // `fcmp a, b` sets NZCV without touching `dst`, so `fcsel`
                    // handles `dst == lhs` and `dst == rhs` without early_clobber.
                    // Condition `gt` (`0xc`) is true iff `a > b` (false on NaN
                    // or equal including `+0.0 == -0.0`), matching IEEE min/max
                    // right-operand tie-breaking.
                    words.extend_slice(&[
                        fcmp(double, first, second),
                        fcsel(double, destination, left_operand, right_operand, 0xc),
                    ]);
                }
                Op::DirectedBinary { .. }
                | Op::DirectedSquareRoot { .. }
                | Op::DirectedFusedMultiplyAdd { .. }
                | Op::Negate
                | Op::SquareRoot
                | Op::ConvertFormat
                | Op::FromInteger(_)
                | Op::TruncateToInteger { .. }
                | Op::MultiplyThenAdd
                | Op::FusedMultiplyAdd
                | Op::IsNan
                | Op::IsInfinite
                | Op::IsFinite
                | Op::IsNormal
                | Op::IsSubnormal
                | Op::Classify
                | Op::Compare(_) => return Err(Error::EncodedFormMismatch),
            }
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = named_units("fpcr");
            encoded.implicit_unit_clobbers = named_units("nzcv");
            Ok(Encoded {
                bytes: words.into_bytes(),
                footprint: Footprint {
                    register_reads: vec![lhs_v, rhs_v],
                    register_writes: vec![dst_v],
                    writes_nzcv: true,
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
            let source = resolve_float64(physical, src_v)?;
            let destination = resolve_float64(physical, dst_v)?;
            let double = !form.is_binary32();
            let word = match form.operation {
                Op::SquareRoot => f_one(double, 0b00_0011, destination, source),
                Op::ConvertFormat => f_one(
                    !double,
                    if double { 0b00_0101 } else { 0b00_0100 },
                    destination,
                    source,
                ),
                Op::DirectedBinary { .. }
                | Op::DirectedSquareRoot { .. }
                | Op::DirectedFusedMultiplyAdd { .. }
                | Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Divide
                | Op::Minimum
                | Op::Maximum
                | Op::Negate
                | Op::FromInteger(_)
                | Op::TruncateToInteger { .. }
                | Op::MultiplyThenAdd
                | Op::FusedMultiplyAdd
                | Op::IsNan
                | Op::IsInfinite
                | Op::IsFinite
                | Op::IsNormal
                | Op::IsSubnormal
                | Op::Classify
                | Op::Compare(_) => return Err(Error::EncodedFormMismatch),
            };
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
            encoded.implicit_unit_uses = named_units("fpcr");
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
            let left_operand = resolve_float64(physical, lhs_v)?;
            let right_operand = resolve_float64(physical, rhs_v)?;
            let destination = resolve_gpr64(physical, dst_v)?;
            let Op::Compare(cmp) = form.operation else {
                return Err(Error::EncodedFormMismatch);
            };
            // `fcmp` sets NZCV = 0011 (V=1, C=1) on unordered NaN, so `MI`
            // (0x4) and `LS` (0x9) are false on NaN whereas `LT`/`LE` would
            // misfire for ordered `<` / `<=`.
            let cond = match cmp {
                Rel::Equal => 0x0,
                Rel::NotEqual => 0x1,
                Rel::Less => 0x4,
                Rel::LessOrEqual => 0x9,
                Rel::Greater => 0xc,
                Rel::GreaterOrEqual => 0xa,
            };
            let double = !form.is_binary32();
            let words = [
                fcmp(double, left_operand, right_operand),
                cset(destination, cond),
            ];
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.implicit_unit_uses = named_units("fpcr");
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
            let left_operand = resolve_float64(physical, lhs_v)?;
            let right_operand = resolve_float64(physical, rhs_v)?;
            let double = matches!(format, semantic_vocabulary::IeeeFloatFormat::Binary64);
            let word = fcmp(double, left_operand, right_operand);
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![]);
            encoded.implicit_unit_uses = named_units("fpcr");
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

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::IeeeFloatArithmeticForm;
    use semantic_vocabulary::IeeeFloatFormat;

    #[test]
    fn scalar_float_binary_reg_encodes_all_aliasing_cases_without_early_clobber() {
        let physical = crate::validated_aarch64_physical_register_model();
        let catalog = crate::aarch64_register_constraint_catalog_for(physical);
        let row = catalog
            .constraint(target_aarch64::AARCH64_SCALAR_FLOAT_BINARY_REG)
            .expect("AARCH64_SCALAR_FLOAT_BINARY_REG row");
        assert!(
            row.operands.iter().all(|op| !op.early_clobber),
            "ScalarFloatBinaryReg operands must not require early_clobber"
        );
        let nzcv = named_units("nzcv");
        assert_eq!(row.clobbers, nzcv);

        let view = |name: &str| physical.model().view_named(name).unwrap().id;
        let alt = MachineAlternativeKey {
            family: Fam::ScalarFloatBinaryReg,
            variant: 0,
        };
        let cases = [
            ("d0", "d1", "d0"),
            ("d0", "d1", "d1"),
            ("d3", "d3", "d3"),
            ("d1", "d2", "d0"),
        ];
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            for op in [
                Op::Add,
                Op::Subtract,
                Op::Multiply,
                Op::Divide,
                Op::Minimum,
                Op::Maximum,
            ] {
                let form = IeeeFloatArithmeticForm {
                    operation: op,
                    format,
                };
                for (lhs, rhs, dst) in cases {
                    let encoded = encode(
                        physical,
                        Kind::ScalarFloatBinaryReg { form },
                        alt,
                        &[view(lhs), view(rhs), view(dst)],
                    )
                    .expect("all aliasing patterns must encode");
                    let expected_len = if matches!(op, Op::Minimum | Op::Maximum) {
                        8
                    } else {
                        4
                    };
                    assert_eq!(encoded.bytes.len(), expected_len);
                    assert!(encoded.footprint.writes_nzcv);
                    assert_eq!(encoded.footprint.encoded.implicit_unit_clobbers, nzcv);
                }
            }
        }

        // Exact encoding spot-checks:
        // fsub d0, d0, d1 -> 0x1e61_3800
        let fsub_in_place = encode(
            physical,
            Kind::ScalarFloatBinaryReg {
                form: IeeeFloatArithmeticForm {
                    operation: Op::Subtract,
                    format: IeeeFloatFormat::Binary64,
                },
            },
            alt,
            &[view("d0"), view("d1"), view("d0")],
        )
        .unwrap();
        assert_eq!(fsub_in_place.bytes, 0x1e61_3800_u32.to_le_bytes());

        // Minimum(d1, d2) -> d0: fcmp d2, d1 (0x1e61_2040); fcsel d0, d1, d2, gt (0x1e62_cc20)
        let fmin = encode(
            physical,
            Kind::ScalarFloatBinaryReg {
                form: IeeeFloatArithmeticForm {
                    operation: Op::Minimum,
                    format: IeeeFloatFormat::Binary64,
                },
            },
            alt,
            &[view("d1"), view("d2"), view("d0")],
        )
        .unwrap();
        assert_eq!(
            fmin.bytes,
            [0x1e61_2040_u32, 0x1e62_cc20_u32]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>()
        );

        // Maximum(d5, d7) -> d5 (dst == lhs): fcmp d5, d7; fcsel d5, d5, d7, gt (0x1e67_cca5)
        let fmax_alias = encode(
            physical,
            Kind::ScalarFloatBinaryReg {
                form: IeeeFloatArithmeticForm {
                    operation: Op::Maximum,
                    format: IeeeFloatFormat::Binary64,
                },
            },
            alt,
            &[view("d5"), view("d7"), view("d5")],
        )
        .unwrap();
        assert_eq!(
            fmax_alias.bytes,
            [0x1e67_20a0_u32, 0x1e67_cca5_u32]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect::<Vec<_>>()
        );
    }
}
