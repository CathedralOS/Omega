//! RV64GC integer (x0–x31) and floating-point (f0–f31) register banks.
//! Keep a0–a7 / fa0–fa7 free for parallel argument delivery and t0–t6 / ft0–ft11
//! for binding and address expansion. The allocator owns s1–s11 and fs0–fs11;
//! the frame chain owns s0.

use std::sync::LazyLock;

use calling_conventions::{
    MachineRegister, RISCV_ARGUMENT_REGISTERS, RISCV_CALLEE_SAVED_REGISTERS,
    RISCV_FLOAT_ARGUMENT_REGISTERS, RISCV_FLOAT_CALLEE_SAVED_REGISTERS,
};
use register_model::{
    PhysicalModelBuilder, PreservationConvention, RegisterClassId, RegisterUnitId,
    RegisterUnitKind, RegisterViewId, RegisterWriteSemantics, ValidatedPhysicalRegisterModel,
    validate_physical_register_model,
};
use target::Architecture;

pub const fn riscv64_register(view: RegisterViewId) -> Option<MachineRegister> {
    match view.0 {
        0..=31 => Some(MachineRegister::RiscvX(view.0 as u8)),
        32..=63 => Some(MachineRegister::RiscvF((view.0 - 32) as u8)),
        _ => None,
    }
}

// Both GPR (`s0`/`s1`/`s2..s11`) and FPR (`fs0`/`fs1`/`fs2..fs11`) share the same
// callee-saved architectural register numbers in RV64 LP64D.
#[inline]
const fn is_riscv_callee_saved_reg(number: u8) -> bool {
    matches!(number, 8 | 9 | 18..=27)
}

pub fn validated_riscv64_physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    static MODEL: LazyLock<ValidatedPhysicalRegisterModel> = LazyLock::new(|| {
        let mut builder = PhysicalModelBuilder::with_classes(&["gpr64", "fpr64"]);
        for number in 0..32u8 {
            let name: std::sync::Arc<str> = format!("x{number}").into();
            let kind = if number == 2 {
                RegisterUnitKind::StackPointer
            } else {
                RegisterUnitKind::IntegerLane
            };
            let unit = builder.unit(std::sync::Arc::clone(&name), 64, kind);
            builder.view(
                name,
                RegisterClassId(0),
                vec![unit],
                vec![unit],
                64,
                RegisterWriteSemantics::ExactView,
                number != 8 && is_riscv_callee_saved_reg(number),
            );
        }
        for number in 0..32u8 {
            let name: std::sync::Arc<str> = format!("f{number}").into();
            let unit = builder.unit(
                std::sync::Arc::clone(&name),
                64,
                RegisterUnitKind::VectorLane,
            );
            builder.view(
                name,
                RegisterClassId(1),
                vec![unit],
                vec![unit],
                64,
                RegisterWriteSemantics::ExactView,
                is_riscv_callee_saved_reg(number),
            );
        }
        // zero is hardwired. sp is reserved, gp and tp are platform state.
        let fixed = [0, 2, 3, 4].map(RegisterUnitId).to_vec();
        let callee_saved: Vec<RegisterUnitId> = RISCV_CALLEE_SAVED_REGISTERS
            .into_iter()
            .map(|number| RegisterUnitId(number.into()))
            .chain(
                RISCV_FLOAT_CALLEE_SAVED_REGISTERS
                    .into_iter()
                    .map(|number| RegisterUnitId(32 + u16::from(number))),
            )
            .collect();
        let convention = PreservationConvention {
            name: "lp64d".into(),
            argument_views: RISCV_ARGUMENT_REGISTERS
                .map(|number| RegisterViewId(number.into()))
                .chain(
                    RISCV_FLOAT_ARGUMENT_REGISTERS
                        .map(|number| RegisterViewId(32 + u16::from(number))),
                )
                .collect(),
            // `x10`/`x11` (a0/a1) and `f10`/`f11` (fa0/fa1, view IDs 32 + 10/11).
            result_views: vec![
                RegisterViewId(10),
                RegisterViewId(11),
                RegisterViewId(42),
                RegisterViewId(43),
            ],
            caller_saved: register_model::complement(&builder.unit_ids(), &fixed, &callee_saved),
            callee_saved,
            fixed,
            stack_alignment: 16,
            red_zone_bytes: 0,
        };
        validate_physical_register_model(builder.finish(
            Architecture::Riscv64,
            vec![convention],
            vec![],
        ))
        .expect("valid RV64 LP64D physical register model")
    });
    &MODEL
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_add_accepts_exactly_the_signed_twelve_bit_range() {
        for (offset, accepted) in [(-2049, false), (-2048, true), (2047, true), (2048, false)] {
            assert_eq!(
                crate::admits_scalar_add_offset(Architecture::Riscv64, offset),
                accepted
            );
        }
        for (immediate, accepted) in [(0, true), (2047, true), (2048, false)] {
            assert_eq!(
                crate::admits_scalar_unsigned_immediate(Architecture::Riscv64, immediate),
                accepted
            );
        }
        for number in 0..32u8 {
            assert_eq!(
                is_riscv_callee_saved_reg(number),
                RISCV_CALLEE_SAVED_REGISTERS.contains(&number)
            );
            assert_eq!(
                is_riscv_callee_saved_reg(number),
                RISCV_FLOAT_CALLEE_SAVED_REGISTERS.contains(&number)
            );
        }
    }

    #[test]
    fn lp64d_register_roles_and_call_clobbers_agree() {
        let physical = validated_riscv64_physical_register_model();
        let model = physical.model();
        let convention = model.convention_named("lp64d").unwrap();
        assert_eq!(
            convention.argument_views,
            (10..18)
                .chain(42..50)
                .map(RegisterViewId)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            convention.result_views,
            [
                RegisterViewId(10),
                RegisterViewId(11),
                RegisterViewId(42),
                RegisterViewId(43),
            ]
        );
        assert_eq!(convention.fixed, [0, 2, 3, 4].map(RegisterUnitId));
        assert_eq!(model.views.len(), 64);
        let clobbers = calling_conventions::CallingPolicy::RiscvLp64d.ordinary_clobbers();
        for view in &model.views {
            let number = view.id.0;
            let register = riscv64_register(view.id).unwrap();
            assert_eq!(
                crate::fixed_register_view(physical, register),
                Some(view.id)
            );
            let expected_allocatable = if number < 32 {
                matches!(number, 9 | 18..=27)
            } else {
                matches!(number - 32, 8 | 9 | 18..=27)
            };
            assert_eq!(view.allocatable, expected_allocatable);
            assert_eq!(
                clobbers.contains(register),
                convention.caller_saved.contains(&RegisterUnitId(number))
            );
        }
        assert_eq!(riscv64_register(RegisterViewId(64)), None);
    }
}
