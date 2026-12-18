//! An RV64 integer register has one unit and one view with its hardware number.
//! Keep a0–a7 free for parallel argument delivery and t0–t6 for binding and
//! address expansion. The allocator owns s1–s11 and the frame chain owns s0.

use std::sync::LazyLock;

use calling_conventions::{
    MachineRegister, RISCV_ARGUMENT_REGISTERS, RISCV_CALLEE_SAVED_REGISTERS,
};
use register_model::{
    PhysicalModelBuilder, PreservationConvention, RegisterClassId, RegisterUnitId,
    RegisterUnitKind, RegisterViewId, RegisterWriteSemantics, ValidatedPhysicalRegisterModel,
    validate_physical_register_model,
};
use target::Architecture;

pub fn riscv64_register(view: RegisterViewId) -> Option<MachineRegister> {
    (view.0 < 32).then_some(MachineRegister::RiscvX(view.0 as u8))
}

pub fn validated_riscv64_physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    static MODEL: LazyLock<ValidatedPhysicalRegisterModel> = LazyLock::new(|| {
        let mut builder = PhysicalModelBuilder::with_classes(&["gpr64"]);
        for number in 0..32 {
            let name = format!("x{number}");
            let kind = if number == 2 {
                RegisterUnitKind::StackPointer
            } else {
                RegisterUnitKind::IntegerLane
            };
            let unit = builder.unit(name.clone(), 64, kind);
            builder.view(
                name,
                RegisterClassId(0),
                vec![unit],
                vec![unit],
                64,
                RegisterWriteSemantics::ExactView,
                number != 8 && RISCV_CALLEE_SAVED_REGISTERS.contains(&number),
            );
        }
        // zero is hardwired. sp is reserved, gp and tp are platform state.
        let fixed = [0, 2, 3, 4].map(RegisterUnitId).to_vec();
        let callee_saved = RISCV_CALLEE_SAVED_REGISTERS
            .map(|number| RegisterUnitId(number.into()))
            .to_vec();
        let convention = PreservationConvention {
            name: "lp64d".into(),
            argument_views: RISCV_ARGUMENT_REGISTERS
                .map(|number| RegisterViewId(number.into()))
                .collect(),
            result_views: vec![RegisterViewId(10), RegisterViewId(11)],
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
    }

    #[test]
    fn lp64d_register_roles_and_call_clobbers_agree() {
        let physical = validated_riscv64_physical_register_model();
        let model = physical.model();
        let convention = model.convention_named("lp64d").unwrap();
        assert_eq!(
            convention.argument_views,
            (10..18).map(RegisterViewId).collect::<Vec<_>>()
        );
        assert_eq!(
            convention.result_views,
            [RegisterViewId(10), RegisterViewId(11)]
        );
        assert_eq!(convention.fixed, [0, 2, 3, 4].map(RegisterUnitId));
        assert_eq!(model.views.len(), 32);
        let clobbers = calling_conventions::CallingPolicy::RiscvLp64d.ordinary_clobbers();
        for view in &model.views {
            let number = view.id.0;
            let register = riscv64_register(view.id).unwrap();
            assert_eq!(
                crate::fixed_register_view(physical, register),
                Some(view.id)
            );
            assert_eq!(view.allocatable, matches!(number, 9 | 18..=27));
            assert_eq!(
                clobbers.contains(register),
                convention.caller_saved.contains(&RegisterUnitId(number))
            );
        }
        assert_eq!(riscv64_register(RegisterViewId(32)), None);
    }
}
