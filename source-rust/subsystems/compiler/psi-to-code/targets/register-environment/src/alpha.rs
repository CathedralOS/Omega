//! Alpha's 256 non-aliasing 64-bit registers have one view per unit.
//! Unit and view IDs are the tape's register number.

use std::sync::LazyLock;

use calling_conventions::{
    ALPHA_ALLOCATABLE_REGISTERS, ALPHA_ARGUMENT_REGISTERS, ALPHA_CALLEE_SAVED_REGISTERS,
    MachineRegister,
};
use register_model::{
    PhysicalModelBuilder, PreservationConvention, RegisterClassId, RegisterUnitId,
    RegisterUnitKind, RegisterViewId, RegisterWriteSemantics, ValidatedPhysicalRegisterModel,
    validate_physical_register_model,
};
use target::Architecture;

pub fn alpha_register(view: RegisterViewId) -> Option<MachineRegister> {
    u8::try_from(view.0).ok().map(MachineRegister::Alpha)
}

pub fn validated_alpha_physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    static MODEL: LazyLock<ValidatedPhysicalRegisterModel> = LazyLock::new(|| {
        let mut builder = PhysicalModelBuilder::with_classes(&["gpr64"]);
        for number in 0..=u8::MAX {
            let name: std::sync::Arc<str> = format!("r{number}").into();
            let unit = builder.unit(
                std::sync::Arc::clone(&name),
                64,
                RegisterUnitKind::IntegerLane,
            );
            builder.view(
                name,
                RegisterClassId(0),
                vec![unit],
                vec![unit],
                64,
                RegisterWriteSemantics::ExactView,
                ALPHA_ALLOCATABLE_REGISTERS.contains(&number),
            );
        }
        // R1 and R2 carry spill addressing state across calls.
        let fixed = vec![RegisterUnitId(1), RegisterUnitId(2)];
        let callee_saved: Vec<_> = ALPHA_CALLEE_SAVED_REGISTERS
            .map(|register_number| RegisterUnitId(register_number.into()))
            .collect();
        let convention = PreservationConvention {
            name: "alpha".into(),
            argument_views: ALPHA_ARGUMENT_REGISTERS
                .map(|register_number| RegisterViewId(register_number.into()))
                .collect(),
            result_views: vec![RegisterViewId(0)],
            caller_saved: register_model::complement(&builder.unit_ids(), &fixed, &callee_saved),
            callee_saved,
            fixed,
            stack_alignment: 16,
            red_zone_bytes: 0,
        };
        validate_physical_register_model(builder.finish(
            Architecture::Alpha,
            vec![convention],
            vec![],
        ))
        .expect("valid Alpha physical register model")
    });
    &MODEL
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_call_policy_and_physical_preservation_agree_for_every_register() {
        let model = validated_alpha_physical_register_model().model();
        let abi = model.convention_named("alpha").unwrap();
        assert_eq!(
            abi.argument_views,
            (16..24).map(RegisterViewId).collect::<Vec<_>>()
        );
        assert_eq!(abi.result_views, [RegisterViewId(0)]);
        assert_eq!(abi.fixed, [RegisterUnitId(1), RegisterUnitId(2)]);
        assert_eq!(
            abi.callee_saved,
            (24..32).map(RegisterUnitId).collect::<Vec<_>>()
        );
        let clobbers = calling_conventions::CallingPolicy::Alpha.ordinary_clobbers();
        for number in 0..=u8::MAX {
            assert_eq!(
                abi.caller_saved.contains(&RegisterUnitId(number.into())),
                clobbers.contains(MachineRegister::Alpha(number)),
            );
        }
    }

    #[test]
    fn allocation_window_excludes_fixed_scratch_and_staging_registers() {
        let model = validated_alpha_physical_register_model();
        assert_eq!(model.model().views.len(), 256);
        for (index, view) in model.model().views.iter().enumerate() {
            assert_eq!(
                alpha_register(view.id),
                Some(MachineRegister::Alpha(u8::try_from(index).unwrap()))
            );
            assert_eq!(view.allocatable, (16..32).contains(&index));
        }
        assert_eq!(alpha_register(RegisterViewId(256)), None);
    }
}
