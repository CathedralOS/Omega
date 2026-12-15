//! Alpha's 256 non-aliasing 64-bit registers have one view per unit.
//! Unit and view IDs are the tape's register number.

use std::sync::LazyLock;

use calling_conventions::{ALPHA_ARGUMENT_REGISTERS, MachineRegister};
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
            let name = format!("r{number}");
            let unit = builder.unit(name.clone(), 64, RegisterUnitKind::IntegerLane);
            builder.view(
                name,
                RegisterClassId(0),
                vec![unit],
                vec![unit],
                64,
                RegisterWriteSemantics::ExactView,
                ALPHA_ARGUMENT_REGISTERS.contains(&number),
            );
        }
        // R1 and R2 carry spill addressing state across calls.
        let fixed = vec![RegisterUnitId(1), RegisterUnitId(2)];
        let convention = PreservationConvention {
            name: "alpha".into(),
            argument_views: ALPHA_ARGUMENT_REGISTERS
                .map(|n| RegisterViewId(n.into()))
                .collect(),
            result_views: vec![RegisterViewId(0)],
            caller_saved: builder
                .unit_ids()
                .into_iter()
                .filter(|unit| !fixed.contains(unit))
                .collect(),
            callee_saved: Vec::new(),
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
    fn allocation_window_excludes_fixed_scratch_and_staging_registers() {
        let model = validated_alpha_physical_register_model();
        assert_eq!(model.model().views.len(), 256);
        for (index, view) in model.model().views.iter().enumerate() {
            assert_eq!(
                alpha_register(view.id),
                Some(MachineRegister::Alpha(u8::try_from(index).unwrap()))
            );
            assert_eq!(view.allocatable, (16..128).contains(&index));
        }
        assert_eq!(alpha_register(RegisterViewId(256)), None);
    }
}
