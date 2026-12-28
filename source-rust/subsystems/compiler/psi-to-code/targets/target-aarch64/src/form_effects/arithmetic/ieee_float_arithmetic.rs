// Declares implicit `FPCR` reads, scratch clobbers, and trap/barrier effects
// for AArch64 nearest-mode IEEE floating-point arithmetic forms.

use register_model::{RegisterConstraintKey, RegisterUnitId};
use selected_instructions::{
    IeeeFloatArithmeticForm, MachineEffectDeclaration, MachineEncodedEffects,
};

pub fn view_units(name: &str) -> Vec<RegisterUnitId> {
    crate::aarch64_physical_register_model_ref()
        .view_named(name)
        .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"))
        .units
        .clone()
}

pub fn implicit_uses() -> Vec<RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    units.slice(units.fpcr_units).to_vec()
}

pub fn clobbers() -> Vec<RegisterUnitId> {
    let units = crate::form_effects::cached_units();
    units.slice(units.ieee_float_clobbers).to_vec()
}

pub fn effects(form: IeeeFloatArithmeticForm) -> MachineEncodedEffects {
    MachineEncodedEffects::ieee_float_v1(form, implicit_uses(), clobbers(), None)
}

pub fn declaration(
    form: IeeeFloatArithmeticForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::ieee_float_arithmetic(
        form,
        constraint,
        crate::float_sizes::ieee_float_arithmetic_size(form),
        effects(form),
        false,
    )
}
