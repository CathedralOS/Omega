use super::{
    AARCH64_AAPCS64_RETURN, AARCH64_DARWIN_RETURN, aarch64_mixed_unit_call_keys,
    aarch64_register_unit_call_keys,
};
use register_model::{
    FloatScalarCallRoster, RegisterConstraintKey, RegisterInstructionConstraint,
    ValidatedPhysicalRegisterModel,
};
pub fn aarch64_float_scalar_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let count = input_keys(darwin).len() + aarch64_mixed_unit_call_keys(darwin).len();
    (0..count)
        .map(|ordinal| {
            RegisterConstraintKey::call((if darwin { 1800 } else { 1600 }) + ordinal as u32)
        })
        .collect()
}

pub fn aarch64_float_scalar_return_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    vec![RegisterConstraintKey::ret(if darwin { 1601 } else { 1600 })]
}

fn input_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    aarch64_register_unit_call_keys(darwin)
        .into_iter()
        .chain(aarch64_mixed_unit_call_keys(darwin))
        .collect()
}

pub(super) fn rosters() -> [FloatScalarCallRoster; 2] {
    [false, true].map(|darwin| FloatScalarCallRoster {
        inputs: input_keys(darwin),
        mixed: aarch64_mixed_unit_call_keys(darwin),
        keys: aarch64_float_scalar_call_keys(darwin),
        return_base: if darwin {
            AARCH64_DARWIN_RETURN
        } else {
            AARCH64_AAPCS64_RETURN
        },
        return_key: aarch64_float_scalar_return_keys(darwin)[0],
    })
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    register_model::append_float_scalar_call_constraints(
        constraints,
        model,
        ["d0", "x0"],
        &rosters(),
    );
}

#[cfg(test)]
mod tests;
