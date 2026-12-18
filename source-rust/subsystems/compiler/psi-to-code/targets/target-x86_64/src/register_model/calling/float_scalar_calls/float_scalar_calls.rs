// Floating-scalar call and return constraint rows for System V AMD64 and Microsoft x64.
//
// We derive the float-returning call rosters (`1600..` for System V, `1800..`
// for Microsoft) and single float-return keys (`1600` / `1601`) from the
// existing register-unit and mixed-unit call rows, delegating expansion to
// `register_model::append_float_scalar_call_constraints` with `xmm0` as the
// float result register and `rax` as its integer counterpart.

// Provenance: unit tests live in `float_scalar_calls/tests.rs`.

use super::{
    X86_64_MICROSOFT_RETURN, X86_64_SYSTEM_V_RETURN, x86_64_microsoft_mixed_unit_call_keys,
    x86_64_microsoft_register_unit_call_keys, x86_64_system_v_mixed_unit_call_keys,
    x86_64_system_v_register_unit_call_keys,
};
use register_model::{
    FloatScalarCallRoster, RegisterConstraintKey as Key, RegisterInstructionConstraint,
    ValidatedPhysicalRegisterModel,
};
pub fn x86_64_float_scalar_call_keys(microsoft: bool) -> Vec<Key> {
    let count = input_keys(microsoft).len() + mixed_keys(microsoft).len();
    (0..count)
        .map(|ordinal| Key::call((if microsoft { 1800 } else { 1600 }) + ordinal as u32))
        .collect()
}

pub fn x86_64_float_scalar_return_keys(microsoft: bool) -> Vec<Key> {
    vec![Key::ret(if microsoft { 1601 } else { 1600 })]
}

fn mixed_keys(microsoft: bool) -> Vec<Key> {
    if microsoft {
        x86_64_microsoft_mixed_unit_call_keys()
    } else {
        x86_64_system_v_mixed_unit_call_keys()
    }
}

fn input_keys(microsoft: bool) -> Vec<Key> {
    (if microsoft {
        x86_64_microsoft_register_unit_call_keys()
    } else {
        x86_64_system_v_register_unit_call_keys()
    })
    .into_iter()
    .chain(mixed_keys(microsoft))
    .collect()
}

pub(super) fn rosters() -> [FloatScalarCallRoster; 2] {
    [false, true].map(|microsoft| FloatScalarCallRoster {
        inputs: input_keys(microsoft),
        mixed: mixed_keys(microsoft),
        keys: x86_64_float_scalar_call_keys(microsoft),
        return_base: if microsoft {
            X86_64_MICROSOFT_RETURN
        } else {
            X86_64_SYSTEM_V_RETURN
        },
        return_key: x86_64_float_scalar_return_keys(microsoft)[0],
    })
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    register_model::append_float_scalar_call_constraints(
        constraints,
        model,
        ["xmm0", "rax"],
        &rosters(),
    );
}

#[cfg(test)]
mod tests;
