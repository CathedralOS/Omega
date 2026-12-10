use register_model::{
    PreservationConvention, RegisterConstraintKey, ValidatedPhysicalRegisterModel,
};
use target::{Architecture, NativeTarget, ObjectFormat};

pub fn aarch64_preservation_convention_for_target(
    model: &ValidatedPhysicalRegisterModel,
    target: NativeTarget,
) -> Option<&PreservationConvention> {
    if target.architecture != Architecture::Aarch64 {
        return None;
    }
    let name = match target.object_format {
        ObjectFormat::Elf => "aapcs64",
        // Apple and Windows both reserve x18 for the platform; the
        // convention carries Darwin's name because Apple introduced it.
        ObjectFormat::MachO | ObjectFormat::Coff => "darwin-aapcs64",
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent => return None,
    };
    model.model().convention_named(name)
}

pub const AARCH64_AAPCS64_CALL: RegisterConstraintKey = RegisterConstraintKey::call(0);

pub const AARCH64_DARWIN_CALL: RegisterConstraintKey = RegisterConstraintKey::call(1);

pub fn aarch64_darwin_register_call_keys() -> Vec<RegisterConstraintKey> {
    (11..=19)
        .chain(40000..40007)
        .map(RegisterConstraintKey::call)
        .collect()
}

pub fn aarch64_register_aggregate_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 1020 } else { 1000 };
    (first..first + 18)
        .map(RegisterConstraintKey::call)
        .collect()
}

pub fn aarch64_register_aggregate_return_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 12 } else { 10 };
    (first..first + 2).map(RegisterConstraintKey::ret).collect()
}

pub fn aarch64_aapcs64_register_unit_call_keys() -> Vec<RegisterConstraintKey> {
    (700..=715).map(RegisterConstraintKey::call).collect()
}

pub fn aarch64_darwin_register_unit_call_keys() -> Vec<RegisterConstraintKey> {
    (720..=735).map(RegisterConstraintKey::call).collect()
}

pub fn aarch64_aapcs64_register_call_keys() -> Vec<RegisterConstraintKey> {
    [3, 4, 2, 5, 6, 7, 8, 9, 10]
        .into_iter()
        .chain(40007..40014)
        .map(RegisterConstraintKey::call)
        .collect()
}

/// Ordinary integer inputs used to derive mixed-bank and aggregate rows.
pub fn aarch64_register_unit_call_keys(darwin: bool) -> Vec<RegisterConstraintKey> {
    let first = if darwin { 720 } else { 700 };
    (first..first + 9)
        .map(RegisterConstraintKey::call)
        .collect()
}

pub fn aarch64_aapcs64_normalized_foreign_call_keys() -> Vec<RegisterConstraintKey> {
    vec![RegisterConstraintKey::call(3000)]
}

pub fn aarch64_darwin_normalized_foreign_call_keys() -> Vec<RegisterConstraintKey> {
    vec![RegisterConstraintKey::call(3300)]
}

pub const AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64: RegisterConstraintKey =
    RegisterConstraintKey::call(2);

pub const AARCH64_AAPCS64_RETURN: RegisterConstraintKey = RegisterConstraintKey::ret(0);

pub const AARCH64_DARWIN_RETURN: RegisterConstraintKey = RegisterConstraintKey::ret(1);

pub const AARCH64_AAPCS64_RETURN_UNIT: RegisterConstraintKey = RegisterConstraintKey::ret(2);

pub const AARCH64_DARWIN_RETURN_UNIT: RegisterConstraintKey = RegisterConstraintKey::ret(3);
