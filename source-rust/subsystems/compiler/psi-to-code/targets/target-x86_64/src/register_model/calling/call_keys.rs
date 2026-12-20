// Defines stable `RegisterConstraintKey` constants and ranges for System V AMD64 and Microsoft x64 calls and returns.

use register_model::{
    PreservationConvention, RegisterConstraintKey as Key, ValidatedPhysicalRegisterModel,
};
use target::{Architecture, NativeTarget, ObjectFormat};

pub const X86_64_MICROSOFT_CALL_UNIT: Key = Key::call(700);

pub fn x86_64_preservation_convention_for_target(
    model: &ValidatedPhysicalRegisterModel,
    target: NativeTarget,
) -> Option<&PreservationConvention> {
    if target.architecture != Architecture::X86_64 {
        return None;
    }
    let name = match target.object_format {
        ObjectFormat::Elf | ObjectFormat::MachO => "system-v-amd64",
        ObjectFormat::Coff => "microsoft-x64",
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            return None;
        }
    };
    model.model().convention_named(name)
}

pub const X86_64_SYSTEM_V_CALL: Key = Key::call(0);

pub const X86_64_MICROSOFT_CALL: Key = Key::call(1);

pub fn x86_64_microsoft_register_call_keys() -> Vec<Key> {
    (10..=14).map(Key::call).collect()
}

pub(super) fn system_v_abi_unit_keys() -> Vec<Key> {
    (740..=746).map(Key::call).collect()
}

pub(super) fn private_unit_keys() -> impl Iterator<Item = Key> {
    (747..=749).map(Key::call)
}

pub fn x86_64_system_v_register_unit_call_keys() -> Vec<Key> {
    system_v_abi_unit_keys()
        .into_iter()
        .chain(private_unit_keys())
        .collect()
}

// Arity 2 retains legacy key `700` (`X86_64_MICROSOFT_CALL_UNIT`); other arities use `720 + arity`.
pub fn x86_64_microsoft_register_unit_call_keys() -> Vec<Key> {
    (0..=4)
        .map(|arity| Key::call(if arity == 2 { 700 } else { 720 + arity }))
        .collect()
}

// Arity 2 retains legacy key `3` (`X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64`).
pub fn x86_64_system_v_register_call_keys() -> Vec<Key> {
    [4, 5, 3, 6, 7, 8, 9, 15, 16, 17]
        .into_iter()
        .map(Key::call)
        .collect()
}

pub fn x86_64_system_v_aggregate_call_keys() -> Vec<Key> {
    // Keep the existing keys for both result widths.
    (1000..1007)
        .chain(1014..1017)
        .chain(1007..1014)
        .chain(1017..1020)
        .map(Key::call)
        .collect()
}

pub fn x86_64_system_v_aggregate_return_keys() -> Vec<Key> {
    (10..12).map(Key::ret).collect()
}

pub fn x86_64_microsoft_aggregate_call_keys() -> Vec<Key> {
    (1020..1025).map(Key::call).collect()
}

pub fn x86_64_microsoft_aggregate_return_keys() -> Vec<Key> {
    vec![Key::ret(12)]
}

pub fn x86_64_system_v_normalized_foreign_call_keys() -> Vec<Key> {
    vec![Key::call(3000)]
}

pub fn x86_64_microsoft_normalized_foreign_call_keys() -> Vec<Key> {
    vec![Key::call(3300)]
}

pub const X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64: Key = Key::call(3);

pub const X86_64_SYSTEM_V_RETURN: Key = Key::ret(0);

pub const X86_64_MICROSOFT_RETURN: Key = Key::ret(1);

pub const X86_64_SYSTEM_V_RETURN_UNIT: Key = Key::ret(2);

pub const X86_64_MICROSOFT_RETURN_UNIT: Key = Key::ret(3);
