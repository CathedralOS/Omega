// Defines `RegisterConstraintKey` constants and ranges for System V AMD64 and Microsoft x64 calls and returns.

use register_model::{
    PreservationConvention, RegisterConstraintKey as Key, ValidatedPhysicalRegisterModel,
};
use target::{Architecture, NativeTarget, ObjectFormat};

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
    (12..17).map(Key::call).collect()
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

pub fn x86_64_microsoft_register_unit_call_keys() -> Vec<Key> {
    (720..725).map(Key::call).collect()
}

pub fn x86_64_system_v_register_call_keys() -> Vec<Key> {
    (2..12).map(Key::call).collect()
}

pub fn x86_64_system_v_aggregate_call_keys() -> Vec<Key> {
    // Each result width has ten rows, in argument order including private calls.
    (1000..1020).map(Key::call).collect()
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

pub const X86_64_SYSTEM_V_RETURN: Key = Key::ret(0);

pub const X86_64_MICROSOFT_RETURN: Key = Key::ret(1);

pub const X86_64_SYSTEM_V_RETURN_UNIT: Key = Key::ret(2);

pub const X86_64_MICROSOFT_RETURN_UNIT: Key = Key::ret(3);
