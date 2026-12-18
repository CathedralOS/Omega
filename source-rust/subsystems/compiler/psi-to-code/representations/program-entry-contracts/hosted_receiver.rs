// Support module validating hosted receiver entry arguments, physical ABI contracts, and private entry RAM custody.

use crate::issuer::ProgramEntryContractIssuer;
use crate::{ProgramEntryPhysicalContractPlan, SelectedProgramEntrySignature};
use diagnostics::Diagnostic;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedHostedReceiver {
    source: SelectedProgramEntrySignature,
    checked_entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
    physical: ProgramEntryPhysicalContractPlan,
    private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>,
}

impl AdmittedHostedReceiver {
    pub fn issue(
        _issuer: ProgramEntryContractIssuer,
        source: SelectedProgramEntrySignature,
        checked_entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
        physical: ProgramEntryPhysicalContractPlan,
        private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>,
    ) -> Self {
        Self {
            source,
            checked_entry,
            physical,
            private_entry_ram,
        }
    }

    pub fn source(&self) -> &SelectedProgramEntrySignature {
        &self.source
    }

    pub fn checked_entry(&self) -> &psi_publication_records::CheckedProgramEntryTerminalReceipt {
        &self.checked_entry
    }

    pub fn physical_contract(&self) -> &ProgramEntryPhysicalContractPlan {
        &self.physical
    }

    pub fn private_entry_ram(&self) -> &[psi_entry_memory::CheckedPrivateEntryRamRecipe] {
        &self.private_entry_ram
    }
}

struct PhysicalContractRow {
    profile: target::TargetProfile,
    parameter_type_identities: &'static [&'static str],
    result_type_identity: &'static str,
}

fn physical_contract_row(target: target::NativeTarget) -> Option<PhysicalContractRow> {
    use target::entry_contract::{
        LINUX_ARM64_I32_TYPE_IDENTITY, LINUX_ARM64_U64_TYPE_IDENTITY,
        LINUX_RISCV64_I32_TYPE_IDENTITY, LINUX_RISCV64_U64_TYPE_IDENTITY,
        LINUX_X86_64_ADDRESS_TYPE_IDENTITY, LINUX_X86_64_I32_TYPE_IDENTITY,
        MACOS_ARM64_ADDRESS_TYPE_IDENTITY, MACOS_ARM64_I32_TYPE_IDENTITY,
        MACOS_X86_64_ADDRESS_TYPE_IDENTITY, MACOS_X86_64_I32_TYPE_IDENTITY,
        UNIT_RESULT_TYPE_IDENTITY, WASM32_WASI_P2_I32_TYPE_IDENTITY,
        WINDOWS_ARM64_U32_TYPE_IDENTITY, WINDOWS_X86_64_U32_TYPE_IDENTITY,
    };
    Some(if target == target::NativeTarget::macos_arm64() {
        PhysicalContractRow {
            profile: target::TargetProfile::MacosArm64,
            parameter_type_identities: &[
                MACOS_ARM64_I32_TYPE_IDENTITY,
                MACOS_ARM64_ADDRESS_TYPE_IDENTITY,
                MACOS_ARM64_ADDRESS_TYPE_IDENTITY,
                MACOS_ARM64_ADDRESS_TYPE_IDENTITY,
            ],
            result_type_identity: MACOS_ARM64_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::macos_x64() {
        PhysicalContractRow {
            profile: target::TargetProfile::MacosX64,
            parameter_type_identities: &[
                MACOS_X86_64_I32_TYPE_IDENTITY,
                MACOS_X86_64_ADDRESS_TYPE_IDENTITY,
                MACOS_X86_64_ADDRESS_TYPE_IDENTITY,
                MACOS_X86_64_ADDRESS_TYPE_IDENTITY,
            ],
            result_type_identity: MACOS_X86_64_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::linux_x64() {
        PhysicalContractRow {
            profile: target::TargetProfile::LinuxX64,
            parameter_type_identities: &[LINUX_X86_64_ADDRESS_TYPE_IDENTITY],
            result_type_identity: LINUX_X86_64_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::linux_riscv64() {
        PhysicalContractRow {
            profile: target::TargetProfile::LinuxRiscv64,
            parameter_type_identities: &[LINUX_RISCV64_U64_TYPE_IDENTITY],
            result_type_identity: LINUX_RISCV64_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::linux_arm64() {
        PhysicalContractRow {
            profile: target::TargetProfile::LinuxArm64,
            parameter_type_identities: &[LINUX_ARM64_U64_TYPE_IDENTITY],
            result_type_identity: LINUX_ARM64_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::windows_x64() {
        PhysicalContractRow {
            profile: target::TargetProfile::WindowsX64,
            parameter_type_identities: &[],
            result_type_identity: WINDOWS_X86_64_U32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::windows_arm64() {
        PhysicalContractRow {
            profile: target::TargetProfile::WindowsArm64,
            parameter_type_identities: &[],
            result_type_identity: WINDOWS_ARM64_U32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::wasm32_wasi() {
        PhysicalContractRow {
            profile: target::TargetProfile::Wasm32Wasi,
            parameter_type_identities: &[],
            result_type_identity: UNIT_RESULT_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::wasm32_freestanding() {
        PhysicalContractRow {
            profile: target::TargetProfile::Wasm32Freestanding,
            parameter_type_identities: &[],
            result_type_identity: UNIT_RESULT_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::wasm32_wasi_p2() {
        PhysicalContractRow {
            profile: target::TargetProfile::Wasm32WasiP2,
            parameter_type_identities: &[],
            result_type_identity: WASM32_WASI_P2_I32_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::wasm64_wasi() {
        PhysicalContractRow {
            profile: target::TargetProfile::Wasm64Wasi,
            parameter_type_identities: &[],
            result_type_identity: UNIT_RESULT_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::alpha_bootstrap() {
        PhysicalContractRow {
            profile: target::TargetProfile::AlphaBootstrap,
            parameter_type_identities: &[],
            result_type_identity: UNIT_RESULT_TYPE_IDENTITY,
        }
    } else if target == target::NativeTarget::wasm64_freestanding() {
        PhysicalContractRow {
            profile: target::TargetProfile::Wasm64Freestanding,
            parameter_type_identities: &[],
            result_type_identity: UNIT_RESULT_TYPE_IDENTITY,
        }
    } else {
        return None;
    })
}

pub fn physical_contract_matches(
    physical: &ProgramEntryPhysicalContractPlan,
    target: target::NativeTarget,
) -> bool {
    let Some(row) = physical_contract_row(target) else {
        return false;
    };
    let slot = physical.target_slot();
    if !row.profile.recognizes_entry_slot(slot) {
        return false;
    }
    let Some(package) = slot.physical_contract_package else {
        return false;
    };
    let Some(expected) =
        calling_conventions::process_entry::exact_hosted_physical_boundary_entry_plan(package)
    else {
        return false;
    };
    let identities = physical.identities();
    physical.target_package() == package
        && physical.target_package_source_digest()
            == target::entry_contract::exact_physical_contract_package_source_digest(package)
        && !physical.requirement_identity().is_absent()
        && physical.parameter_type_identities().len() == row.parameter_type_identities.len()
        && physical
            .parameter_type_identities()
            .iter()
            .zip(row.parameter_type_identities.iter())
            .all(|(left, right)| Some(*left) == identities.index_of(right))
        && Some(physical.result_type_identity()) == identities.index_of(row.result_type_identity)
        && physical.boundary_entry_plan() == expected.plan()
        && physical.calling_plan_report_fingerprint() == expected.contract_report_fingerprint()
        && physical.guaranteed_entry_stack().is_none()
        && physical.guaranteed_entry_stack_application().is_none()
}

pub struct ReceiverArgumentInput<'a> {
    pub target: target::NativeTarget,
    pub admission: &'a target_vocabulary::publication::NativeEntryFacts,
    pub function: &'a target_vocabulary::publication::EmissionFunctionFacts,
    pub abi: &'a target_vocabulary::LegalizedFunctionAbi,
}

pub const fn supports_hosted_receiver_profile(profile: target::TargetProfile) -> bool {
    matches!(
        profile,
        target::TargetProfile::LinuxX64
            | target::TargetProfile::LinuxArm64
            | target::TargetProfile::MacosArm64
            | target::TargetProfile::WindowsX64
            | target::TargetProfile::WindowsArm64
    )
}

pub fn validate_entry_arguments(
    input: ReceiverArgumentInput<'_>,
    source: &SelectedProgramEntrySignature,
    checked_entry: &psi_publication_records::CheckedProgramEntryTerminalReceipt,
    private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
) -> Result<(), Diagnostic> {
    let ReceiverArgumentInput {
        target,
        admission,
        function,
        abi,
    } = input;
    use calling_conventions::CallingPolicy;
    let invalid = || invalid(target);
    if !supports_hosted_receiver_profile(source.target_slot().owner)
        || source.target_slot().owner.native_realization() != Some(target)
        || (private_entry_ram.is_empty()
            && source.target_slot().schema != target::ProgramEntrySchema::LinuxCliApplication)
    {
        return Err(invalid());
    }
    let identity = admission.terminal();
    let selected = checked_entry.terminal_entry();
    if checked_entry.source_signature_identity() != source.identity().bytes()
        || checked_entry.terminal_psi_identity() != identity
        || checked_entry.terminal_entry() != function.machine
        || admission
            .identities()
            .text(checked_entry.declaration().identity())
            != Some(source.declaration())
        || admission.entry() != selected
        || admission
            .entry_declaration()
            .and_then(|declaration| admission.identities().text(declaration.machine.identity()))
            != Some(source.declaration())
        || !matches!(
            function.result,
            operation_operands::values::AbstractFunctionResult::Unit
        )
        || !function.parameters.is_empty()
        || !function.entry_claims.is_empty()
        || function.attachment.is_some()
        || abi.call_plan.policy != CallingPolicy::native_for_target(target)
        || abi.call_plan.result.is_some()
    {
        return Err(invalid());
    }
    if !admission.admits_hosted_entry(identity, selected, source.target_slot().owner) {
        return Err(invalid());
    }
    if source.target_slot().schema == target::ProgramEntrySchema::LinuxCliApplication {
        let [formal] = function.structural_parameters.as_slice() else {
            return Err(invalid());
        };
        let [actual] = abi.structural_parameters.as_slice() else {
            return Err(invalid());
        };
        let [placement] = abi.call_plan.parameters.as_slice() else {
            return Err(invalid());
        };
        let [captured] = source.visible_parameters() else {
            return Err(invalid());
        };
        // The target presents (base, length). An ordinary Omega shared
        // parameter borrows the address of that two-word descriptor.
        let argument_register = if target == target::NativeTarget::linux_x64() {
            calling_conventions::MachineRegister::X86Rdi
        } else {
            calling_conventions::MachineRegister::Aarch64X(0)
        };
        if !private_entry_ram.is_empty()
            || formal.access != terminal_psi::StructuralAccess::SharedBorrow
            || captured.role() != crate::ProgramStorageEntryRootRole::ProcessArguments
            || actual.structural_type != formal.structural_type
            || actual.place != formal.place
            || actual.access != formal.access
            || actual.shape.byte_size != captured.value_shape().byte_size
            || actual.shape.alignment != captured.value_shape().alignment
            || actual.placement != *placement
            || !receiver_pointer_matches(
                actual.shape,
                placement,
                calling_conventions::IndirectPointerLocation::Register(argument_register),
            )
        {
            return Err(Diagnostic::error(format!(
                "Linux CLI entry cannot lend its argument descriptor at {placement:?}"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid));
        }
        return Ok(());
    }
    if !source.visible_parameters().is_empty()
        || function.structural_parameters.len() != private_entry_ram.len()
        || abi.structural_parameters.len() != private_entry_ram.len()
        || abi.call_plan.parameters.len() != private_entry_ram.len()
    {
        return Err(invalid());
    }
    for (ordinal, parameter) in function.structural_parameters.iter().enumerate() {
        let index =
            recipe_index_for_runtime_position(private_entry_ram, ordinal).ok_or_else(invalid)?;
        let recipe = private_entry_ram.get(index).ok_or_else(invalid)?;
        let actual = abi
            .structural_parameters
            .get(ordinal)
            .filter(|native| native.place == parameter.place)
            .or_else(|| {
                abi.structural_parameters
                    .iter()
                    .find(|native| native.place == parameter.place)
            })
            .ok_or_else(invalid)?;
        if recipe.terminal() != identity
            || recipe.target() != source.target_slot().owner.target_name()
            || recipe.input().machine != selected
            || recipe.parameter() != parameter
            || actual.structural_type != parameter.structural_type
            || actual.access != parameter.access
            || actual.shape.byte_size as usize != recipe.contents().len()
            || (actual.shape.alignment as u64) < recipe.alignment()
            || !receiver_pointer_matches(
                actual.shape,
                &actual.placement,
                if target == target::NativeTarget::windows_x64() {
                    use calling_conventions::{IndirectPointerLocation, MachineRegister};
                    match ordinal {
                        0 => IndirectPointerLocation::Register(MachineRegister::X86Rcx),
                        1 => IndirectPointerLocation::Register(MachineRegister::X86Rdx),
                        2 => IndirectPointerLocation::Register(MachineRegister::X86R8),
                        3 => IndirectPointerLocation::Register(MachineRegister::X86R9),
                        // Microsoft x64 reserves 32 bytes of home/shadow space before the 5th argument.
                        4 => IndirectPointerLocation::Stack {
                            stack_byte_offset: 32,
                            alignment: 8,
                        },
                        _ => return Err(invalid()),
                    }
                } else {
                    calling_conventions::IndirectPointerLocation::Register(
                        if target.architecture == target::Architecture::Aarch64 {
                            (ordinal < 8).then_some(calling_conventions::MachineRegister::Aarch64X(
                                ordinal as u8,
                            ))
                        } else {
                            linux_argument_register(ordinal)
                        }
                        .ok_or_else(invalid)?,
                    )
                },
            )
            || abi.call_plan.parameters.get(ordinal) != Some(&actual.placement)
        {
            return Err(invalid());
        }
    }
    Ok(())
}

fn receiver_pointer_matches(
    shape: calling_conventions::ValueShape,
    placement: &calling_conventions::ValuePlacement,
    pointer: calling_conventions::IndirectPointerLocation,
) -> bool {
    use calling_conventions::{ValueClass, ValueLocation};
    shape.class == ValueClass::BorrowedReference
        && shape.alignment.is_power_of_two()
        && placement.shape == shape
        && matches!(
            placement.locations.as_slice(),
            [ValueLocation::Indirect {
                pointer: actual,
                copy_stack_byte_offset: None,
                byte_size,
                alignment,
            }] if *actual == pointer && *byte_size == shape.byte_size && *alignment == shape.alignment
        )
}

const fn linux_argument_register(ordinal: usize) -> Option<calling_conventions::MachineRegister> {
    use calling_conventions::MachineRegister::*;
    match ordinal {
        0 => Some(X86Rdi),
        1 => Some(X86Rsi),
        2 => Some(X86Rdx),
        3 => Some(X86Rcx),
        4 => Some(X86R8),
        5 => Some(X86R9),
        _ => None,
    }
}

pub fn invalid(target: target::NativeTarget) -> Diagnostic {
    Diagnostic::error(format!(
        "installed private entry RAM lost exact contract, storage, or entry custody for {target:?}"
    ))
    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid)
}

pub fn recipe_index_for_runtime_position(
    recipes: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
    ordinal: usize,
) -> Option<usize> {
    recipes
        .iter()
        .position(|recipe| recipe.input().runtime_position as usize == ordinal)
}
