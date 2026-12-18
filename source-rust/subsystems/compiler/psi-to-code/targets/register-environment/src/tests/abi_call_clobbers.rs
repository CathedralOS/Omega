/*
We verify ABI call-clobber, preservation, and machine-effect catalog invariants
across all supported targets. We provide shared ABI matrix cases (`ScalarAbiCase`)
and effect-catalog inspection and mutation helpers consumed by the family-specific
effect test modules.
*/

fn sorted_unique<T: Ord>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut values: Vec<T> = items.into_iter().collect();
    values.sort_unstable();
    values.dedup();
    values
}

mod arithmetic_effects;
mod branch_effects;
mod call_effects;
mod cleanup_effects;
mod memory_effects;
mod provenance_effects;
mod register_calls;
mod return_effects;

use register_model::{
    PhysicalRegisterModel, PreparedRegisterConstraintCatalog, PreservationConvention,
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterUnitId, RegisterView,
};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineEffectCatalog,
    MachineEffectCatalogValidationError, MachineEffectDeclaration, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, PreparedMachineEffectCatalog, SelectedConstraintKeys,
};
use target::{Architecture, NativeTarget};
use target_aarch64::Aarch64MachineEffectCatalogValidationError as Aarch64EffectError;
use target_aarch64::{
    AARCH64_AAPCS64_CALL, AARCH64_DARWIN_CALL, aarch64_machine_effect_catalog,
    aarch64_preservation_convention_for_target, validate_aarch64_machine_effect_catalog,
};
use target_x86_64::X86_64MachineEffectCatalogValidationError as X86_64EffectError;
use target_x86_64::{
    X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_CALL_UNIT, X86_64_SYSTEM_V_CALL,
    validate_x86_64_machine_effect_catalog, x86_64_machine_effect_catalog,
    x86_64_preservation_convention_for_target,
};

use super::super::catalog::scalar_call_constraint_key;
use super::super::{ValidatedTargetRegisterEnvironment, baseline_target_register_environment};

#[derive(Clone, Copy)]
struct ScalarAbiCase {
    target: NativeTarget,
    convention: &'static str,
    call: RegisterConstraintKey,
    arguments: &'static [&'static str],
    result: &'static str,
    implicit_uses: &'static [&'static str],
    implicit_defs: &'static [&'static str],
    stack_alignment: u16,
    red_zone_bytes: u16,
    opposite_call: RegisterConstraintKey,
    integer_results: &'static [&'static str],
    float_result: &'static str,
    return_uses: &'static [&'static str],
    return_defs: &'static [&'static str],
}

fn named_view<'m>(
    model: &'m register_model::PhysicalRegisterModel,
    target: NativeTarget,
    x86_64: &str,
    aarch64: &str,
    missing: &'static str,
) -> &'m register_model::RegisterView {
    model
        .view_named(match target.architecture {
            Architecture::X86_64 => x86_64,
            Architecture::Aarch64 => aarch64,
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        })
        .expect(missing)
}

fn microsoft_x64(target: NativeTarget) -> ScalarAbiCase {
    ScalarAbiCase {
        target,
        convention: "microsoft-x64",
        call: X86_64_MICROSOFT_CALL,
        arguments: &["rcx", "rdx", "r8", "r9"],
        result: "rax",
        implicit_uses: &["rsp"],
        implicit_defs: &["rsp", "rip"],
        stack_alignment: 16,
        red_zone_bytes: 0,
        opposite_call: X86_64_SYSTEM_V_CALL,
        integer_results: &["rax", "rdx"],
        float_result: "xmm0",
        return_uses: &["rsp"],
        return_defs: &["rsp", "rip"],
    }
}

fn scalar_abi_cases() -> Vec<ScalarAbiCase> {
    vec![
        ScalarAbiCase {
            target: NativeTarget::linux_x64(),
            convention: "system-v-amd64",
            call: X86_64_SYSTEM_V_CALL,
            arguments: &["rdi", "rsi", "rdx", "rcx", "r8", "r9"],
            result: "rax",
            implicit_uses: &["rsp"],
            implicit_defs: &["rsp", "rip"],
            stack_alignment: 16,
            red_zone_bytes: 128,
            opposite_call: X86_64_MICROSOFT_CALL,
            integer_results: &["rax", "rdx"],
            float_result: "xmm0",
            return_uses: &["rsp"],
            return_defs: &["rsp", "rip"],
        },
        microsoft_x64(NativeTarget::windows_x64()),
        microsoft_x64(NativeTarget::uefi_x64()),
        ScalarAbiCase {
            target: NativeTarget::linux_arm64(),
            convention: "aapcs64",
            call: AARCH64_AAPCS64_CALL,
            arguments: &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
            result: "x0",
            implicit_uses: &["sp", "pc"],
            implicit_defs: &["x30", "pc"],
            stack_alignment: 16,
            red_zone_bytes: 0,
            opposite_call: AARCH64_DARWIN_CALL,
            integer_results: &["x0", "x1"],
            float_result: "d0",
            return_uses: &["sp", "x30"],
            return_defs: &["pc"],
        },
        ScalarAbiCase {
            target: NativeTarget::macos_arm64(),
            convention: "darwin-aapcs64",
            call: AARCH64_DARWIN_CALL,
            arguments: &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
            result: "x0",
            implicit_uses: &["sp", "pc"],
            implicit_defs: &["x30", "pc"],
            stack_alignment: 16,
            red_zone_bytes: 0,
            opposite_call: AARCH64_AAPCS64_CALL,
            integer_results: &["x0", "x1"],
            float_result: "d0",
            return_uses: &["sp", "x30"],
            return_defs: &["pc"],
        },
    ]
}

fn abi_case_context(
    environment: &super::super::ValidatedTargetRegisterEnvironment,
    case: ScalarAbiCase,
) -> (
    &register_model::PhysicalRegisterModel,
    &PreservationConvention,
    PreparedMachineEffectCatalog,
    selected_instructions::SelectedConstraintKeys,
) {
    (
        environment.physical().model(),
        convention_for(case, environment.physical()),
        validated_effects(case, environment.constraints()),
        environment.selected_keys(),
    )
}

fn convention_for(
    case: ScalarAbiCase,
    model: &register_model::ValidatedPhysicalRegisterModel,
) -> &PreservationConvention {
    let convention = match case.target.architecture {
        Architecture::X86_64 => x86_64_preservation_convention_for_target(model, case.target),
        Architecture::Aarch64 => aarch64_preservation_convention_for_target(model, case.target),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
    .expect("the supported target selects one preservation convention");
    assert_eq!(convention.name, case.convention);
    convention
}

fn units_for_names(model: &PhysicalRegisterModel, names: &[&str]) -> Vec<RegisterUnitId> {
    sorted_unique(names.iter().flat_map(|name| {
        model
            .view_named(name)
            .unwrap_or_else(|| panic!("ABI matrix names missing view `{name}`"))
            .units
            .iter()
            .copied()
    }))
}

fn validated_effects(
    case: ScalarAbiCase,
    constraints: &PreparedRegisterConstraintCatalog,
) -> PreparedMachineEffectCatalog {
    match case.target.architecture {
        Architecture::X86_64 => validate_x86_64_machine_effect_catalog(
            case.target,
            constraints,
            x86_64_machine_effect_catalog(case.target, constraints).unwrap(),
        )
        .expect("the produced effect catalog must validate for the target ABI"),
        Architecture::Aarch64 => validate_aarch64_machine_effect_catalog(
            case.target,
            constraints,
            aarch64_machine_effect_catalog(case.target, constraints).unwrap(),
        )
        .expect("the produced effect catalog must validate for the target ABI"),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
}

fn produced_effects(
    case: ScalarAbiCase,
    constraints: &PreparedRegisterConstraintCatalog,
) -> MachineEffectCatalog {
    match case.target.architecture {
        Architecture::X86_64 => x86_64_machine_effect_catalog(case.target, constraints).unwrap(),
        Architecture::Aarch64 => aarch64_machine_effect_catalog(case.target, constraints).unwrap(),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
}

fn stack_pointer_view(model: &PhysicalRegisterModel, case: ScalarAbiCase) -> &RegisterView {
    named_view(
        model,
        case.target,
        "rsp",
        "sp",
        "the ABI matrix names a stack-pointer view",
    )
}

fn flags_view(model: &PhysicalRegisterModel, case: ScalarAbiCase) -> &RegisterView {
    named_view(
        model,
        case.target,
        "condition_flags",
        "nzcv",
        "the ABI matrix names a flags view",
    )
}

fn binds_catalog_provenance(
    catalog: &PreparedMachineEffectCatalog,
    case: ScalarAbiCase,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: SelectedConstraintKeys,
) {
    assert_eq!(catalog.catalog().target, case.target);
    assert_eq!(
        catalog.catalog().register_constraints,
        environment.constraints().identity()
    );
    assert_eq!(catalog.catalog().selected_keys, keys);
}

fn sole_alternative(
    declaration: &MachineEffectDeclaration,
    semantic: MachineSemanticKind,
    key: RegisterConstraintKey,
) -> &MachineAlternative {
    assert_eq!(declaration.alternatives.len(), 1, "{key:?}");
    let alternative = &declaration.alternatives[0];
    assert_eq!(alternative.key.family, semantic.into(), "{key:?}");
    assert_eq!(alternative.key.variant, 0, "{key:?}");
    assert_eq!(
        alternative.applicability,
        MachineAlternativeApplicability::Always,
        "{key:?}"
    );
    alternative
}

fn row_and_declaration<'a>(
    environment: &'a ValidatedTargetRegisterEnvironment,
    catalog: &'a PreparedMachineEffectCatalog,
    key: RegisterConstraintKey,
    semantic: MachineSemanticKind,
) -> (
    &'a RegisterInstructionConstraint,
    &'a MachineEffectDeclaration,
) {
    let row = environment
        .constraint(key)
        .unwrap_or_else(|| panic!("environment selects no constraint row {key:?}"));
    let declaration = catalog
        .catalog()
        .declarations
        .iter()
        .find(|declaration| declaration.constraint == key && declaration.semantic == semantic)
        .unwrap_or_else(|| panic!("effect catalog declares no {semantic:?} rule for {key:?}"));
    (row, declaration)
}

fn declared_pairs(
    catalog: &PreparedMachineEffectCatalog,
    owns: impl Fn(&MachineEffectDeclaration) -> bool,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    sorted_unique(
        catalog
            .catalog()
            .declarations
            .iter()
            .filter(|declaration| owns(declaration))
            .map(|declaration| (declaration.constraint, declaration.semantic)),
    )
}

fn encoded_mut(
    catalog: &mut MachineEffectCatalog,
    key: RegisterConstraintKey,
    semantic: MachineSemanticKind,
    index: usize,
) -> &mut MachineEncodedEffects {
    let declaration = declaration_mut(catalog, key, semantic);
    let cloned: Vec<std::sync::Arc<selected_instructions::MachineAlternative>> =
        declaration.alternatives.to_vec();
    declaration.alternatives = std::sync::Arc::from(cloned);
    let slice = std::sync::Arc::get_mut(&mut declaration.alternatives)
        .expect("freshly created Arc slice is uniquely owned");
    &mut std::sync::Arc::make_mut(&mut slice[index]).encoded
}

fn assert_faulting_trap(encoded: &MachineEncodedEffects, key: RegisterConstraintKey) {
    assert_eq!(
        encoded.trap,
        MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        "{key:?}"
    );
}

fn assert_storage_free(encoded: &MachineEncodedEffects, key: RegisterConstraintKey) {
    assert_eq!(
        encoded.memory,
        MachineEncodedMemoryEffect::NoneV1,
        "{key:?}"
    );
    assert_eq!(
        encoded.stack,
        MachineEncodedStackEffect::UnchangedV1,
        "{key:?}"
    );
}

#[derive(Debug, PartialEq, Eq)]
enum EffectRejection {
    SemanticMismatch,
    Structural(MachineEffectCatalogValidationError),
    TargetArchitectureMismatch,
    UnsupportedTargetAbi,
}

fn validate_effects(
    case: ScalarAbiCase,
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: MachineEffectCatalog,
) -> Result<PreparedMachineEffectCatalog, EffectRejection> {
    match case.target.architecture {
        Architecture::X86_64 => validate_x86_64_machine_effect_catalog(
            case.target,
            constraints,
            catalog,
        )
        .map_err(|error| match error {
            X86_64EffectError::Structural(inner) => EffectRejection::Structural(inner),
            X86_64EffectError::TargetSemanticMismatch => EffectRejection::SemanticMismatch,
            X86_64EffectError::TargetArchitectureMismatch => {
                EffectRejection::TargetArchitectureMismatch
            }
            X86_64EffectError::UnsupportedTargetAbi => EffectRejection::UnsupportedTargetAbi,
        }),
        Architecture::Aarch64 => validate_aarch64_machine_effect_catalog(
            case.target,
            constraints,
            catalog,
        )
        .map_err(|error| match error {
            Aarch64EffectError::Structural(inner) => EffectRejection::Structural(inner),
            Aarch64EffectError::TargetSemanticMismatch => EffectRejection::SemanticMismatch,
            Aarch64EffectError::TargetArchitectureMismatch => {
                EffectRejection::TargetArchitectureMismatch
            }
            Aarch64EffectError::UnsupportedTargetAbi => EffectRejection::UnsupportedTargetAbi,
        }),
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
}

fn declaration_mut(
    catalog: &mut MachineEffectCatalog,
    key: RegisterConstraintKey,
    semantic: MachineSemanticKind,
) -> &mut MachineEffectDeclaration {
    catalog
        .declarations
        .iter_mut()
        .find(|declaration| declaration.constraint == key && declaration.semantic == semantic)
        .unwrap_or_else(|| panic!("effect catalog missing {semantic:?} declaration {key:?}"))
}

#[test]
fn every_supported_target_selects_its_exact_scalar_call_abi() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        assert_eq!(scalar_call_constraint_key(case.target), Some(case.call));
        let row = environment
            .scalar_call_constraint()
            .expect("the target environment exposes its scalar-call row");
        assert_eq!(row.key, case.call);
        assert_eq!(row.operands.len(), case.arguments.len() + 1);
        let model = environment.physical().model();
        for (operand, expected) in row.operands.iter().zip(case.arguments) {
            assert_eq!(
                operand.fixed_view,
                Some(model.view_named(expected).unwrap().id),
                "{} argument view `{expected}`",
                case.convention
            );
        }
        assert_eq!(
            row.operands.last().unwrap().fixed_view,
            Some(model.view_named(case.result).unwrap().id)
        );
        assert_eq!(
            row.implicit_uses,
            units_for_names(model, case.implicit_uses)
        );
        assert_eq!(
            row.implicit_defs,
            units_for_names(model, case.implicit_defs)
        );

        let convention = convention_for(case, environment.physical());
        assert_eq!(convention.stack_alignment, case.stack_alignment);
        assert_eq!(convention.red_zone_bytes, case.red_zone_bytes);
        let excluded = sorted_unique(
            units_for_names(model, &[case.result])
                .into_iter()
                .chain(row.implicit_defs.iter().copied()),
        );
        let expected_clobbers = convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| excluded.binary_search(unit).is_err())
            .collect::<Vec<_>>();
        assert_eq!(row.clobbers, expected_clobbers, "{}", case.convention);
        assert!(row.clobbers.iter().all(
            |unit| !convention.callee_saved.contains(unit) && !convention.fixed.contains(unit)
        ));
    }
}

fn call_clobbers(environment: &ValidatedTargetRegisterEnvironment, names: &[&str]) -> bool {
    let row = environment.scalar_call_constraint().unwrap();
    units_for_names(environment.physical().model(), names)
        .iter()
        .all(|unit| row.clobbers.contains(unit))
}

fn call_preserves(environment: &ValidatedTargetRegisterEnvironment, names: &[&str]) -> bool {
    let row = environment.scalar_call_constraint().unwrap();
    units_for_names(environment.physical().model(), names)
        .iter()
        .all(|unit| !row.clobbers.contains(unit))
}

#[test]
fn platform_abi_differences_are_explicit_call_clobber_facts() {
    let linux_x64 = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let windows_x64 = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    assert!(call_clobbers(&linux_x64, &["rsi", "xmm6"]));
    assert!(call_preserves(&windows_x64, &["rsi", "xmm6"]));

    let linux_arm64 = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let macos_arm64 = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    assert!(call_clobbers(&linux_arm64, &["x18"]));
    assert!(call_preserves(&macos_arm64, &["x18"]));
    let windows_arm64 =
        baseline_target_register_environment(NativeTarget::windows_arm64()).unwrap();
    assert!(call_preserves(&windows_arm64, &["x18"]));
    let x18 = units_for_names(linux_arm64.physical().model(), &["x18"]);
    for platform_reserving in [&macos_arm64, &windows_arm64] {
        assert!(x18.iter().all(|unit| {
            platform_reserving
                .reservations()
                .reserved_units()
                .contains(unit)
        }));
    }

    let aapcs = convention_for(scalar_abi_cases()[3], linux_arm64.physical());
    let d8_low = units_for_names(linux_arm64.physical().model(), &["d8"]);
    let q8 = units_for_names(linux_arm64.physical().model(), &["q8"]);
    assert!(d8_low.iter().all(|unit| aapcs.callee_saved.contains(unit)));
    assert!(q8.iter().filter(|unit| !d8_low.contains(unit)).all(|unit| {
        linux_arm64
            .scalar_call_constraint()
            .unwrap()
            .clobbers
            .contains(unit)
    }));
}

#[test]
fn microsoft_unit_call_clobbers_match_every_coff_target() {
    for target in [NativeTarget::windows_x64(), NativeTarget::uefi_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let row = environment.constraint(X86_64_MICROSOFT_CALL_UNIT).unwrap();
        assert_eq!(row.operands.len(), 2);
        for (operand, name) in row.operands.iter().zip(["rcx", "rdx"]) {
            assert_eq!(operand.access, register_model::RegisterOperandAccess::Use);
            assert_eq!(
                operand.fixed_view,
                Some(environment.physical().model().view_named(name).unwrap().id)
            );
        }
        assert_eq!(
            row.implicit_uses,
            units_for_names(environment.physical().model(), &["rsp", "rip"])
        );
        assert_eq!(
            row.implicit_defs,
            units_for_names(environment.physical().model(), &["rsp", "rip"])
        );
        let convention =
            x86_64_preservation_convention_for_target(environment.physical(), target).unwrap();
        assert_eq!(row.clobbers, convention.caller_saved);
    }
}
