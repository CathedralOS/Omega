// Verifies AArch64 physical register aliasing, preservation conventions, catalog
// completeness, and target-semantics corruption rejection.

use super::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_RETURN, AARCH64_ADD_I64, AARCH64_ADD_I64_IMMEDIATE,
    AARCH64_COMPARE_I64_ZERO, AARCH64_CONDITIONAL_BRANCH, AARCH64_COPY_I64,
    AARCH64_LINUX_SYSTEM_CALL, AARCH64_MATERIALIZE_I64, AARCH64_REQUIRED_REGISTER_CONSTRAINTS,
    AARCH64_SUBTRACT_I64, Aarch64RegisterConstraintCatalogValidationError,
    aarch64_aapcs64_mixed_unit_call_keys, aarch64_aapcs64_normalized_foreign_call_keys,
    aarch64_darwin_mixed_unit_call_keys, aarch64_darwin_normalized_foreign_call_keys,
    aarch64_fixed_register_view, aarch64_float_scalar_call_keys, aarch64_float_scalar_return_keys,
    aarch64_indirect_aggregate_call_keys, aarch64_mixed_aggregate_call_keys,
    aarch64_physical_register_model, aarch64_preservation_convention_for_target,
    aarch64_register_aggregate_call_keys, aarch64_register_aggregate_return_keys,
    aarch64_register_constraint_catalog, validate_aarch64_register_constraint_catalog,
};
use crate::register_model::physical_model::GPR64;
use calling_conventions::MachineRegister;
use register_model::test_support::{
    AggregateFragmentRoster, ForeignTemplateRoster, assert_aggregate_fragments_are_definitions,
    assert_templates_reject_changed_effects, assert_templates_retain_call_effects, row, row_mut,
};
use register_model::{
    RegisterConstraintCatalogValidationError, RegisterModelValidationError,
    validate_physical_register_model,
};
use register_model::{
    RegisterConstraintId, RegisterOperandAccess, RegisterUnit, RegisterUnitId, RegisterUnitKind,
};
use target::NativeTarget;

fn physical_model() -> &'static register_model::ValidatedPhysicalRegisterModel {
    crate::validated_aarch64_physical_register_model()
}

fn view_id(
    model: &register_model::ValidatedPhysicalRegisterModel,
    name: &str,
) -> register_model::RegisterViewId {
    model.model().view_named(name).unwrap().id
}

fn view_units<'a>(
    model: &'a register_model::ValidatedPhysicalRegisterModel,
    name: &str,
) -> &'a [RegisterUnitId] {
    &model.model().view_named(name).unwrap().units
}

fn assert_has_units(
    model: &register_model::ValidatedPhysicalRegisterModel,
    unit_set: &[RegisterUnitId],
    register_names: &[&str],
) {
    for &register_name in register_names {
        assert!(
            view_units(model, register_name)
                .iter()
                .all(|unit| unit_set.contains(unit)),
            "missing units for {register_name}"
        );
    }
}

fn assert_target_semantics_mismatch(
    model: &register_model::ValidatedPhysicalRegisterModel,
    catalog: &register_model::RegisterConstraintCatalog,
    key: register_model::RegisterConstraintKey,
    mutate: impl FnOnce(&mut register_model::RegisterInstructionConstraint),
) {
    let mut mutated = catalog.clone();
    mutate(row_mut(&mut mutated, key));
    assert_eq!(
        validate_aarch64_register_constraint_catalog(mutated, model),
        Err(Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(key))
    );
}

fn assert_unconstrained_gpr64_row(
    constraint: &register_model::RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
    expected_accesses: &[RegisterOperandAccess],
) {
    assert_eq!(constraint.key, key);
    assert_eq!(constraint.operands.len(), expected_accesses.len());
    for (operand, &access) in constraint.operands.iter().zip(expected_accesses) {
        assert_eq!(operand.access, access);
        assert_eq!(operand.class, GPR64);
        assert!(operand.fixed_view.is_none());
        assert!(operand.tied_to.is_none());
        assert!(!operand.early_clobber);
    }
    assert!(constraint.implicit_uses.is_empty());
    assert!(constraint.implicit_defs.is_empty());
    assert!(constraint.clobbers.is_empty());
}

#[test]
fn aggregate_result_fragments_are_definitions_not_unknown_clobbers() {
    let model = physical_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_aggregate_fragments_are_definitions(
        model,
        &catalog,
        &AggregateFragmentRoster {
            keys: [false, true]
                .into_iter()
                .flat_map(|darwin| {
                    aarch64_register_aggregate_call_keys(darwin)
                        .into_iter()
                        .take(18)
                })
                .collect(),
            keys_per_group: 9,
            second_view: "x1",
            scratch_view: "x2",
        },
        |catalog, model| validate_aarch64_register_constraint_catalog(catalog, model).is_ok(),
    );
}

#[test]
fn one_word_aggregate_results_use_the_scalar_register_contract() {
    let catalog = aarch64_register_constraint_catalog(physical_model());
    for darwin in [false, true] {
        let scalar_keys = if darwin {
            crate::aarch64_darwin_register_call_keys()
        } else {
            crate::aarch64_aapcs64_register_call_keys()
        };
        let aggregate_keys = aarch64_register_aggregate_call_keys(darwin);
        for keys in [&scalar_keys, &aggregate_keys] {
            assert!(
                keys.windows(2)
                    .all(|pair| pair[0].variant + 1 == pair[1].variant)
            );
        }
        assert_eq!(scalar_keys.len(), 16);
        assert_eq!(aggregate_keys.len(), 25);
        // The nine two-word rows sit between ordinary and private one-word rows.
        let one_word = aggregate_keys[..9].iter().chain(&aggregate_keys[18..]);
        for (arity, &key) in one_word.enumerate() {
            let actual = row(&catalog, key);
            let scalar = row(&catalog, scalar_keys[arity]);
            assert_eq!(actual.operands, scalar.operands);
            assert_eq!(actual.clobbers, scalar.clobbers);
            assert_eq!(actual.implicit_uses, scalar.implicit_uses);
            assert_eq!(actual.implicit_defs, scalar.implicit_defs);
        }
    }
}

#[test]
fn fixed_machine_register_views_are_target_owned() {
    let model = physical_model();
    assert_eq!(
        aarch64_fixed_register_view(model, MachineRegister::Aarch64X(0)),
        Some(view_id(model, "x0"))
    );
    assert_eq!(
        aarch64_fixed_register_view(model, MachineRegister::X86Rdi),
        None
    );
}

#[test]
fn preservation_convention_is_selected_by_exact_target_policy() {
    let model = physical_model();
    for (target, expected_name) in [
        (NativeTarget::linux_arm64(), Some("aapcs64")),
        (NativeTarget::macos_arm64(), Some("darwin-aapcs64")),
        (NativeTarget::windows_arm64(), Some("darwin-aapcs64")),
        (NativeTarget::windows_x64(), None),
    ] {
        assert_eq!(
            aarch64_preservation_convention_for_target(model, target)
                .map(|convention| convention.name.as_ref()),
            expected_name
        );
    }
}

// Windows ARM64 holds the TEB pointer in x18, so it reserves x18 like Apple.
#[test]
fn platform_register_overlay_reserves_x18_on_apple_and_windows_only() {
    use crate::{AARCH64_PLATFORM_RESERVATION_OVERLAY, aarch64_reserves_platform_register};
    let model = crate::aarch64_physical_register_model_ref();
    let overlay = model
        .reservations
        .iter()
        .find(|overlay| &*overlay.name == AARCH64_PLATFORM_RESERVATION_OVERLAY)
        .unwrap();
    assert_eq!(overlay.units, model.view_named("x18").unwrap().units);
    for (target, reserves) in [
        (NativeTarget::linux_arm64(), false),
        (NativeTarget::macos_arm64(), true),
        (NativeTarget::windows_arm64(), true),
        (NativeTarget::windows_x64(), false),
    ] {
        assert_eq!(aarch64_reserves_platform_register(target), reserves);
    }
}

#[test]
fn model_validates_without_collapsing_stack_and_zero_registers() {
    let validated = physical_model();
    let model = validated.model();
    assert!(model.aliases(view_id(validated, "x0"), view_id(validated, "w0")));
    assert!(model.aliases(view_id(validated, "q0"), view_id(validated, "d0")));
    assert!(!model.aliases(view_id(validated, "sp"), view_id(validated, "xzr")));
    let aapcs = model.convention_named("aapcs64").unwrap();
    assert!(aapcs.callee_saved.contains(&view_units(validated, "d8")[0]));
    assert!(!aapcs.callee_saved.contains(&view_units(validated, "q8")[1]));
    assert!(!model.view_named("sp").unwrap().allocatable);
    assert!(!model.view_named("xzr").unwrap().allocatable);
}

#[test]
fn register_constraint_catalog_closes_the_required_aarch64_inventory() {
    let model = physical_model();
    let validated = validate_aarch64_register_constraint_catalog(
        aarch64_register_constraint_catalog(model),
        model,
    )
    .unwrap();
    let catalog = validated.catalog();
    assert!(
        AARCH64_REQUIRED_REGISTER_CONSTRAINTS
            .iter()
            .all(|key| catalog.required.contains(key))
    );
    assert_eq!(
        catalog.required.len(),
        AARCH64_REQUIRED_REGISTER_CONSTRAINTS.len()
            + crate::aarch64_aapcs64_register_call_keys().len()
            + crate::aarch64_darwin_register_call_keys().len()
            + crate::aarch64_aapcs64_register_unit_call_keys().len()
            + crate::aarch64_darwin_register_unit_call_keys().len()
            + aarch64_indirect_aggregate_call_keys(false).len()
            + aarch64_indirect_aggregate_call_keys(true).len()
            + aarch64_float_scalar_call_keys(false).len()
            + aarch64_float_scalar_call_keys(true).len()
            + aarch64_float_scalar_return_keys(false).len()
            + aarch64_float_scalar_return_keys(true).len()
            + aarch64_aapcs64_mixed_unit_call_keys().len()
            + aarch64_darwin_mixed_unit_call_keys().len()
            + aarch64_register_aggregate_call_keys(false).len()
            + aarch64_register_aggregate_call_keys(true).len()
            + aarch64_mixed_aggregate_call_keys(false).len()
            + aarch64_mixed_aggregate_call_keys(true).len()
            + aarch64_register_aggregate_return_keys(false).len()
            + aarch64_register_aggregate_return_keys(true).len()
            + crate::aarch64_vector128_unit_call_keys(false).len()
            + crate::aarch64_vector128_unit_call_keys(true).len()
            + crate::aarch64_vector128_scalar_call_keys(false).len()
            + crate::aarch64_vector128_scalar_call_keys(true).len()
            + crate::aarch64_vector128_aggregate_call_keys(false).len()
            + crate::aarch64_vector128_aggregate_call_keys(true).len()
            + 2
            + aarch64_aapcs64_normalized_foreign_call_keys().len()
            + aarch64_darwin_normalized_foreign_call_keys().len()
            + crate::aarch64_linux_system_call_keys().len()
    );

    let call = row(catalog, AARCH64_AAPCS64_CALL);
    assert_eq!(call.key, AARCH64_AAPCS64_CALL);
    assert_eq!(call.operands.len(), 9);
    assert_eq!(call.operands[8].access, RegisterOperandAccess::Def);
    assert_has_units(model, &call.implicit_defs, &["x30", "pc"]);

    let scalar_call = row(catalog, crate::aarch64_aapcs64_register_call_keys()[2]);
    assert_eq!(
        scalar_call.key,
        crate::aarch64_aapcs64_register_call_keys()[2]
    );
    assert_eq!(
        scalar_call
            .operands
            .iter()
            .map(|operand| operand.fixed_view)
            .collect::<Vec<_>>(),
        ["x0", "x1", "x0"].map(|name| Some(view_id(model, name)))
    );

    let returned = row(catalog, AARCH64_AAPCS64_RETURN);
    assert_has_units(model, &returned.implicit_uses, &["x30"]);
    assert_has_units(model, &returned.implicit_defs, &["pc"]);

    let syscall = row(catalog, AARCH64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.key, AARCH64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.operands[1].access, RegisterOperandAccess::UseDef);
    assert_eq!(syscall.operands[0].fixed_view, Some(view_id(model, "x8")));
    assert_has_units(model, &syscall.clobbers, &["nzcv"]);

    let materialize = row(catalog, AARCH64_MATERIALIZE_I64);
    assert_eq!(materialize.key, AARCH64_MATERIALIZE_I64);
    assert_eq!(materialize.operands.len(), 1);
    assert_eq!(materialize.operands[0].access, RegisterOperandAccess::Def);
    assert_eq!(materialize.operands[0].class, GPR64);

    let copy = row(catalog, AARCH64_COPY_I64);
    assert_eq!(copy.key, AARCH64_COPY_I64);
    assert_eq!(copy.operands[0].access, RegisterOperandAccess::Use);
    assert_eq!(copy.operands[1].access, RegisterOperandAccess::Def);

    let extension = row(catalog, crate::AARCH64_EXTEND_INTEGER_WORD);
    assert_eq!(extension.operands, copy.operands);
    assert!(extension.implicit_uses.is_empty());
    assert!(extension.implicit_defs.is_empty());
    assert!(extension.clobbers.is_empty());

    let compare = row(catalog, AARCH64_COMPARE_I64_ZERO);
    assert_eq!(compare.key, AARCH64_COMPARE_I64_ZERO);
    assert_eq!(compare.operands[0].class, GPR64);
    assert_eq!(compare.implicit_defs, view_units(model, "nzcv"));

    let branch = row(catalog, AARCH64_CONDITIONAL_BRANCH);
    assert_eq!(branch.key, AARCH64_CONDITIONAL_BRANCH);
    assert_has_units(model, &branch.implicit_uses, &["nzcv", "pc"]);
    assert_eq!(branch.implicit_defs, view_units(model, "pc"));

    use RegisterOperandAccess::{Def, Use};
    assert_unconstrained_gpr64_row(
        row(catalog, AARCH64_ADD_I64),
        AARCH64_ADD_I64,
        &[Use, Use, Def],
    );
    assert_unconstrained_gpr64_row(
        row(catalog, AARCH64_ADD_I64_IMMEDIATE),
        AARCH64_ADD_I64_IMMEDIATE,
        &[Use, Def],
    );
    assert_unconstrained_gpr64_row(
        row(catalog, AARCH64_SUBTRACT_I64),
        AARCH64_SUBTRACT_I64,
        &[Use, Use, Def],
    );
}

#[test]
fn every_missing_required_aarch64_constraint_rejects() {
    let model = physical_model();
    let base = aarch64_register_constraint_catalog(model);
    for (position, expected) in base.required.iter().copied().enumerate() {
        let mut catalog = base.clone();
        catalog.constraints.remove(position);
        for (id, constraint) in catalog.constraints.iter_mut().enumerate() {
            constraint.id = RegisterConstraintId(u16::try_from(id).unwrap());
        }
        assert_eq!(
            validate_aarch64_register_constraint_catalog(catalog, model),
            Err(Aarch64RegisterConstraintCatalogValidationError::Structural(
                RegisterConstraintCatalogValidationError::MissingRequiredConstraint(expected)
            ))
        );
    }
}

#[test]
fn aarch64_target_semantics_reject_class_compatible_corruption() {
    let model = physical_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_target_semantics_mismatch(model, &catalog, AARCH64_LINUX_SYSTEM_CALL, |row| {
        row.operands[5].fixed_view = Some(view_id(model, "x3"));
    });
    assert_target_semantics_mismatch(model, &catalog, AARCH64_LINUX_SYSTEM_CALL, |row| {
        row.clobbers.clear();
    });
    let x30 = view_units(model, "x30")[0];
    assert_target_semantics_mismatch(model, &catalog, AARCH64_AAPCS64_CALL, |row| {
        row.implicit_defs.retain(|unit| *unit != x30);
    });
}

#[test]
fn aarch64_compare_rejects_one_field_missing_flags_definition() {
    let model = physical_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_target_semantics_mismatch(model, &catalog, AARCH64_COMPARE_I64_ZERO, |row| {
        row.implicit_defs.clear();
    });
    assert_target_semantics_mismatch(model, &catalog, AARCH64_ADD_I64_IMMEDIATE, |row| {
        row.operands[0].access = RegisterOperandAccess::Def;
    });
}

#[test]
fn aarch64_add_rejects_one_field_operand_role_change() {
    let model = physical_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_target_semantics_mismatch(model, &catalog, AARCH64_ADD_I64, |row| {
        row.operands[1].access = RegisterOperandAccess::Def;
    });
    assert_target_semantics_mismatch(model, &catalog, AARCH64_SUBTRACT_I64, |row| {
        row.operands[1].access = RegisterOperandAccess::Def;
    });
    assert_target_semantics_mismatch(model, &catalog, AARCH64_SUBTRACT_I64, |row| {
        row.clobbers = view_units(model, "nzcv").to_vec();
    });
}

#[test]
fn aarch64_catalog_validation_rejects_same_architecture_forged_physical_model() {
    let canonical = physical_model();
    let catalog = aarch64_register_constraint_catalog(canonical);
    let mut forged = aarch64_physical_register_model();
    forged.views[0].name = "d00".into();
    let forged = validate_physical_register_model(forged).unwrap();
    use crate::Aarch64RegisterBank;
    for index in 0..32 {
        let register = MachineRegister::Aarch64V(index);
        let double = aarch64_fixed_register_view(canonical, register).unwrap();
        let vector = crate::aarch64_fixed_vector128_register_view(canonical, register).unwrap();
        assert_eq!(
            crate::aarch64_machine_register(canonical, double),
            Some(register)
        );
        assert_eq!(
            Aarch64RegisterBank::Q.encoding(canonical, vector),
            Some(index)
        );
        assert_eq!(Aarch64RegisterBank::Q.encoding(canonical, double), None);
        assert_eq!(Aarch64RegisterBank::D.encoding(canonical, vector), None);
        assert_eq!(Aarch64RegisterBank::X.encoding(canonical, double), None);
        assert_eq!(crate::aarch64_machine_register(&forged, double), None);
    }
    assert_eq!(
        aarch64_fixed_register_view(&forged, MachineRegister::Aarch64X(0)),
        None
    );
    assert_eq!(
        validate_aarch64_register_constraint_catalog(catalog, &forged),
        Err(Aarch64RegisterConstraintCatalogValidationError::NonCanonicalPhysicalModel)
    );
}

#[test]
fn unknown_and_omitted_units_reject() {
    let mut unknown = aarch64_physical_register_model();
    unknown.views[0].units[0] = RegisterUnitId(u16::MAX);
    assert_eq!(
        validate_physical_register_model(unknown),
        Err(RegisterModelValidationError::UnknownUnit(RegisterUnitId(
            u16::MAX
        )))
    );

    let mut omitted = aarch64_physical_register_model();
    let omitted_id = RegisterUnitId(u16::try_from(omitted.units.len()).unwrap());
    omitted.units.push(RegisterUnit {
        id: omitted_id,
        name: "omitted.storage".into(),
        bits: 1,
        kind: RegisterUnitKind::Flags,
    });
    assert_eq!(
        validate_physical_register_model(omitted),
        Err(RegisterModelValidationError::UnitNotCovered(omitted_id))
    );
}

fn aarch64_foreign_template_roster() -> ForeignTemplateRoster {
    ForeignTemplateRoster {
        templates: vec![
            (
                super::aarch64_aapcs64_register_unit_call_keys()[0],
                super::aarch64_aapcs64_normalized_foreign_call_keys(),
            ),
            (
                super::aarch64_darwin_register_unit_call_keys()[0],
                super::aarch64_darwin_normalized_foreign_call_keys(),
            ),
        ],
        signature_views: ["x0", "d0"],
        effect_view: "x2",
    }
}

#[test]
fn normalized_foreign_templates_retain_complete_target_call_effects() {
    let catalog = aarch64_register_constraint_catalog(physical_model());
    assert_templates_retain_call_effects(&catalog, &aarch64_foreign_template_roster());
}

#[test]
fn normalized_foreign_templates_reject_signature_rows_and_changed_effects() {
    let model = physical_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_templates_reject_changed_effects(
        model,
        &catalog,
        &aarch64_foreign_template_roster(),
        |catalog, model| validate_aarch64_register_constraint_catalog(catalog, model).is_ok(),
    );
}
