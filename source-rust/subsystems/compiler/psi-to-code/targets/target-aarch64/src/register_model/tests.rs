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

#[test]
fn aggregate_result_fragments_are_definitions_not_unknown_clobbers() {
    let model = crate::validated_aarch64_physical_register_model();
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
    let model = crate::validated_aarch64_physical_register_model();
    let catalog = aarch64_register_constraint_catalog(model);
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
            let actual = catalog.constraint(key).unwrap();
            let scalar = catalog.constraint(scalar_keys[arity]).unwrap();
            assert_eq!(actual.operands, scalar.operands);
            assert_eq!(actual.clobbers, scalar.clobbers);
            assert_eq!(actual.implicit_uses, scalar.implicit_uses);
            assert_eq!(actual.implicit_defs, scalar.implicit_defs);
        }
    }
}

#[test]
fn fixed_machine_register_views_are_target_owned() {
    let model = crate::validated_aarch64_physical_register_model();
    assert_eq!(
        aarch64_fixed_register_view(model, MachineRegister::Aarch64X(0)),
        model.model().view_named("x0").map(|view| view.id)
    );
    assert_eq!(
        aarch64_fixed_register_view(model, MachineRegister::X86Rdi),
        None
    );
}

#[test]
fn preservation_convention_is_selected_by_exact_target_policy() {
    let model = crate::validated_aarch64_physical_register_model();
    assert_eq!(
        &*aarch64_preservation_convention_for_target(model, NativeTarget::linux_arm64())
            .unwrap()
            .name,
        "aapcs64"
    );
    assert_eq!(
        &*aarch64_preservation_convention_for_target(model, NativeTarget::macos_arm64())
            .unwrap()
            .name,
        "darwin-aapcs64"
    );
    assert_eq!(
        &*aarch64_preservation_convention_for_target(model, NativeTarget::windows_arm64())
            .unwrap()
            .name,
        "darwin-aapcs64"
    );
    assert!(
        aarch64_preservation_convention_for_target(model, NativeTarget::windows_x64()).is_none()
    );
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
    let x18 = &model.view_named("x18").unwrap().units;
    assert_eq!(&overlay.units, x18);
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
    let validated = crate::validated_aarch64_physical_register_model();
    let model = validated.model();
    let view = |name| model.view_named(name).unwrap().id;
    assert!(model.aliases(view("x0"), view("w0")));
    assert!(model.aliases(view("q0"), view("d0")));
    assert!(!model.aliases(view("sp"), view("xzr")));
    let aapcs = model.convention_named("aapcs64").unwrap();
    let d8 = model.view_named("d8").unwrap();
    let q8 = model.view_named("q8").unwrap();
    assert!(aapcs.callee_saved.contains(&d8.units[0]));
    assert!(!aapcs.callee_saved.contains(&q8.units[1]));
    assert!(!model.view_named("sp").unwrap().allocatable);
    assert!(!model.view_named("xzr").unwrap().allocatable);
}

#[test]
fn register_constraint_catalog_closes_the_required_aarch64_inventory() {
    let model = crate::validated_aarch64_physical_register_model();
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
    for state in ["x30", "pc"] {
        assert!(
            model
                .model()
                .view_named(state)
                .unwrap()
                .units
                .iter()
                .all(|unit| call.implicit_defs.contains(unit))
        );
    }

    let scalar_call = row(catalog, crate::aarch64_aapcs64_register_call_keys()[2]);
    assert_eq!(
        scalar_call.key,
        crate::aarch64_aapcs64_register_call_keys()[2]
    );
    assert_eq!(scalar_call.operands.len(), 3);
    assert_eq!(
        scalar_call.operands[0].fixed_view,
        Some(model.model().view_named("x0").unwrap().id)
    );
    assert_eq!(
        scalar_call.operands[1].fixed_view,
        Some(model.model().view_named("x1").unwrap().id)
    );
    assert_eq!(
        scalar_call.operands[2].fixed_view,
        Some(model.model().view_named("x0").unwrap().id)
    );

    let returned = row(catalog, AARCH64_AAPCS64_RETURN);
    assert!(
        model
            .model()
            .view_named("x30")
            .unwrap()
            .units
            .iter()
            .all(|unit| returned.implicit_uses.contains(unit))
    );
    assert!(
        model
            .model()
            .view_named("pc")
            .unwrap()
            .units
            .iter()
            .all(|unit| returned.implicit_defs.contains(unit))
    );

    let syscall = row(catalog, AARCH64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.key, AARCH64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.operands[1].access, RegisterOperandAccess::UseDef);
    assert_eq!(
        syscall.operands[0].fixed_view,
        Some(model.model().view_named("x8").unwrap().id)
    );
    assert!(
        model
            .model()
            .view_named("nzcv")
            .unwrap()
            .units
            .iter()
            .all(|unit| syscall.clobbers.contains(unit))
    );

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
    assert_eq!(
        compare.implicit_defs,
        model.model().view_named("nzcv").unwrap().units
    );

    let branch = row(catalog, AARCH64_CONDITIONAL_BRANCH);
    assert_eq!(branch.key, AARCH64_CONDITIONAL_BRANCH);
    for state in ["nzcv", "pc"] {
        assert!(
            model
                .model()
                .view_named(state)
                .unwrap()
                .units
                .iter()
                .all(|unit| branch.implicit_uses.contains(unit))
        );
    }

    let add = row(catalog, AARCH64_ADD_I64);
    assert_eq!(add.key, AARCH64_ADD_I64);
    assert_eq!(add.operands.len(), 3);
    assert_eq!(add.operands[0].access, RegisterOperandAccess::Use);
    assert_eq!(add.operands[1].access, RegisterOperandAccess::Use);
    assert_eq!(add.operands[2].access, RegisterOperandAccess::Def);
    assert!(add.operands.iter().all(|operand| operand.class == GPR64));
    assert!(add.operands.iter().all(|operand| operand.tied_to.is_none()));
    assert!(add.implicit_uses.is_empty());
    assert!(add.implicit_defs.is_empty());
    assert!(add.clobbers.is_empty());

    let add_immediate = row(catalog, AARCH64_ADD_I64_IMMEDIATE);
    assert_eq!(add_immediate.key, AARCH64_ADD_I64_IMMEDIATE);
    assert_eq!(add_immediate.operands.len(), 2);
    assert_eq!(add_immediate.operands[0].access, RegisterOperandAccess::Use);
    assert_eq!(add_immediate.operands[1].access, RegisterOperandAccess::Def);
    assert!(
        add_immediate
            .operands
            .iter()
            .all(|operand| operand.class == GPR64
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && !operand.early_clobber)
    );
    assert!(add_immediate.implicit_uses.is_empty());
    assert!(add_immediate.implicit_defs.is_empty());
    assert!(add_immediate.clobbers.is_empty());

    let subtract = row(catalog, AARCH64_SUBTRACT_I64);
    assert_eq!(subtract.key, AARCH64_SUBTRACT_I64);
    assert_eq!(subtract.operands.len(), 3);
    assert_eq!(subtract.operands[0].access, RegisterOperandAccess::Use);
    assert_eq!(subtract.operands[1].access, RegisterOperandAccess::Use);
    assert_eq!(subtract.operands[2].access, RegisterOperandAccess::Def);
    assert!(
        subtract
            .operands
            .iter()
            .all(|operand| operand.class == GPR64
                && operand.fixed_view.is_none()
                && operand.tied_to.is_none()
                && !operand.early_clobber)
    );
    assert!(subtract.implicit_uses.is_empty());
    assert!(subtract.implicit_defs.is_empty());
    assert!(subtract.clobbers.is_empty());
    assert_eq!(
        branch.implicit_defs,
        model.model().view_named("pc").unwrap().units
    );
}

#[test]
fn every_missing_required_aarch64_constraint_rejects() {
    let model = crate::validated_aarch64_physical_register_model();
    for (position, expected) in aarch64_register_constraint_catalog(model)
        .required
        .into_iter()
        .enumerate()
    {
        let mut catalog = aarch64_register_constraint_catalog(model);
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
    let model = crate::validated_aarch64_physical_register_model();
    let mut wrong_syscall_register = aarch64_register_constraint_catalog(model);
    row_mut(&mut wrong_syscall_register, AARCH64_LINUX_SYSTEM_CALL).operands[5].fixed_view =
        Some(model.model().view_named("x3").unwrap().id);
    assert_eq!(
        validate_aarch64_register_constraint_catalog(wrong_syscall_register, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(
                AARCH64_LINUX_SYSTEM_CALL
            )
        )
    );

    let mut missing_nzcv = aarch64_register_constraint_catalog(model);
    row_mut(&mut missing_nzcv, AARCH64_LINUX_SYSTEM_CALL)
        .clobbers
        .clear();
    assert_eq!(
        validate_aarch64_register_constraint_catalog(missing_nzcv, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(
                AARCH64_LINUX_SYSTEM_CALL
            )
        )
    );

    let mut missing_link_state = aarch64_register_constraint_catalog(model);
    let x30 = model.model().view_named("x30").unwrap().units[0];
    row_mut(&mut missing_link_state, AARCH64_AAPCS64_CALL)
        .implicit_defs
        .retain(|unit| *unit != x30);
    assert_eq!(
        validate_aarch64_register_constraint_catalog(missing_link_state, model),
        Err(Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(AARCH64_AAPCS64_CALL))
    );
}

#[test]
fn aarch64_compare_rejects_one_field_missing_flags_definition() {
    let model = crate::validated_aarch64_physical_register_model();
    let mut catalog = aarch64_register_constraint_catalog(model);
    row_mut(&mut catalog, AARCH64_COMPARE_I64_ZERO)
        .implicit_defs
        .clear();
    assert_eq!(
        validate_aarch64_register_constraint_catalog(catalog, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(
                AARCH64_COMPARE_I64_ZERO,
            )
        )
    );

    let mut immediate = aarch64_register_constraint_catalog(model);
    row_mut(&mut immediate, AARCH64_ADD_I64_IMMEDIATE).operands[0].access =
        RegisterOperandAccess::Def;
    assert_eq!(
        validate_aarch64_register_constraint_catalog(immediate, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(
                AARCH64_ADD_I64_IMMEDIATE,
            )
        )
    );
}

#[test]
fn aarch64_add_rejects_one_field_operand_role_change() {
    let model = crate::validated_aarch64_physical_register_model();
    let mut catalog = aarch64_register_constraint_catalog(model);
    row_mut(&mut catalog, AARCH64_ADD_I64).operands[1].access = RegisterOperandAccess::Def;
    assert_eq!(
        validate_aarch64_register_constraint_catalog(catalog, model),
        Err(Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(AARCH64_ADD_I64,))
    );

    let mut subtract = aarch64_register_constraint_catalog(model);
    row_mut(&mut subtract, AARCH64_SUBTRACT_I64).operands[1].access = RegisterOperandAccess::Def;
    assert_eq!(
        validate_aarch64_register_constraint_catalog(subtract, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(AARCH64_SUBTRACT_I64,)
        )
    );

    let mut flag_clobber = aarch64_register_constraint_catalog(model);
    row_mut(&mut flag_clobber, AARCH64_SUBTRACT_I64).clobbers =
        model.model().view_named("nzcv").unwrap().units.clone();
    assert_eq!(
        validate_aarch64_register_constraint_catalog(flag_clobber, model),
        Err(
            Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(AARCH64_SUBTRACT_I64,)
        )
    );
}

#[test]
fn aarch64_catalog_validation_rejects_same_architecture_forged_physical_model() {
    let canonical = crate::validated_aarch64_physical_register_model();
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
    let model = crate::validated_aarch64_physical_register_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_templates_retain_call_effects(&catalog, &aarch64_foreign_template_roster());
}

#[test]
fn normalized_foreign_templates_reject_signature_rows_and_changed_effects() {
    let model = crate::validated_aarch64_physical_register_model();
    let catalog = aarch64_register_constraint_catalog(model);
    assert_templates_reject_changed_effects(
        model,
        &catalog,
        &aarch64_foreign_template_roster(),
        |catalog, model| validate_aarch64_register_constraint_catalog(catalog, model).is_ok(),
    );
}
