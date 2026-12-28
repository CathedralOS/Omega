// Unit tests verifying the x86-64 physical register model, constraint catalog inventory, and semantic validation rejections.

use super::operation_keys::X86_64_ORDINARY_REGISTER_CONSTRAINTS;
use super::{
    X86_64_ADD_I64, X86_64_ADD_I64_IMMEDIATE, X86_64_COMPARE_I64_ZERO, X86_64_CONDITIONAL_BRANCH,
    X86_64_COPY_I64, X86_64_LINUX_SYSTEM_CALL, X86_64_MATERIALIZE_I64, X86_64_MICROSOFT_RETURN,
    X86_64_REMAINDER_I64, X86_64_SUBTRACT_I64, X86_64_SYSTEM_V_CALL,
    X86_64RegisterConstraintCatalogValidationError, validate_x86_64_register_constraint_catalog,
    x86_64_fixed_register_view, x86_64_float_scalar_call_keys, x86_64_float_scalar_return_keys,
    x86_64_indirect_aggregate_call_keys, x86_64_microsoft_aggregate_call_keys,
    x86_64_microsoft_aggregate_return_keys, x86_64_microsoft_mixed_aggregate_call_keys,
    x86_64_microsoft_mixed_unit_call_keys, x86_64_microsoft_normalized_foreign_call_keys,
    x86_64_microsoft_register_call_keys, x86_64_microsoft_register_unit_call_keys,
    x86_64_physical_register_model, x86_64_preservation_convention_for_target,
    x86_64_register_constraint_catalog, x86_64_system_v_aggregate_call_keys,
    x86_64_system_v_aggregate_return_keys, x86_64_system_v_mixed_aggregate_call_keys,
    x86_64_system_v_mixed_unit_call_keys, x86_64_system_v_normalized_foreign_call_keys,
    x86_64_system_v_register_call_keys, x86_64_system_v_register_unit_call_keys,
};
use crate::register_model::physical_model::GPR64;
use crate::register_model::physical_model::VECTOR128;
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
    crate::validated_x86_64_physical_register_model()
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

fn assert_target_mismatch(
    model: &register_model::ValidatedPhysicalRegisterModel,
    catalog: &register_model::RegisterConstraintCatalog,
    key: register_model::RegisterConstraintKey,
    mutate: impl FnOnce(&mut register_model::RegisterInstructionConstraint),
) {
    let mut mutated = catalog.clone();
    mutate(row_mut(&mut mutated, key));
    assert_eq!(
        validate_x86_64_register_constraint_catalog(mutated, model),
        Err(X86_64RegisterConstraintCatalogValidationError::TargetSemanticMismatch(key))
    );
}

fn assert_unconstrained_gpr64_row(
    constraint: &register_model::RegisterInstructionConstraint,
    key: register_model::RegisterConstraintKey,
    expected_accesses: &[RegisterOperandAccess],
    expected_clobbers: &[RegisterUnitId],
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
    assert_eq!(constraint.clobbers, expected_clobbers);
}

#[test]
fn aggregate_result_fragments_are_definitions_not_unknown_clobbers() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    assert_aggregate_fragments_are_definitions(
        model,
        &catalog,
        &AggregateFragmentRoster {
            keys: x86_64_system_v_aggregate_call_keys(),
            keys_per_group: 10,
            second_view: "rdx",
            scratch_view: "rcx",
        },
        |catalog, model| validate_x86_64_register_constraint_catalog(catalog, model).is_ok(),
    );
}

#[test]
fn fixed_machine_register_views_are_target_owned() {
    let model = physical_model();
    assert_eq!(
        x86_64_fixed_register_view(model, MachineRegister::X86Rdi),
        Some(view_id(model, "rdi"))
    );
    assert_eq!(
        x86_64_fixed_register_view(model, MachineRegister::Aarch64X(0)),
        None
    );
}

#[test]
fn microsoft_direct_aggregate_rows_preserve_positional_arguments_and_volatile_units() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let rax = model.model().view_named("rax").unwrap();
    let rdx = model.model().view_named("rdx").unwrap();
    let rsi = model.model().view_named("rsi").unwrap();
    for (arity, key) in x86_64_microsoft_aggregate_call_keys()
        .into_iter()
        .enumerate()
    {
        let call = row(&catalog, key);
        let expected: Vec<_> = ["rcx", "rdx", "r8", "r9"]
            .into_iter()
            .take(arity)
            .chain(["rax"])
            .map(|name| view_id(model, name))
            .collect();
        assert_eq!(
            call.operands
                .iter()
                .map(|operand| operand.fixed_view.unwrap())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(
            call.operands.last().unwrap().access,
            RegisterOperandAccess::Def
        );
        assert!(
            rax.write_units
                .iter()
                .all(|unit| !call.clobbers.contains(unit))
        );
        assert!(
            rdx.write_units
                .iter()
                .all(|unit| call.clobbers.contains(unit))
        );
        assert!(
            rsi.write_units
                .iter()
                .all(|unit| !call.clobbers.contains(unit))
        );
        let mut changed = catalog.clone();
        row_mut(&mut changed, key)
            .operands
            .last_mut()
            .unwrap()
            .fixed_view = Some(rdx.id);
        assert!(validate_x86_64_register_constraint_catalog(changed, model).is_err());
    }
    let returns = x86_64_microsoft_aggregate_return_keys();
    assert_eq!(returns.len(), 1);
    assert_eq!(row(&catalog, returns[0]).operands.len(), 1);
    assert_eq!(
        row(&catalog, returns[0]).operands[0].fixed_view,
        Some(rax.id)
    );
}

#[test]
fn vector_aliases_track_abi_saves_and_vzeroupper() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let call = row(&catalog, x86_64_microsoft_aggregate_call_keys()[0]);
    let clear = row(&catalog, crate::X86_64_VZEROUPPER);
    let sysv = x86_64_preservation_convention_for_target(model, NativeTarget::linux_x64()).unwrap();
    let windows =
        x86_64_preservation_convention_for_target(model, NativeTarget::windows_x64()).unwrap();
    use crate::X86VectorBank::{Xmm, Ymm, Zmm};
    for index in 0..32 {
        let full = model.model().view_named(&format!("zmm{index}")).unwrap();
        assert_eq!(full.units.len(), 3);
        for (bank, prefix, count) in [(Xmm, "xmm", 1), (Ymm, "ymm", 2), (Zmm, "zmm", 3)] {
            let view = model
                .model()
                .view_named(&format!("{prefix}{index}"))
                .unwrap();
            assert_eq!(bank.encoding(model, view.id), Some(index));
            assert_eq!(view.units, full.units[..count]);
            if index >= 16 {
                assert_eq!(view.write_units, full.units);
            }
        }
        for (lane, unit) in full.units.iter().enumerate() {
            let preserved = (6..16).contains(&index) && lane == 0;
            assert!(sysv.caller_saved.contains(unit));
            assert_eq!(windows.callee_saved.contains(unit), preserved);
            assert_eq!(call.clobbers.contains(unit), !preserved);
            assert_eq!(clear.clobbers.contains(unit), index < 16 && lane != 0);
        }
    }
}

#[test]
fn preservation_convention_is_selected_by_exact_target_policy() {
    let model = physical_model();
    let system_v =
        x86_64_preservation_convention_for_target(model, NativeTarget::linux_x64()).unwrap();
    let microsoft =
        x86_64_preservation_convention_for_target(model, NativeTarget::windows_x64()).unwrap();
    assert_eq!(&*system_v.name, "system-v-amd64");
    assert_eq!(&*microsoft.name, "microsoft-x64");
    let rsi = view_units(model, "rsi")[0];
    assert!(!system_v.callee_saved.contains(&rsi));
    assert!(microsoft.callee_saved.contains(&rsi));
    assert!(
        x86_64_preservation_convention_for_target(model, NativeTarget::macos_arm64()).is_none()
    );
}

#[test]
fn model_validates_and_partial_register_aliases_are_exact() {
    let validated = physical_model();
    let model = validated.model();
    assert!(model.aliases(view_id(validated, "rax"), view_id(validated, "eax")));
    assert!(model.aliases(view_id(validated, "rax"), view_id(validated, "ah")));
    assert!(!model.aliases(view_id(validated, "al"), view_id(validated, "ah")));
    assert!(!model.aliases(view_id(validated, "rax"), view_id(validated, "xmm0")));
    assert_eq!(
        model.view_named("eax").unwrap().write_units,
        view_units(validated, "rax")
    );
    assert!(!model.view_named("ah").unwrap().allocatable);
    assert!(!model.view_named("rsp").unwrap().allocatable);
}

#[test]
fn register_call_families_cover_each_arity_in_order() {
    let catalog = x86_64_register_constraint_catalog(physical_model());
    for (scalar, unit, aggregate, arities) in [
        (
            x86_64_system_v_register_call_keys(),
            x86_64_system_v_register_unit_call_keys(),
            x86_64_system_v_aggregate_call_keys(),
            10,
        ),
        (
            x86_64_microsoft_register_call_keys(),
            x86_64_microsoft_register_unit_call_keys(),
            x86_64_microsoft_aggregate_call_keys(),
            5,
        ),
    ] {
        for keys in [&scalar, &unit, &aggregate] {
            assert!(
                keys.windows(2)
                    .all(|pair| pair[0].variant + 1 == pair[1].variant)
            );
        }
        assert_eq!(scalar.len(), arities);
        assert_eq!(unit.len(), arities);
        for arity in 0..arities {
            let scalar = row(&catalog, scalar[arity]);
            let unit = row(&catalog, unit[arity]);
            let one_word = row(&catalog, aggregate[arity]);
            assert_eq!(unit.operands.len(), arity);
            assert_eq!(scalar.operands.len(), arity + 1);
            assert_eq!(scalar.operands[..arity], unit.operands);
            assert_eq!(scalar.operands, one_word.operands);
            assert_eq!(scalar.clobbers, one_word.clobbers);
            assert_eq!(scalar.implicit_uses, one_word.implicit_uses);
            assert_eq!(scalar.implicit_defs, one_word.implicit_defs);
        }
    }
}

#[test]
fn register_constraint_catalog_closes_the_required_x86_64_inventory() {
    let model = physical_model();
    let validated = validate_x86_64_register_constraint_catalog(
        x86_64_register_constraint_catalog(model),
        model,
    )
    .unwrap();
    let catalog = validated.catalog();
    assert!(
        X86_64_ORDINARY_REGISTER_CONSTRAINTS
            .iter()
            .all(|key| catalog.required.contains(key))
    );
    assert_eq!(
        catalog.required.len(),
        X86_64_ORDINARY_REGISTER_CONSTRAINTS.len()
            + x86_64_system_v_register_call_keys().len()
            + x86_64_microsoft_register_call_keys().len()
            + x86_64_system_v_register_unit_call_keys().len()
            + x86_64_microsoft_register_unit_call_keys().len()
            + x86_64_indirect_aggregate_call_keys(false).len()
            + x86_64_indirect_aggregate_call_keys(true).len()
            + x86_64_float_scalar_call_keys(false).len()
            + x86_64_float_scalar_call_keys(true).len()
            + x86_64_float_scalar_return_keys(false).len()
            + x86_64_float_scalar_return_keys(true).len()
            + 2
            + x86_64_system_v_mixed_unit_call_keys().len()
            + x86_64_microsoft_mixed_unit_call_keys().len()
            + x86_64_system_v_mixed_aggregate_call_keys().len()
            + x86_64_microsoft_mixed_aggregate_call_keys().len()
            + x86_64_system_v_aggregate_call_keys().len()
            + x86_64_system_v_aggregate_return_keys().len()
            + x86_64_microsoft_aggregate_call_keys().len()
            + x86_64_microsoft_aggregate_return_keys().len()
            + crate::x86_64_system_v_vector128_aggregate_call_keys().len()
            + 1
            + x86_64_system_v_normalized_foreign_call_keys().len()
            + x86_64_microsoft_normalized_foreign_call_keys().len()
            + crate::x86_64_linux_system_call_keys().len()
    );

    let sysv_call = row(catalog, X86_64_SYSTEM_V_CALL);
    assert_eq!(sysv_call.key, X86_64_SYSTEM_V_CALL);
    assert_eq!(sysv_call.operands.len(), 7);
    assert_eq!(sysv_call.operands[6].access, RegisterOperandAccess::Def);
    assert_eq!(
        sysv_call.operands[6].fixed_view,
        Some(view_id(model, "rax"))
    );
    assert_has_units(model, &sysv_call.implicit_uses, &["rsp"]);
    assert_has_units(model, &sysv_call.implicit_defs, &["rsp"]);

    let unit_call = row(catalog, x86_64_microsoft_register_unit_call_keys()[2]);
    assert_eq!(unit_call.key, x86_64_microsoft_register_unit_call_keys()[2]);
    assert_eq!(unit_call.operands.len(), 2);
    for (operand, name) in unit_call.operands.iter().zip(["rcx", "rdx"]) {
        assert_eq!(operand.access, RegisterOperandAccess::Use);
        assert_eq!(operand.fixed_view, Some(view_id(model, name)));
    }
    assert_has_units(model, &unit_call.implicit_uses, &["rsp", "rip"]);
    assert_has_units(
        model,
        &unit_call.clobbers,
        &[
            "rax", "rcx", "rdx", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4",
            "xmm5", "rflags",
        ],
    );

    let scalar_call = row(catalog, x86_64_system_v_register_call_keys()[2]);
    assert_eq!(scalar_call.key, x86_64_system_v_register_call_keys()[2]);
    assert_eq!(
        scalar_call
            .operands
            .iter()
            .map(|operand| operand.fixed_view)
            .collect::<Vec<_>>(),
        ["rdi", "rsi", "rax"].map(|name| Some(view_id(model, name)))
    );

    let syscall = row(catalog, X86_64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.key, X86_64_LINUX_SYSTEM_CALL);
    assert_eq!(syscall.operands[0].access, RegisterOperandAccess::UseDef);
    assert_eq!(syscall.operands[0].fixed_view, Some(view_id(model, "rax")));
    assert_has_units(model, &syscall.clobbers, &["rcx", "r11", "rflags"]);

    let materialize = row(catalog, X86_64_MATERIALIZE_I64);
    assert_eq!(materialize.key, X86_64_MATERIALIZE_I64);
    assert_eq!(materialize.operands.len(), 1);
    assert_eq!(materialize.operands[0].access, RegisterOperandAccess::Def);
    assert_eq!(materialize.operands[0].class, GPR64);

    let copy = row(catalog, X86_64_COPY_I64);
    assert_eq!(copy.key, X86_64_COPY_I64);
    assert_eq!(copy.operands[0].access, RegisterOperandAccess::Use);
    assert_eq!(copy.operands[1].access, RegisterOperandAccess::Def);

    let condition_flags = view_units(model, "condition_flags");
    let extension = row(catalog, crate::X86_64_EXTEND_INTEGER_WORD);
    assert_eq!(extension.operands, copy.operands);
    assert!(extension.implicit_uses.is_empty());
    assert!(extension.implicit_defs.is_empty());
    assert_eq!(extension.clobbers, condition_flags);

    let compare = row(catalog, X86_64_COMPARE_I64_ZERO);
    assert_eq!(compare.key, X86_64_COMPARE_I64_ZERO);
    assert_eq!(compare.operands[0].class, GPR64);
    assert_eq!(compare.implicit_defs, condition_flags);

    let branch = row(catalog, X86_64_CONDITIONAL_BRANCH);
    assert_eq!(branch.key, X86_64_CONDITIONAL_BRANCH);
    assert_has_units(model, &branch.implicit_uses, &["condition_flags", "rip"]);
    assert_eq!(branch.implicit_defs, view_units(model, "rip"));

    use RegisterOperandAccess::{Def, Use};
    assert_unconstrained_gpr64_row(
        row(catalog, X86_64_ADD_I64),
        X86_64_ADD_I64,
        &[Use, Use, Def],
        &[],
    );
    assert_unconstrained_gpr64_row(
        row(catalog, X86_64_ADD_I64_IMMEDIATE),
        X86_64_ADD_I64_IMMEDIATE,
        &[Use, Def],
        &[],
    );
    assert_unconstrained_gpr64_row(
        row(catalog, X86_64_SUBTRACT_I64),
        X86_64_SUBTRACT_I64,
        &[Use, Use, Def],
        condition_flags,
    );
}

#[test]
fn variable_shift_reads_cl_after_the_destination_copy_and_clobbers_flags() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let key = super::X86_64_SHIFT_I64;
    let shift = row(&catalog, key);
    assert_eq!(shift.operands[1].fixed_view, Some(view_id(model, "rcx")));
    assert_eq!(shift.operands[1].access, RegisterOperandAccess::Use);
    assert!(shift.operands[2].early_clobber);
    assert_eq!(shift.operands[2].access, RegisterOperandAccess::Def);
    assert_eq!(shift.clobbers, view_units(model, "condition_flags"));
    assert_target_mismatch(model, &catalog, key, |row| {
        row.operands[1].fixed_view = None
    });
    assert_target_mismatch(model, &catalog, key, |row| {
        row.operands[2].early_clobber = false
    });
}

#[test]
fn signed_remainder_row_keeps_the_divisor_out_of_rdx() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let remainder = row(&catalog, X86_64_REMAINDER_I64);
    assert_eq!(remainder.key, X86_64_REMAINDER_I64);
    assert_eq!(remainder.operands.len(), 4);
    for (operand_index, access, register_name) in [
        (0, RegisterOperandAccess::Use, "rax"),
        (1, RegisterOperandAccess::Use, "rcx"),
        (2, RegisterOperandAccess::Def, "rax"),
        (3, RegisterOperandAccess::Def, "rdx"),
    ] {
        let operand = &remainder.operands[operand_index];
        assert_eq!(operand.operand, operand_index as u16);
        assert_eq!(operand.access, access);
        assert_eq!(operand.fixed_view, Some(view_id(model, register_name)));
        assert!(
            !operand.early_clobber,
            "operand {operand_index} must not be early-clobber"
        );
        assert_eq!(operand.class, GPR64);
    }
    assert!(remainder.implicit_uses.is_empty());
    assert!(remainder.implicit_defs.is_empty());
    assert_eq!(remainder.clobbers, view_units(model, "condition_flags"));

    assert_target_mismatch(model, &catalog, X86_64_REMAINDER_I64, |row| {
        row.operands[3].early_clobber = true;
    });
    assert_target_mismatch(model, &catalog, X86_64_REMAINDER_I64, |row| {
        row.operands[1].fixed_view = None;
    });
}

#[test]
fn no_fixed_view_operand_is_early_clobber() {
    let catalog = x86_64_register_constraint_catalog(physical_model());
    for constraint in &catalog.constraints {
        for operand in &constraint.operands {
            assert!(
                !(operand.early_clobber && operand.fixed_view.is_some()),
                "{:?} operand {} pins an early-clobber fixed view, which \
             fixed-precolored interval validation rejects",
                constraint.key,
                operand.operand,
            );
        }
    }
}

#[test]
fn missing_required_x86_64_constraint_rejects() {
    let model = physical_model();
    let mut catalog = x86_64_register_constraint_catalog(model);
    catalog
        .constraints
        .retain(|constraint| constraint.key != X86_64_MICROSOFT_RETURN);
    for (id, constraint) in catalog.constraints.iter_mut().enumerate() {
        constraint.id = RegisterConstraintId(u16::try_from(id).unwrap());
    }
    assert_eq!(
        validate_x86_64_register_constraint_catalog(catalog, model),
        Err(X86_64RegisterConstraintCatalogValidationError::Structural(
            RegisterConstraintCatalogValidationError::MissingRequiredConstraint(
                X86_64_MICROSOFT_RETURN,
            ),
        )),
    );
}

#[test]
fn target_inventory_cannot_erase_a_required_key_and_its_row_together() {
    let model = physical_model();
    let mut catalog = x86_64_register_constraint_catalog(model);
    catalog
        .required
        .retain(|key| *key != X86_64_MICROSOFT_RETURN);
    catalog
        .constraints
        .retain(|constraint| constraint.key != X86_64_MICROSOFT_RETURN);
    for (id, constraint) in catalog.constraints.iter_mut().enumerate() {
        constraint.id = RegisterConstraintId(u16::try_from(id).unwrap());
    }
    assert_eq!(
        validate_x86_64_register_constraint_catalog(catalog, model),
        Err(
            X86_64RegisterConstraintCatalogValidationError::TargetSemanticMismatch(
                X86_64_MICROSOFT_RETURN
            )
        )
    );
}

#[test]
fn x86_64_constraint_semantic_corruption_rejects() {
    let model = physical_model();
    let base = x86_64_register_constraint_catalog(model);
    let call_id = row(&base, X86_64_SYSTEM_V_CALL).id;

    let mut wrong_class = base.clone();
    row_mut(&mut wrong_class, X86_64_SYSTEM_V_CALL).operands[6].class = VECTOR128;
    assert_eq!(
        validate_x86_64_register_constraint_catalog(wrong_class, model),
        Err(X86_64RegisterConstraintCatalogValidationError::Structural(
            RegisterConstraintCatalogValidationError::FixedViewClassMismatch {
                constraint: call_id,
                operand: 6,
            },
        )),
    );

    let mut contradictory_post_state = base;
    let call = row_mut(&mut contradictory_post_state, X86_64_SYSTEM_V_CALL);
    let unit = call.implicit_defs[0];
    call.clobbers.push(unit);
    call.clobbers.sort_unstable();
    assert_eq!(
        validate_x86_64_register_constraint_catalog(contradictory_post_state, model),
        Err(X86_64RegisterConstraintCatalogValidationError::Structural(
            RegisterConstraintCatalogValidationError::DefClobberOverlap {
                constraint: call_id,
                unit,
            },
        )),
    );
}

#[test]
fn x86_64_target_semantics_reject_compatible_substitution_and_missing_clobbers() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    assert_target_mismatch(model, &catalog, X86_64_LINUX_SYSTEM_CALL, |row| {
        row.operands[4].fixed_view = Some(view_id(model, "r11"));
    });
    for clobber in ["rcx", "r11", "rflags"] {
        let omitted = view_units(model, clobber)[0];
        assert_target_mismatch(model, &catalog, X86_64_LINUX_SYSTEM_CALL, |row| {
            row.clobbers.retain(|unit| *unit != omitted);
        });
    }
    assert_target_mismatch(model, &catalog, X86_64_ADD_I64, |row| {
        row.operands[1].access = RegisterOperandAccess::Def;
    });
    assert_target_mismatch(model, &catalog, X86_64_ADD_I64_IMMEDIATE, |row| {
        row.operands[0].access = RegisterOperandAccess::Def;
    });
    assert_target_mismatch(model, &catalog, X86_64_SUBTRACT_I64, |row| {
        row.operands[1].access = RegisterOperandAccess::Def;
    });
    assert_target_mismatch(model, &catalog, X86_64_SUBTRACT_I64, |row| {
        row.clobbers.clear();
    });
}

#[test]
fn x86_64_branch_rejects_one_field_missing_flags_use() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let flags = view_units(model, "condition_flags")[0];
    assert_target_mismatch(model, &catalog, X86_64_CONDITIONAL_BRANCH, |row| {
        row.implicit_uses.retain(|unit| *unit != flags);
    });
}

#[test]
fn x86_64_catalog_validation_rejects_same_architecture_forged_physical_model() {
    let canonical = physical_model();
    let catalog = x86_64_register_constraint_catalog(canonical);
    let mut forged = x86_64_physical_register_model();
    forged.views[0].name = "xmm00".into();
    let forged = validate_physical_register_model(forged).unwrap();
    use crate::X86VectorBank;
    for index in 0..16 {
        let register = MachineRegister::X86Xmm(index);
        let view = x86_64_fixed_register_view(canonical, register).unwrap();
        assert_eq!(
            crate::x86_64_machine_register(canonical, view),
            Some(register)
        );
        assert_eq!(X86VectorBank::Ymm.encoding(canonical, view), None);
        assert_eq!(X86VectorBank::Zmm.encoding(canonical, view), None);
        assert_eq!(crate::x86_64_machine_register(&forged, view), None);
    }
    assert_eq!(
        super::physical_model::canonical_view_id_named("xmm00"),
        None
    );
    let upper = view_id(canonical, "zmm16");
    assert_eq!(X86VectorBank::Zmm.encoding(canonical, upper), Some(16));
    assert_eq!(X86VectorBank::Ymm.encoding(canonical, upper), None);
    assert_eq!(
        x86_64_fixed_register_view(&forged, MachineRegister::X86Rax),
        None
    );
    assert_eq!(
        validate_x86_64_register_constraint_catalog(catalog, &forged),
        Err(X86_64RegisterConstraintCatalogValidationError::NonCanonicalPhysicalModel)
    );
}

#[test]
fn omitted_and_overlapping_units_reject() {
    let mut omitted = x86_64_physical_register_model();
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

    let mut overlap = x86_64_physical_register_model();
    let unit = overlap.conventions[0].caller_saved[0];
    overlap.conventions[0].callee_saved.push(unit);
    overlap.conventions[0].callee_saved.sort_unstable();
    assert_eq!(
        validate_physical_register_model(overlap),
        Err(RegisterModelValidationError::ConventionPartitionOverlap(
            unit
        ))
    );
}

fn x86_64_foreign_template_roster() -> ForeignTemplateRoster {
    ForeignTemplateRoster {
        templates: vec![
            (
                super::x86_64_system_v_register_unit_call_keys()[0],
                super::x86_64_system_v_normalized_foreign_call_keys(),
            ),
            (
                super::x86_64_microsoft_register_unit_call_keys()[0],
                super::x86_64_microsoft_normalized_foreign_call_keys(),
            ),
        ],
        signature_views: ["rax", "xmm0"],
        effect_view: "rcx",
    }
}

#[test]
fn normalized_foreign_templates_retain_complete_target_call_effects() {
    let catalog = x86_64_register_constraint_catalog(physical_model());
    assert_templates_retain_call_effects(&catalog, &x86_64_foreign_template_roster());
}

#[test]
fn normalized_foreign_templates_reject_signature_rows_and_changed_effects() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    assert_templates_reject_changed_effects(
        model,
        &catalog,
        &x86_64_foreign_template_roster(),
        |catalog, model| validate_x86_64_register_constraint_catalog(catalog, model).is_ok(),
    );
}

#[test]
fn frame_spills_preserve_control_flags_but_interfere_with_live_conditions() {
    let model = physical_model();
    let catalog = x86_64_register_constraint_catalog(model);
    let conditions = view_units(model, "condition_flags");
    let controls = view_units(model, "control_flags");
    assert!(conditions.iter().all(|unit| !controls.contains(unit)));
    let mut whole = conditions.to_vec();
    whole.extend_from_slice(controls);
    whole.sort_unstable();
    assert_eq!(whole, view_units(model, "rflags"));

    let branch = row(&catalog, X86_64_CONDITIONAL_BRANCH);
    for key in [
        crate::X86_64_FRAME_ADDRESS,
        crate::X86_64_STORE64,
        crate::X86_64_LOAD8_FRAME,
        crate::X86_64_LOAD16_FRAME,
        crate::X86_64_LOAD32_FRAME,
        crate::X86_64_LOAD64_FRAME,
        crate::X86_64_STORE8_FRAME,
        crate::X86_64_STORE16_FRAME,
        crate::X86_64_STORE32_FRAME,
        crate::X86_64_PACKED_LOAD_128_FRAME,
        crate::X86_64_PACKED_STORE_128_FRAME,
        crate::X86_64_LOAD_FLOAT64_FRAME,
        crate::X86_64_STORE_FLOAT64_FRAME,
    ] {
        let spill = row(&catalog, key);
        assert_eq!(spill.clobbers, conditions);
        assert!(
            spill
                .clobbers
                .iter()
                .all(|unit| branch.implicit_uses.contains(unit))
        );
        for check_key in [
            crate::X86_64_INSTALLED_INTERRUPT_CPU_CHECK,
            crate::X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
            crate::X86_64_TASK_REGISTER_ACTIVATE,
            crate::X86_64_CODE_SEGMENT_RELOAD,
            crate::X86_64_DATA_SEGMENT_RELOAD,
        ] {
            let check = row(&catalog, check_key);
            assert!(
                controls
                    .iter()
                    .all(|unit| check.implicit_uses.contains(unit))
            );
            assert!(
                spill
                    .clobbers
                    .iter()
                    .all(|unit| !check.implicit_uses.contains(unit))
            );
        }
    }
    let interrupts = row(&catalog, crate::X86_64_INTERRUPT_CONTROL);
    assert_eq!(interrupts.implicit_uses, controls);
    assert_eq!(interrupts.implicit_defs, controls);
    let snapshot = row(&catalog, crate::X86_64_FLAGS_SNAPSHOT);
    assert!(
        whole
            .iter()
            .all(|unit| snapshot.implicit_uses.contains(unit))
    );
    assert_eq!(
        row(&catalog, crate::X86_64_FLAGS_RESTORE).implicit_defs,
        whole
    );
    assert!(whole.iter().all(|unit| {
        row(&catalog, X86_64_LINUX_SYSTEM_CALL)
            .clobbers
            .contains(unit)
    }));
}
