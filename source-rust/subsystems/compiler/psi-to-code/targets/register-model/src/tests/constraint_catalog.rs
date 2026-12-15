/*
We verify structural validation of `RegisterConstraintCatalog` against a
validated physical register model, including required key inventories, operand
domains, ties, early clobbers, implicit unit sets, and binary-search lookup.
*/

use super::{
    assert_rejected, catalog_rejection, instruction_key, miniature_catalog, miniature_model,
    validated_miniature_model,
};
use crate::{
    RegisterClassId, RegisterConstraintCatalogValidationError as Rejected, RegisterConstraintId,
    RegisterUnitId, RegisterViewId, validate_physical_register_model,
    validate_register_constraint_catalog,
};
use target::Architecture;

#[test]
fn constraint_catalog_accepts_a_closed_required_inventory() {
    let validated =
        validate_register_constraint_catalog(miniature_catalog(), &validated_miniature_model())
            .expect("closed catalog must validate");

    assert_eq!(validated.architecture(), Architecture::X86_64);
    assert_eq!(validated.catalog().required, vec![instruction_key(7)]);
}

#[test]
fn constraint_catalog_rejects_missing_and_unexpected_inventory_rows() {
    catalog_rejection(
        |catalog| catalog.required.push(instruction_key(8)),
        Rejected::MissingRequiredConstraint(instruction_key(8)),
    );

    catalog_rejection(
        |catalog| {
            let mut row = catalog.constraints[0].clone();
            row.id = RegisterConstraintId(1);
            row.key = instruction_key(8);
            catalog.constraints.push(row);
        },
        Rejected::UnexpectedConstraint(instruction_key(8)),
    );
}

#[test]
fn constraint_catalog_rejects_noncanonical_ids_keys_and_operands() {
    catalog_rejection(
        |catalog| catalog.constraints[0].id = RegisterConstraintId(1),
        Rejected::NonCanonicalConstraintIds,
    );
    catalog_rejection(
        |catalog| catalog.required.push(instruction_key(7)),
        Rejected::NonCanonicalRequiredKeys,
    );
    catalog_rejection(
        |catalog| {
            let mut second_row = catalog.constraints[0].clone();
            second_row.id = RegisterConstraintId(1);
            catalog.constraints.push(second_row);
        },
        Rejected::NonCanonicalConstraintKeys,
    );
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[1].operand = 0,
        Rejected::NonCanonicalOperands(RegisterConstraintId(0)),
    );
}

#[test]
fn constraint_catalog_rejects_fixed_view_class_corruption() {
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[1].class = RegisterClassId(1),
        Rejected::FixedViewClassMismatch {
            constraint: RegisterConstraintId(0),
            operand: 1,
        },
    );
}

#[test]
fn constraint_catalog_rejects_unknown_or_unallocatable_operand_domains() {
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[0].class = RegisterClassId(u16::MAX),
        Rejected::UnknownClass {
            constraint: RegisterConstraintId(0),
            class: RegisterClassId(u16::MAX),
        },
    );
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[1].fixed_view = Some(RegisterViewId(u16::MAX)),
        Rejected::UnknownFixedView {
            constraint: RegisterConstraintId(0),
            view: RegisterViewId(u16::MAX),
        },
    );

    let mut physical = miniature_model();
    physical.views[1].allocatable = false;
    let physical = validate_physical_register_model(physical).unwrap();
    assert_rejected(
        miniature_catalog(),
        |catalog| catalog.constraints[0].operands[0].class = RegisterClassId(1),
        |catalog| validate_register_constraint_catalog(catalog, &physical),
        Rejected::UnallocatableOperandClass {
            constraint: RegisterConstraintId(0),
            operand: 0,
        },
    );
}

#[test]
fn constraint_catalog_rejects_malformed_ties_and_early_clobbers() {
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[1].tied_to = Some(1),
        Rejected::InvalidOperandTie {
            constraint: RegisterConstraintId(0),
            operand: 1,
        },
    );
    catalog_rejection(
        |catalog| {
            catalog.constraints[0].operands[1].operand = 2;
            catalog.constraints[0].operands[1].tied_to = Some(1);
        },
        Rejected::InvalidOperandTie {
            constraint: RegisterConstraintId(0),
            operand: 2,
        },
    );
    catalog_rejection(
        |catalog| {
            catalog.constraints[0].operands[1].class = RegisterClassId(1);
            catalog.constraints[0].operands[1].fixed_view = None;
        },
        Rejected::IncompatibleOperandTie {
            constraint: RegisterConstraintId(0),
            operand: 1,
            tied_to: 0,
        },
    );
    catalog_rejection(
        |catalog| catalog.constraints[0].operands[0].early_clobber = true,
        Rejected::InvalidEarlyClobber {
            constraint: RegisterConstraintId(0),
            operand: 0,
        },
    );
}

#[test]
fn constraint_catalog_rejects_implicit_effect_corruption() {
    catalog_rejection(
        |catalog| catalog.constraints[0].implicit_uses.push(RegisterUnitId(0)),
        Rejected::NonCanonicalImplicitUses(RegisterConstraintId(0)),
    );
    catalog_rejection(
        |catalog| catalog.constraints[0].clobbers = vec![RegisterUnitId(2)],
        Rejected::UnknownUnit {
            constraint: RegisterConstraintId(0),
            unit: RegisterUnitId(2),
        },
    );
    catalog_rejection(
        |catalog| catalog.constraints[0].implicit_defs = vec![RegisterUnitId(1)],
        Rejected::DefClobberOverlap {
            constraint: RegisterConstraintId(0),
            unit: RegisterUnitId(1),
        },
    );
}

#[test]
fn constraint_catalog_is_bound_to_the_validated_model_architecture() {
    catalog_rejection(
        |catalog| catalog.architecture = Architecture::Aarch64,
        Rejected::ArchitectureMismatch,
    );
}

#[test]
fn constraint_catalog_accepts_an_explicit_register_free_row() {
    let model = validated_miniature_model();
    let mut catalog = miniature_catalog();
    let row = &mut catalog.constraints[0];
    row.operands.clear();
    row.implicit_uses.clear();
    row.implicit_defs.clear();
    row.clobbers.clear();
    assert!(validate_register_constraint_catalog(catalog, &model).is_ok());
}

#[test]
fn validated_lookup_preserves_full_keys_missing_rows_and_revalidated_snapshots() {
    use crate::{RegisterConstraintFamily, RegisterConstraintKey, find_register_constraint};

    let families = [
        RegisterConstraintFamily::Call,
        RegisterConstraintFamily::Return,
        RegisterConstraintFamily::SystemCall,
        RegisterConstraintFamily::InlineAssembly,
        RegisterConstraintFamily::Instruction,
    ];
    let model = validated_miniature_model();
    let mut raw = miniature_catalog();
    let template = raw.constraints[0].clone();
    let keys: Vec<_> = families
        .iter()
        .flat_map(|&family| {
            [0, 1, u32::MAX].map(|variant| RegisterConstraintKey { family, variant })
        })
        .collect();
    raw.required = keys.clone();
    raw.constraints = keys
        .iter()
        .enumerate()
        .map(|(position, &key)| crate::RegisterInstructionConstraint {
            id: RegisterConstraintId(u16::try_from(position).unwrap()),
            key,
            ..template.clone()
        })
        .collect();
    let validated = validate_register_constraint_catalog(raw.clone(), &model).unwrap();
    for family in families {
        for variant in [0, 1, 2, u32::MAX - 1, u32::MAX] {
            let key = RegisterConstraintKey { family, variant };
            let original = find_register_constraint(&validated.catalog().constraints, key);
            let found = validated.constraint(key);
            assert_eq!(found, original);
            if let Some(found) = found {
                assert!(std::ptr::eq(found, original.unwrap()));
                assert!(std::ptr::eq(
                    found,
                    &validated.catalog().constraints[usize::from(found.id.0)]
                ));
            }
        }
    }
    let mut duplicate = vec![template.clone(), template.clone()];
    duplicate[0].id = RegisterConstraintId(24);
    duplicate[1].id = RegisterConstraintId(25);
    assert_eq!(
        find_register_constraint(&duplicate, template.key),
        Some(&duplicate[0])
    );
    duplicate.reverse();
    assert_eq!(
        find_register_constraint(&duplicate, template.key),
        Some(&duplicate[0])
    );
    for duplicate in [true, false] {
        let mut invalid = raw.clone();
        if duplicate {
            invalid.constraints[1].key = invalid.constraints[0].key;
        } else {
            invalid.constraints.swap(0, 1);
            for (position, row) in invalid.constraints.iter_mut().enumerate() {
                row.id = RegisterConstraintId(u16::try_from(position).unwrap());
            }
        }
        assert_eq!(
            validate_register_constraint_catalog(invalid, &model),
            Err(Rejected::NonCanonicalConstraintKeys)
        );
    }
    let appended_key = RegisterConstraintKey::call(2);
    let mut appended = template;
    appended.id = RegisterConstraintId(u16::try_from(raw.constraints.len()).unwrap());
    appended.key = appended_key;
    raw.constraints.push(appended);
    raw.required.push(appended_key);
    raw.required.sort();
    assert_eq!(
        validate_register_constraint_catalog(raw.clone(), &model),
        Err(Rejected::NonCanonicalConstraintKeys)
    );
    raw.constraints.sort_by_key(|row| row.key);
    for (position, row) in raw.constraints.iter_mut().enumerate() {
        row.id = RegisterConstraintId(u16::try_from(position).unwrap());
    }
    let replacement = validate_register_constraint_catalog(raw.clone(), &model).unwrap();
    assert!(validated.constraint(appended_key).is_none());
    assert_eq!(
        replacement.constraint(appended_key),
        find_register_constraint(&raw.constraints, appended_key)
    );
    raw.required.clear();
    raw.constraints.clear();
    let empty = validate_register_constraint_catalog(raw, &model).unwrap();
    assert!(empty.constraint(appended_key).is_none());
    assert!(replacement.constraint(appended_key).is_some());
}

#[test]
fn prepared_row_matching_and_operand_direct_fast_path_agree_with_linear_scan() {
    let model = validated_miniature_model();
    let mut raw = miniature_catalog();
    let mut base_row = raw.constraints[0].clone();
    let first_view = &model.model().views[0];
    let fixed_view = first_view.id;
    let access = crate::RegisterOperandAccess::Use;
    base_row.operands = vec![crate::RegisterOperandConstraint {
        operand: 0,
        access,
        class: first_view.class,
        fixed_view: Some(fixed_view),
        tied_to: None,
        early_clobber: false,
    }];

    // Verify direct-index fast path and sparse fallback on `RegisterInstructionConstraint::operand`.
    assert_eq!(base_row.operand(0), Some(&base_row.operands[0]));
    let mut sparse_row = base_row.clone();
    sparse_row.operands[0].operand = 4;
    assert_eq!(sparse_row.operand(0), None);
    assert_eq!(sparse_row.operand(4), Some(&sparse_row.operands[0]));

    let key_a = crate::RegisterConstraintKey::system_call(1);
    let key_b = crate::RegisterConstraintKey::system_call(2);
    let key_c = crate::RegisterConstraintKey::system_call(3);
    let mut row_a = base_row.clone();
    row_a.id = RegisterConstraintId(0);
    row_a.key = key_a;
    let mut row_b = base_row.clone();
    row_b.id = RegisterConstraintId(1);
    row_b.key = key_b;
    let mut row_c = base_row;
    row_c.id = RegisterConstraintId(2);
    row_c.key = key_c;
    row_c.operands[0].access = crate::RegisterOperandAccess::Def;

    raw.required = vec![key_a, key_b, key_c];
    raw.constraints = vec![row_a, row_b, row_c];
    let prepared = validate_register_constraint_catalog(raw, &model).unwrap();

    // Unsorted query keys still return the earliest matching row in catalog order.
    let unsorted_keys = [key_c, key_b, key_a];
    assert_eq!(
        prepared.row_matching(&unsorted_keys, &[fixed_view], &[access]),
        prepared
            .catalog()
            .row_matching(&unsorted_keys, &[fixed_view], &[access])
    );
    assert_eq!(
        prepared
            .row_matching(&unsorted_keys, &[fixed_view], &[access])
            .map(|row| row.key),
        Some(key_a)
    );
    assert_eq!(
        prepared
            .row_matching(
                &[key_c, key_a],
                &[fixed_view],
                &[crate::RegisterOperandAccess::Def],
            )
            .map(|row| row.key),
        Some(key_c)
    );
    assert_eq!(prepared.row_matching(&[], &[fixed_view], &[access]), None);
    assert_eq!(
        prepared.row_matching(&unsorted_keys, &[fixed_view], &[]),
        None
    );
}
