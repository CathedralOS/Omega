use crate::plan_policy::access_fields_validation::validate_entry_geometry;
use crate::test_support::*;
use crate::*;
use layout_plans::test_support::*;
use layout_plans::*;
#[test]
fn field_access_bit_positions_must_fit_the_logical_extent() {
    let last_byte = u64::MAX / 8;
    let read = |placement, width| {
        let layout = layout_report(
            vec![layout_field_entry("value", placement)],
            None,
            Some(last_byte + 3),
            1,
        );
        let access = FieldAccess::External {
            transfer_width_bits: width,
            read: ExternalRead::Read,
            write: false,
            exposure: AccessExposure::Exported,
        };
        validate_access_fields(access_plan(&layout, &[("value", access)]), &layout)
    };
    let bits = |container, container_width, destination_lsb, width| LayoutPlacementReport::Bits {
        container,
        container_width,
        destination_lsb,
        source_lsb: 0,
        width,
    };
    let edge = read(bits(last_byte, 8, 7, 1), 8).unwrap();
    assert_eq!(
        edge.field_descriptors()[0].logical_extent().fragments()[0].layout_bit_offset(),
        u64::MAX
    );
    for (placement, transfer_width) in [
        (
            LayoutPlacementReport::At {
                offset: last_byte + 1,
            },
            8,
        ),
        (
            LayoutPlacementReport::IntegerAt {
                offset: last_byte + 1,
                stored_width: 8,
                interpretation: IntegerInterpretation::Unsigned,
            },
            8,
        ),
        (bits(last_byte + 1, 8, 0, 1), 8),
        (bits(last_byte, 16, 8, 1), 16),
        (LayoutPlacementReport::At { offset: last_byte }, 16),
    ] {
        let error =
            read(placement, transfer_width).expect_err("every bit must have a layout position");
        assert!(error.0.contains("bit range overflows"), "{}", error.0);
    }
}

#[test]
fn region_projection_checks_the_last_layout_bit() {
    let last_byte = u64::MAX / 8;
    for start in [last_byte - 1, last_byte] {
        let layout = layout_report(
            vec![layout_field_entry(
                "region",
                LayoutPlacementReport::At { offset: start },
            )],
            None,
            Some(start + 2),
            2,
        );
        let access = FieldAccess::Region {
            byte_length: 2,
            byte_alignment: 2,
            transfer_width_bits: 16,
            observation: ObservationModel::External,
            permissions: AccessPermissions {
                read: true,
                ..AccessPermissions::default()
            },
            exposure: AccessExposure::Exported,
        };
        let fields =
            validate_access_fields(access_plan(&layout, &[("region", access)]), &layout).unwrap();
        let projection = fields.validate_region_projection(field_key(&fields, "region"), start, 16);
        if start == last_byte {
            assert!(
                projection
                    .unwrap_err()
                    .0
                    .contains("region projection bit offset overflows")
            );
        } else {
            let descriptor = projection.unwrap();
            assert_eq!(
                descriptor.logical_extent().fragments()[0].layout_bit_offset(),
                u64::MAX - 15
            );
        }
    }
}

#[test]
fn stored_integer_geometry_uses_the_exact_encoded_width() {
    let layout = layout_report(
        vec![layout_field_entry(
            "value",
            LayoutPlacementReport::IntegerAt {
                offset: 3,
                stored_width: 16,
                interpretation: IntegerInterpretation::Signed,
            },
        )],
        None,
        Some(8),
        1,
    );
    let (offset, logical, effect) = validate_entry_geometry("value", 16, &layout, 8)
        .expect("the access transfer matches the stored integer width");
    assert_eq!(offset, 3);
    assert_eq!(logical.fragments[0].layout_bit_offset, 24);
    assert_eq!(logical.fragments[0].width_bits, 16);
    assert_eq!(effect.length_bytes, 2);
    let error = validate_entry_geometry("value", 32, &layout, 8)
        .expect_err("semantic carrier width is not the stored transfer width");
    assert!(
        error
            .0
            .contains("32-bit transfer over a 16-bit stored integer")
    );
}
#[test]
fn access_validation_replays_retained_layout_structure_not_only_fingerprint() {
    let layout = LayoutPlanReport {
        schema_report_fingerprint: 0x46,
        entries: vec![LayoutFieldEntryReport {
            field: "word".into(),
            member_identity: Some(7),
            placement: LayoutPlacementReport::At { offset: 0 },
        }],
        offsets: Some(vec![0]),
        size: Some(8),
        align: 8,
    };
    let mut plan = AccessFields::inaccessible(&layout).expect("canonical access seed");
    let compact_identity = plan.layout_report_fingerprint;
    plan.retained_layout.entries[0].placement = LayoutPlacementReport::At { offset: 4 };
    assert_eq!(
        plan.layout_report_fingerprint, compact_identity,
        "the simulated carrier drift deliberately leaves its compact identity unchanged"
    );

    let error = validate_access_fields(plan, &layout)
        .expect_err("structural carrier drift must reject before access-plan sealing");
    assert!(
        error.0.contains("different validated layout"),
        "{}",
        error.0
    );
}
#[test]
fn field_keys_reject_cross_layout_and_out_of_cardinality_use() {
    let layout = uart_layout();
    let mut plan = AccessFields::inaccessible(&layout).expect("UART seed");
    let mut alternate_layout = layout.clone();
    alternate_layout.schema_report_fingerprint = 2;
    let mut alternate =
        AccessFields::inaccessible(&alternate_layout).expect("alternate schema seed");
    alternate.layout_report_fingerprint = plan.layout_report_fingerprint;
    for entry in &mut alternate.entries {
        entry.key.layout_report_fingerprint = plan.layout_report_fingerprint;
    }
    assert_eq!(
        plan.layout_report_fingerprint, alternate.layout_report_fingerprint,
        "the adversarial key substitution holds the compact report coordinate equal"
    );
    assert_ne!(plan.layout_commitment, alternate.layout_commitment);
    let error = plan
        .set(
            alternate.key_at(0).expect("alternate key"),
            stable_word32_read(AccessExposure::Exported),
        )
        .expect_err("cross-layout key must reject");
    assert!(error.0.contains("different validated layout"));

    let error = plan
        .set(
            AccessFieldKey {
                layout_report_fingerprint: plan.layout_report_fingerprint(),
                layout_commitment: plan.layout_commitment,
                slot: u32::MAX,
            },
            stable_word32_read(AccessExposure::Exported),
        )
        .expect_err("out-of-cardinality key must reject");
    assert!(error.0.contains("outside the schema cardinality"));
}

#[test]
fn stable_transfer_permissions_survive_placement_and_require_mutable_backing() {
    let layout = layout_report(
        vec![layout_field_entry(
            "slot",
            LayoutPlacementReport::At { offset: 0 },
        )],
        None,
        Some(8),
        8,
    );
    let mut commitments = std::collections::BTreeSet::new();
    for is_region in [false, true] {
        for (take, swap) in [(true, false), (false, true), (true, true)] {
            let operations = StablePermissions {
                take,
                swap,
                ..Default::default()
            };
            let field = if is_region {
                FieldAccess::Region {
                    byte_length: 8,
                    byte_alignment: 8,
                    transfer_width_bits: 64,
                    observation: ObservationModel::Stable,
                    permissions: operations.into(),
                    exposure: AccessExposure::Exported,
                }
            } else {
                FieldAccess::Stable {
                    transfer_width_bits: 64,
                    operations,
                    exposure: AccessExposure::Exported,
                }
            };
            let issued = validate_placement(
                layout.clone(),
                access_plan(&layout, &[("slot", field.clone())]),
                uart_reach(),
            )
            .unwrap();
            let snapshot = issued.snapshot();
            assert_eq!(snapshot.access, vec![field]);
            let restored = snapshot.validate().unwrap();
            assert_eq!(
                issued.content_interpretation(),
                restored.content_interpretation()
            );
            assert!(commitments.insert(restored.content_interpretation().commitment()));
            for supply in [
                StableCapability::Read,
                StableCapability::Write,
                StableCapability::ReadWrite,
            ] {
                let mut profile = uart_resource_profile_data(8, &uart_reach());
                profile.regions[0].stable = supply;
                let granted = validate_resource_profile(profile, 8).unwrap();
                assert_eq!(
                    validate_access_resources(&restored, &granted).is_ok(),
                    supply == StableCapability::ReadWrite
                );
            }
        }
    }
    let external_swap = FieldAccess::Region {
        byte_length: 8,
        byte_alignment: 8,
        transfer_width_bits: 64,
        observation: ObservationModel::External,
        permissions: AccessPermissions {
            swap: true,
            ..Default::default()
        },
        exposure: AccessExposure::Exported,
    };
    assert!(
        validate_access_fields(access_plan(&layout, &[("slot", external_swap)]), &layout).is_err()
    );
}
