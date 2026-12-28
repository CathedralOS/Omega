// Unit tests for bit-extent overflow, layout replay drift, key binding, stable transfers, and multi-region supply.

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
fn fragment_checks_the_source_bit_range_and_nonzero_width() {
    assert!(LogicalFieldFragment::from_layout_placement(0, 0, 0, 0).is_none());
    assert!(LogicalFieldFragment::from_layout_placement(0, 0, u64::MAX, 1).is_some());
    assert!(LogicalFieldFragment::from_layout_placement(0, 0, u64::MAX, 2).is_none());
}

#[test]
fn region_projection_uses_declared_width_and_region_relative_alignment() {
    let layout = layout_report(
        vec![layout_field_entry(
            "region",
            LayoutPlacementReport::At { offset: 2 },
        )],
        None,
        Some(34),
        16,
    );
    let access = FieldAccess::Region {
        byte_length: 32,
        byte_alignment: 16,
        transfer_width_bits: 128,
        observation: ObservationModel::External,
        permissions: AccessPermissions {
            read: true,
            ..AccessPermissions::default()
        },
        exposure: AccessExposure::Exported,
    };
    let fields =
        validate_access_fields(access_plan(&layout, &[("region", access)]), &layout).unwrap();
    let key = field_key(&fields, "region");
    let last = fields.validate_region_projection(key, 18, 128).unwrap();
    assert_eq!(last.container_byte_offset(), 18);
    assert_eq!(last.transfer_width_bits(), 128);
    assert!(fields.validate_region_projection(key, 2, 64).is_err());
    assert!(fields.validate_region_projection(key, 16, 128).is_err());
    assert!(fields.validate_region_projection(key, 34, 128).is_err());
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
    let mut commitments = Vec::with_capacity(6);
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
            let commitment = restored.content_interpretation().commitment();
            assert!(!commitments.contains(&commitment));
            commitments.push(commitment);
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

#[test]
fn multi_region_partition_point_supply_restrict_and_congruence_conflict() {
    let reach = uart_reach();
    // Four non-coalesceable alternating regions across 64 bytes:
    // [0..16) ReadWrite, [16..32) Read, [32..48) ReadWrite, [48..64) Write.
    let profile = validate_resource_profile(
        ResourceProfile {
            regions: vec![
                ResourceRegion {
                    offset: 0,
                    length: 16,
                    peer: PeerWritability::Exclusive,
                    stable: StableCapability::ReadWrite,
                    external: ExternalCapability::None,
                    atomic: AtomicCapability::None,
                    reach: reach.clone(),
                },
                ResourceRegion {
                    offset: 16,
                    length: 16,
                    peer: PeerWritability::Exclusive,
                    stable: StableCapability::Read,
                    external: ExternalCapability::None,
                    atomic: AtomicCapability::None,
                    reach: reach.clone(),
                },
                ResourceRegion {
                    offset: 32,
                    length: 16,
                    peer: PeerWritability::Exclusive,
                    stable: StableCapability::ReadWrite,
                    external: ExternalCapability::None,
                    atomic: AtomicCapability::None,
                    reach: reach.clone(),
                },
                ResourceRegion {
                    offset: 48,
                    length: 16,
                    peer: PeerWritability::Exclusive,
                    stable: StableCapability::Write,
                    external: ExternalCapability::None,
                    atomic: AtomicCapability::None,
                    reach: reach.clone(),
                },
            ],
        },
        64,
    )
    .unwrap();

    // Stable read spans regions 0..3 ([8..48)), fails on region 3 (Write-only at 48).
    assert!(require_stable_region_supply(&profile, 8, 40, true, false, &reach, "read").is_ok());
    assert!(require_stable_region_supply(&profile, 8, 48, true, false, &reach, "read").is_err());

    // Restrict [20..52) yields 3 clipped regions at [0..12), [12..28), [28..32).
    let restricted = profile.restrict(20, 32, &reach).unwrap();
    assert_eq!(restricted.regions().len(), 3);
    assert_eq!(restricted.regions()[0].offset, 0);
    assert_eq!(restricted.regions()[0].length, 12);
    assert_eq!(restricted.regions()[1].offset, 12);
    assert_eq!(restricted.regions()[1].length, 16);
    assert_eq!(restricted.regions()[2].offset, 28);
    assert_eq!(restricted.regions()[2].length, 4);

    // Congruence conflict lazily formats prior field provenance.
    let layout = layout_report(
        vec![
            layout_field_entry("a", LayoutPlacementReport::At { offset: 0 }),
            layout_field_entry("b", LayoutPlacementReport::At { offset: 2 }),
        ],
        None,
        Some(16),
        4,
    );
    let plan = validate_placement(
        layout.clone(),
        access_plan(
            &layout,
            &[
                ("a", stable_word32_read(AccessExposure::Exported)),
                ("b", stable_word32_read(AccessExposure::Exported)),
            ],
        ),
        reach,
    )
    .unwrap();
    let error = validate_access_resources(&plan, &profile).unwrap_err();
    assert!(
        error.0.contains("conflicts with field `layout base`"),
        "{}",
        error.0
    );
}

#[test]
fn fragmented_bits_reject_zero_width_container_overflow_and_bit_overlaps() {
    let check = |placements: Vec<LayoutPlacementReport>| {
        let layout = layout_report(
            placements
                .into_iter()
                .map(|placement| layout_field_entry("flags", placement))
                .collect(),
            None,
            Some(8),
            4,
        );
        validate_access_fields(
            access_plan(
                &layout,
                &[("flags", stable_word32_read(AccessExposure::Exported))],
            ),
            &layout,
        )
    };

    // Positive case: two disjoint non-empty fragments inside the 32-bit container pass.
    check(vec![
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 0,
            source_lsb: 0,
            width: 8,
        },
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 16,
            source_lsb: 8,
            width: 8,
        },
    ])
    .expect("disjoint in-bounds bit fragments should pass");

    // Negative 1: zero-width fragment must be rejected.
    let error = check(vec![LayoutPlacementReport::Bits {
        container: 0,
        container_width: 32,
        destination_lsb: 0,
        source_lsb: 0,
        width: 0,
    }])
    .unwrap_err();
    assert!(error.0.contains("zero-width"), "{}", error.0);

    // Negative 2: destination bits extending past container_width must be rejected.
    let error = check(vec![LayoutPlacementReport::Bits {
        container: 0,
        container_width: 32,
        destination_lsb: 28,
        source_lsb: 0,
        width: 8,
    }])
    .unwrap_err();
    assert!(
        error.0.contains("extends past its 32-bit container"),
        "{}",
        error.0
    );

    // Negative 3: overlapping source bit positions must be rejected.
    let error = check(vec![
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 0,
            source_lsb: 0,
            width: 8,
        },
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 16,
            source_lsb: 4,
            width: 8,
        },
    ])
    .unwrap_err();
    assert!(error.0.contains("overlap in source"), "{}", error.0);

    // Negative 4: overlapping destination bit positions must be rejected.
    let error = check(vec![
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 4,
            source_lsb: 0,
            width: 8,
        },
        LayoutPlacementReport::Bits {
            container: 0,
            container_width: 32,
            destination_lsb: 8,
            source_lsb: 8,
            width: 8,
        },
    ])
    .unwrap_err();
    assert!(error.0.contains("overlap in destination"), "{}", error.0);
}

#[test]
fn record_deserialization_revalidates_sealed_placements_and_footprints() {
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

    let placement = uart_access_plan();
    let mut writer = RecordWriter::new(RecordLimits::default());
    placement.write(&mut writer).unwrap();
    let bytes = writer.finish();
    let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
    let restored = ValidatedPlacement::read(&mut reader).unwrap();
    reader.finish().unwrap();
    assert_eq!(restored, placement);

    // Forged placement with mutated SHA-256 commitment must be rejected on Record::read.
    let mut forged = placement.clone();
    let mut bad_commitment = forged.content_interpretation.commitment();
    bad_commitment[0] ^= 0xff;
    forged.content_interpretation =
        access_vocabulary::extent_contracts::ExtentContentInterpretation::from_sha256_commitment(
            forged.content_interpretation.compatibility_fingerprint(),
            bad_commitment,
        );
    let mut forged_writer = RecordWriter::new(RecordLimits::default());
    forged.write(&mut forged_writer).unwrap();
    let forged_bytes = forged_writer.finish();
    let mut forged_reader =
        RecordReader::<()>::new(&forged_bytes, RecordLimits::default()).unwrap();
    assert!(ValidatedPlacement::read(&mut forged_reader).is_err());

    // Zero PlacementId and AccessFieldsId must be rejected on Record::read.
    let mut zero_writer = RecordWriter::new(RecordLimits::default());
    0u64.write(&mut zero_writer).unwrap();
    let zero_bytes = zero_writer.finish();
    let mut zero_p = RecordReader::<()>::new(&zero_bytes, RecordLimits::default()).unwrap();
    assert!(PlacementId::read(&mut zero_p).is_err());
    let mut zero_a = RecordReader::<()>::new(&zero_bytes, RecordLimits::default()).unwrap();
    assert!(AccessFieldsId::read(&mut zero_a).is_err());

    // Overflowing RelativeEffectFootprint must be rejected on Record::read.
    let mut overflow_writer = RecordWriter::new(RecordLimits::default());
    u64::MAX.write(&mut overflow_writer).unwrap();
    1u64.write(&mut overflow_writer).unwrap();
    let overflow_bytes = overflow_writer.finish();
    let mut overflow_reader =
        RecordReader::<()>::new(&overflow_bytes, RecordLimits::default()).unwrap();
    assert!(RelativeEffectFootprint::read(&mut overflow_reader).is_err());

    // Zero-width and overflowing LogicalFieldFragment records must be rejected on Record::read.
    for (layout_bit, source_bit, width) in [
        (0u64, 0u64, 0u64),
        (u64::MAX, 0u64, 2u64),
        (0u64, u64::MAX, 2u64),
    ] {
        let mut frag_writer = RecordWriter::new(RecordLimits::default());
        layout_bit.write(&mut frag_writer).unwrap();
        source_bit.write(&mut frag_writer).unwrap();
        width.write(&mut frag_writer).unwrap();
        let frag_bytes = frag_writer.finish();
        let mut frag_reader =
            RecordReader::<()>::new(&frag_bytes, RecordLimits::default()).unwrap();
        assert!(LogicalFieldFragment::read(&mut frag_reader).is_err());
    }
}

#[test]
fn invalid_layout_alignment_and_fragment_or_region_overflow_are_rejected() {
    for bad_align in [0u64, 3u64, 6u64] {
        let mut layout = uart_layout();
        layout.align = bad_align;
        let plan = uart_access_source(&layout);
        let error = validate_access_fields(plan.clone(), &layout)
            .expect_err("non-power-of-two layout alignment must fail admission");
        assert!(
            error.0.contains("power-of-two layout alignment"),
            "{}",
            error.0
        );
        assert!(validate_placement(layout, plan, uart_reach()).is_err());
    }

    assert!(LogicalFieldFragment::from_layout_placement(0, 0, 0, 0).is_none());
    assert!(LogicalFieldFragment::from_layout_placement(0, 0, u64::MAX, 2).is_none());
    assert!(LogicalFieldFragment::from_layout_placement(0, 0, u64::MAX, 1).is_some());

    // Region projection and resource validation fail closed on overflowing FieldRegion intervals.
    let layout = layout_report(
        vec![layout_field_entry(
            "reg",
            LayoutPlacementReport::At { offset: 0 },
        )],
        None,
        Some(8),
        4,
    );
    let access = FieldAccess::Region {
        byte_length: 8,
        byte_alignment: 4,
        transfer_width_bits: 32,
        observation: ObservationModel::External,
        permissions: AccessPermissions {
            read: true,
            ..AccessPermissions::default()
        },
        exposure: AccessExposure::Exported,
    };
    let mut placement = validate_placement(
        layout.clone(),
        access_plan(&layout, &[("reg", access)]),
        uart_reach(),
    )
    .unwrap();
    let key = field_key(placement.access(), "reg");
    placement.access.field_regions[0].byte_offset = u64::MAX - 3;
    placement.access.field_regions[0].byte_length = 8;
    assert!(
        placement
            .access()
            .validate_region_projection(key, u64::MAX - 3, 32)
            .is_err()
    );
    let profile =
        validate_resource_profile(uart_resource_profile_data(8, &uart_reach()), 8).unwrap();
    let error = validate_access_resources(&placement, &profile)
        .expect_err("overflowing field region must fail closed");
    assert!(error.0.contains("interval overflows"), "{}", error.0);

    placement.access.field_regions[0].byte_offset = 0;
    placement.access.field_regions[0].byte_length = 8;
    placement.access.field_regions[0].transfer_width_bits = 0;
    let error = validate_access_resources(&placement, &profile)
        .expect_err("zero transfer width must fail closed");
    assert!(error.0.contains("zero-byte transfer width"), "{}", error.0);
}
