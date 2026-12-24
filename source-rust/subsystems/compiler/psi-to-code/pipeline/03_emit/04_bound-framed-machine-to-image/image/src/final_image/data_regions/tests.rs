// Unit and exhaustive single-field substitution tests for placed data-region inventories and replay validation.

use super::super::executable_regions::{byte_report_fingerprint, digest_bytes};
use super::{
    DATA, FinalDataRegion, FinalDataRegionOrigin, FinalImage, FinalImageLayout,
    PLACED_DATA_REGION_BYTES_DOMAIN, PlacedDataGap, PlacedDataGapBytesDigest, PlacedDataRegion,
    PlacedDataRegionBytesDigest, PlacedDataRegionInventory, PlacedDataRegionInventoryDigest,
    place_data_extent, place_data_regions, validate_placed_data_region_inventory,
};
use crate::region_extent::inventory_report_fingerprint as data_inventory_report_fingerprint;
use diagnostics::Diagnostic;
use target::NativeTarget;

fn region(
    origin: FinalDataRegionOrigin,
    section_offset: usize,
    byte_count: usize,
    symbol: impl Into<std::sync::Arc<str>>,
) -> FinalDataRegion {
    FinalDataRegion {
        origin,
        section_offset,
        byte_count,
        symbol: symbol.into(),
    }
}

fn data_image(data: Vec<u8>, regions: Vec<FinalDataRegion>) -> FinalImage {
    let mut image = FinalImage::with_capacity(
        NativeTarget::host(),
        crate::FinalImageMemory {
            data,
            ..crate::FinalImageMemory::default()
        },
        Default::default(),
        0,
        0,
        0,
    );
    image.data_regions = regions;
    image
}

#[test]
fn rejects_overlapping_and_unbounded_data_regions() {
    let image = data_image(
        vec![0; 8],
        vec![
            region(FinalDataRegionOrigin::CompilerData, 0, 6, "first"),
            region(FinalDataRegionOrigin::ImportBindingSlot, 4, 4, "second"),
        ],
    );
    let diagnostic = place_data_regions(&image, FinalImageLayout::default())
        .expect_err("overlapping data regions must reject");
    assert!(diagnostic.message.contains("overlaps"));

    let image = data_image(
        vec![0; 8],
        vec![region(FinalDataRegionOrigin::CompilerData, 4, 8, "tail")],
    );
    assert!(place_data_regions(&image, FinalImageLayout::default()).is_err());
}

#[test]
fn placed_data_inventory_is_replayed_from_final_bytes_and_exact_partition() {
    let (image, inventory) = placed_data_inventory();
    validate_placed_data_region_inventory(&inventory, &image.memory.data)
        .expect("the exact placed inventory should replay");

    let mut corrupted = inventory.clone();
    corrupted.regions[0].address += 1;
    assert!(validate_placed_data_region_inventory(&corrupted, &image.memory.data).is_err());
    let mut corrupted = inventory.clone();
    corrupted.regions[0].byte_report_fingerprint ^= 1;
    assert!(validate_placed_data_region_inventory(&corrupted, &image.memory.data).is_err());
    let mut corrupted = inventory.clone();
    corrupted.unclassified_gaps[0].byte_count -= 1;
    assert!(validate_placed_data_region_inventory(&corrupted, &image.memory.data).is_err());
    let mut corrupted = inventory.clone();
    corrupted.regions[0].origin = FinalDataRegionOrigin::ImportBindingSlot;
    assert!(validate_placed_data_region_inventory(&corrupted, &image.memory.data).is_err());
    let mut corrupted = inventory.clone();
    corrupted.inventory_report_fingerprint ^= 1;
    assert!(validate_placed_data_region_inventory(&corrupted, &image.memory.data).is_err());
    let mut strong_identity_substitution = inventory.clone();
    strong_identity_substitution.inventory_digest =
        PlacedDataRegionInventoryDigest::from_digest([99; 32]);
    assert_eq!(
        strong_identity_substitution.inventory_report_fingerprint,
        inventory.inventory_report_fingerprint
    );
    assert!(
        validate_placed_data_region_inventory(&strong_identity_substitution, &image.memory.data,)
            .is_err()
    );
    assert!(validate_placed_data_region_inventory(&inventory, &image.memory.data[..19]).is_err());
    let mut changed_data = image.memory.data.clone();
    changed_data[1] ^= 1;
    assert!(validate_placed_data_region_inventory(&inventory, &changed_data).is_err());
}

fn placed_data_inventory() -> (FinalImage, PlacedDataRegionInventory) {
    let image = data_image(
        (0usize..28).map(|index| (index * 7 + 3) as u8).collect(),
        vec![
            region(FinalDataRegionOrigin::CompilerData, 0, 8, "table"),
            region(FinalDataRegionOrigin::ImportBindingSlot, 12, 8, "_getpid"),
            region(
                FinalDataRegionOrigin::AlignmentPadding,
                24,
                4,
                String::new(),
            ),
        ],
    );
    let inventory = place_data_regions(
        &image,
        FinalImageLayout {
            data_address: 0x4000,
            ..FinalImageLayout::default()
        },
    )
    .expect("the fixture regions place");
    (image, inventory)
}

fn reidentify(inventory: &mut PlacedDataRegionInventory) {
    inventory.inventory_report_fingerprint = data_inventory_report_fingerprint(
        inventory.data_address,
        inventory.data_byte_count,
        inventory.data_report_fingerprint,
        &inventory.regions,
        &inventory.unclassified_gaps,
    );
    inventory.inventory_digest = DATA.inventory_digest(
        inventory.data_address,
        inventory.data_byte_count,
        inventory.data_digest,
        &inventory.regions,
        &inventory.unclassified_gaps,
    );
}

fn foreign_placed_data_inventory() -> PlacedDataRegionInventory {
    place_data_extent(
        &[0x5a; 8],
        vec![region(
            FinalDataRegionOrigin::CompilerData,
            0,
            4,
            "foreign_table",
        )],
        0x8000,
        "foreign-data",
    )
    .expect("the foreign inventory places")
}

#[test]
fn placed_data_region_inventory_rejects_every_one_field_substitution() {
    let (image, authentic) = placed_data_inventory();
    let final_data_bytes = image.memory.data.clone();
    validate_placed_data_region_inventory(&authentic, &final_data_bytes)
        .expect("the authentic inventory replays");
    assert_eq!(authentic.regions.len(), 3);
    assert_eq!(authentic.unclassified_gaps.len(), 2);

    let donor = foreign_placed_data_inventory();
    assert_ne!(donor, authentic);
    for &field in PlacedDataInventoryFieldForTest::INVENTORY {
        let mut changed = authentic.clone();
        substitute_placed_data_inventory(&mut changed, field, &donor, &final_data_bytes);
        assert_ne!(
            changed, authentic,
            "substituting {field:?} must change the record"
        );
        assert_eq!(
            validate_placed_data_region_inventory(&changed, &final_data_bytes),
            Err(placed_data_inventory_error(field)),
            "replay must report the exact error for {field:?}",
        );
    }

    let rejects_at_replay = |name: &'static str, mutated: &PlacedDataRegionInventory| {
        assert_ne!(mutated, &authentic, "{name} must change the record");
        assert!(
            validate_placed_data_region_inventory(mutated, &final_data_bytes).is_err(),
            "{name} must reject at independent replay"
        );
    };

    let mut mutated = authentic.clone();
    mutated.inventory_digest = PlacedDataRegionInventoryDigest::from_digest([0xee; 32]);
    rejects_at_replay("a stale inventory digest", &mutated);

    let mut mutated = authentic.clone();
    mutated.inventory_report_fingerprint ^= 1;
    rejects_at_replay("a stale inventory report fingerprint", &mutated);

    let mut changed_bytes = final_data_bytes.clone();
    changed_bytes[0] ^= 1;
    assert!(
        validate_placed_data_region_inventory(&authentic, &changed_bytes).is_err(),
        "a substituted final data byte must reject"
    );
    assert!(
        validate_placed_data_region_inventory(&authentic, &final_data_bytes[..27]).is_err(),
        "a truncated final data extent must reject"
    );
    let mut extended_bytes = final_data_bytes.clone();
    extended_bytes.push(0);
    assert!(
        validate_placed_data_region_inventory(&authentic, &extended_bytes).is_err(),
        "an extended final data extent must reject"
    );
}

#[test]
fn placed_data_region_origin_and_symbol_stay_identity_bound() {
    let (image, authentic) = placed_data_inventory();
    let final_data_bytes = image.memory.data.clone();
    validate_placed_data_region_inventory(&authentic, &final_data_bytes)
        .expect("the authentic inventory replays");
    for &field in PlacedDataIdentityBoundFieldForTest::INVENTORY {
        let mut changed = authentic.clone();
        substitute_placed_data_identity_bound(&mut changed, field);
        validate_placed_data_region_inventory(&changed, &final_data_bytes)
            .unwrap_or_else(|error| panic!("replaying {field:?} should succeed: {error:?}"));
        assert_ne!(
            changed.inventory_digest, authentic.inventory_digest,
            "substituting {field:?} must change the published inventory identity",
        );
        assert_ne!(
            changed.inventory_report_fingerprint, authentic.inventory_report_fingerprint,
            "substituting {field:?} must change the published report fingerprint",
        );
    }
}

// Each new field automatically joins the exhaustive substitution test.
macro_rules! custody_fields {
    ($inventory:ident { $($field:ident),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy)]
        enum $inventory { $($field),+ }

        impl $inventory {
            const INVENTORY: &[Self] = &[$(Self::$field),+];
        }
    };
}

custody_fields! {
    PlacedDataInventoryFieldForTest {
        SubstitutedDataBaseAddress,
        OverflowingDataBaseAddress,
        ExtendedDataByteCount,
        TruncatedDataByteCount,
        ForeignDataDigest,
        SubstitutedDataReportFingerprint,
        ShiftedRegionSectionOffset,
        RegionSectionOffsetBeyondFinalData,
        SubstitutedRegionAddress,
        ZeroWidthRegion,
        TruncatedRegionByteCount,
        RegionExtendedPastFinalData,
        ForeignRegionByteDigest,
        SubstitutedRegionByteFingerprint,
        ShiftedGapSectionOffset,
        SubstitutedGapAddress,
        TruncatedGapByteCount,
        ExtendedGapByteCount,
        ForeignGapByteDigest,
        SubstitutedGapByteFingerprint,
        DroppedCompilerDataRow,
        DroppedImportBindingSlotRow,
        DroppedGapRow,
        DuplicatedRegionRow,
        DuplicatedGapRow,
        ReorderedRegionRoster,
        ReorderedGapRoster,
        ForeignRegionClaimingGap,
        ForeignGapRow,
        OverlappingRegionRow,
    }
}

fn substitute_placed_data_inventory(
    inventory: &mut PlacedDataRegionInventory,
    field: PlacedDataInventoryFieldForTest,
    donor: &PlacedDataRegionInventory,
    final_data_bytes: &[u8],
) {
    use PlacedDataInventoryFieldForTest as Field;
    match field {
        Field::SubstitutedDataBaseAddress => inventory.data_address += 0x1000,
        Field::OverflowingDataBaseAddress => inventory.data_address = u64::MAX,
        Field::ExtendedDataByteCount => inventory.data_byte_count += 1,
        Field::TruncatedDataByteCount => inventory.data_byte_count -= 1,
        Field::ForeignDataDigest => inventory.data_digest = donor.data_digest,
        Field::SubstitutedDataReportFingerprint => inventory.data_report_fingerprint ^= 1,
        Field::ShiftedRegionSectionOffset => inventory.regions[0].section_offset = 4,
        Field::RegionSectionOffsetBeyondFinalData => {
            inventory.regions[1].section_offset = 100;
        }
        Field::SubstitutedRegionAddress => inventory.regions[0].address += 1,
        Field::ZeroWidthRegion => inventory.regions[0].byte_count = 0,
        Field::TruncatedRegionByteCount => inventory.regions[0].byte_count -= 1,
        Field::RegionExtendedPastFinalData => inventory.regions[2].byte_count += 1,
        Field::ForeignRegionByteDigest => {
            inventory.regions[0].byte_digest = donor.regions[0].byte_digest;
        }
        Field::SubstitutedRegionByteFingerprint => {
            inventory.regions[0].byte_report_fingerprint ^= 1;
        }
        Field::ShiftedGapSectionOffset => inventory.unclassified_gaps[0].section_offset += 1,
        Field::SubstitutedGapAddress => inventory.unclassified_gaps[0].address += 1,
        Field::TruncatedGapByteCount => inventory.unclassified_gaps[0].byte_count -= 1,
        Field::ExtendedGapByteCount => inventory.unclassified_gaps[1].byte_count += 1,
        Field::ForeignGapByteDigest => {
            inventory.unclassified_gaps[0].byte_digest = donor.unclassified_gaps[0].byte_digest;
        }
        Field::SubstitutedGapByteFingerprint => {
            inventory.unclassified_gaps[0].byte_report_fingerprint ^= 1;
        }
        Field::DroppedCompilerDataRow => {
            inventory.regions.remove(0);
        }
        Field::DroppedImportBindingSlotRow => {
            inventory.regions.remove(1);
        }
        Field::DroppedGapRow => {
            inventory.unclassified_gaps.remove(0);
        }
        Field::DuplicatedRegionRow => {
            let row = inventory.regions[1].clone();
            inventory.regions.push(row);
        }
        Field::DuplicatedGapRow => {
            let gap = inventory.unclassified_gaps[0];
            inventory.unclassified_gaps.push(gap);
        }
        Field::ReorderedRegionRoster => inventory.regions.swap(0, 1),
        Field::ReorderedGapRoster => inventory.unclassified_gaps.swap(0, 1),
        Field::ForeignRegionClaimingGap => {
            let foreign_bytes = &final_data_bytes[8..12];
            inventory.regions.insert(
                1,
                PlacedDataRegion {
                    origin: FinalDataRegionOrigin::CompilerData,
                    section_offset: 8,
                    address: 0x4008,
                    byte_count: 4,
                    byte_digest: PlacedDataRegionBytesDigest::from_digest(digest_bytes(
                        PLACED_DATA_REGION_BYTES_DOMAIN,
                        foreign_bytes,
                    )),
                    byte_report_fingerprint: byte_report_fingerprint(foreign_bytes),
                    symbol: "forged".into(),
                },
            );
        }
        Field::ForeignGapRow => {
            inventory.unclassified_gaps.push(PlacedDataGap {
                section_offset: 0,
                address: 0x4000,
                byte_count: 1,
                byte_digest: PlacedDataGapBytesDigest::from_digest(digest_bytes(
                    b"omega.placed-data-gap-bytes.blake3.v1\0",
                    &final_data_bytes[0..1],
                )),
                byte_report_fingerprint: byte_report_fingerprint(&final_data_bytes[0..1]),
            });
        }
        Field::OverlappingRegionRow => inventory.regions[1].section_offset = 4,
    }
    reidentify(inventory);
}

fn placed_data_inventory_error(field: PlacedDataInventoryFieldForTest) -> Diagnostic {
    use PlacedDataInventoryFieldForTest as Field;
    let region = |symbol: &str, claim: &str| {
        Diagnostic::error(format!("placed initialized-data region `{symbol}` {claim}"))
    };
    match field {
        Field::SubstitutedDataBaseAddress
        | Field::OverflowingDataBaseAddress
        | Field::ShiftedRegionSectionOffset
        | Field::SubstitutedRegionAddress => {
            region("table", "address does not match its final data offset")
        }
        Field::ExtendedDataByteCount => Diagnostic::error(
            "final initialized-data inventory records 29 data byte(s), but final data contains 28",
        ),
        Field::TruncatedDataByteCount => Diagnostic::error(
            "final initialized-data inventory records 27 data byte(s), but final data contains 28",
        ),
        Field::ForeignDataDigest => {
            Diagnostic::error("final initialized-data inventory digest does not match final data")
        }
        Field::SubstitutedDataReportFingerprint => Diagnostic::error(
            "final initialized-data inventory fingerprint does not match final data",
        ),
        Field::RegionSectionOffsetBeyondFinalData => region("_getpid", "exceeds final data"),
        Field::ZeroWidthRegion => region("table", "has zero width"),
        Field::TruncatedRegionByteCount | Field::ForeignRegionByteDigest => {
            region("table", "byte digest does not match final data")
        }
        Field::RegionExtendedPastFinalData => region("", "exceeds final data"),
        Field::SubstitutedRegionByteFingerprint => {
            region("table", "byte fingerprint does not match final data")
        }
        Field::ShiftedGapSectionOffset
        | Field::SubstitutedGapAddress
        | Field::TruncatedGapByteCount
        | Field::ExtendedGapByteCount
        | Field::ForeignGapByteDigest
        | Field::SubstitutedGapByteFingerprint
        | Field::DroppedCompilerDataRow
        | Field::DroppedImportBindingSlotRow
        | Field::DroppedGapRow
        | Field::DuplicatedGapRow
        | Field::ReorderedGapRoster
        | Field::ForeignRegionClaimingGap
        | Field::ForeignGapRow => Diagnostic::error(
            "final initialized-data inventory gap partition does not match final data regions",
        ),
        Field::DuplicatedRegionRow | Field::OverlappingRegionRow => {
            region("_getpid", "is out of order or overlaps a preceding region")
        }
        Field::ReorderedRegionRoster => {
            region("table", "is out of order or overlaps a preceding region")
        }
    }
    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

custody_fields! {
    PlacedDataIdentityBoundFieldForTest {
        CompilerDataRemarkedAsBindingSlot,
        CompilerDataRemarkedAsPadding,
        BindingSlotRemarkedAsCompilerData,
        SubstitutedRegionSymbol,
        SubstitutedBindingSlotSymbol,
        ErasedRegionSymbol,
        NamedAnonymousPaddingRow,
    }
}

fn substitute_placed_data_identity_bound(
    inventory: &mut PlacedDataRegionInventory,
    field: PlacedDataIdentityBoundFieldForTest,
) {
    use PlacedDataIdentityBoundFieldForTest as Field;
    match field {
        Field::CompilerDataRemarkedAsBindingSlot => {
            inventory.regions[0].origin = FinalDataRegionOrigin::ImportBindingSlot;
        }
        Field::CompilerDataRemarkedAsPadding => {
            inventory.regions[0].origin = FinalDataRegionOrigin::AlignmentPadding;
        }
        Field::BindingSlotRemarkedAsCompilerData => {
            inventory.regions[1].origin = FinalDataRegionOrigin::CompilerData;
        }
        Field::SubstitutedRegionSymbol => inventory.regions[0].symbol = "forged".into(),
        Field::SubstitutedBindingSlotSymbol => inventory.regions[1].symbol = "_exit".into(),
        Field::ErasedRegionSymbol => inventory.regions[0].symbol = "".into(),
        Field::NamedAnonymousPaddingRow => inventory.regions[2].symbol = "pad".into(),
    }
    reidentify(inventory);
}

#[test]
fn place_data_extent_binds_writer_owned_import_slots_to_their_extent() {
    let rdata: Vec<u8> = (0usize..40).map(|index| (index * 11 + 5) as u8).collect();
    const RDATA_ADDRESS: u64 = 0x1400_0300;
    let slots = vec![
        region(
            FinalDataRegionOrigin::ImportBindingSlot,
            20,
            8,
            "KERNEL32.dll!ExitProcess",
        ),
        region(
            FinalDataRegionOrigin::ImportBindingSlot,
            28,
            8,
            "KERNEL32.dll!CreateFileW",
        ),
    ];

    let inventory = place_data_extent(&rdata, slots, RDATA_ADDRESS, "import-data")
        .expect("the import extent places");

    assert_eq!(inventory.data_address, RDATA_ADDRESS);
    assert_eq!(inventory.data_byte_count, rdata.len());
    assert_eq!(inventory.regions.len(), 2);
    assert_eq!(inventory.regions[0].address, RDATA_ADDRESS + 20);
    assert_eq!(inventory.regions[1].address, RDATA_ADDRESS + 28);
    assert_eq!(
        inventory
            .unclassified_gaps
            .iter()
            .map(|gap| (gap.section_offset, gap.byte_count))
            .collect::<Vec<_>>(),
        vec![(0, 20), (36, 4)],
    );
    validate_placed_data_region_inventory(&inventory, &rdata)
        .expect("the inventory replays over the exact extent bytes");

    let mut moved = inventory.clone();
    moved.regions[0].address = RDATA_ADDRESS + 24;
    assert!(validate_placed_data_region_inventory(&moved, &rdata).is_err());
    let mut drifted = rdata.clone();
    drifted[21] ^= 0xff;
    assert!(validate_placed_data_region_inventory(&inventory, &drifted).is_err());

    let overrun = vec![region(
        FinalDataRegionOrigin::ImportBindingSlot,
        36,
        8,
        "KERNEL32.dll!ReadFile",
    )];
    let diagnostic = place_data_extent(&rdata, overrun, RDATA_ADDRESS, "import-data")
        .expect_err("a slot beyond the extent must reject");
    assert!(
        diagnostic.message.contains("import-data"),
        "unexpected diagnostic: {}",
        diagnostic.message,
    );

    let empty = PlacedDataRegionInventory::empty();
    validate_placed_data_region_inventory(&empty, &[])
        .expect("the empty inventory replays over an empty extent");
    assert!(validate_placed_data_region_inventory(&empty, &rdata).is_err());
}
