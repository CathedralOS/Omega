// Support test module for installation-conditions: verifies raw `OMGINST2`
// wire round-tripping, rejection of malformed/legacy rows, and stack-bound math.

use super::*;

// Review files use raw fixed-size digests, two-byte target tags and
// eight-byte identities and text lengths. Build these bytes without the codec.
fn review_bytes(condition: u8, profile: u16) -> Vec<u8> {
    let mut bytes = b"OMGINST2".to_vec();
    bytes.extend(1u64.to_le_bytes());
    bytes.push(condition);
    bytes.extend(VocabularyMarker::CURRENT.get().to_le_bytes());
    bytes.extend([3; 32]);
    bytes.extend(profile.to_le_bytes());
    bytes.extend(9u64.to_le_bytes());
    bytes.extend(17u64.to_le_bytes());
    bytes.push(0); // Interval.
    if condition == 1 {
        bytes.push(0); // Architectural exceptions and external IRQs.
    }
    bytes.extend([8; 32]);
    for text in ["published machine", "caller review"] {
        bytes.extend((text.len() as u64).to_le_bytes());
        bytes.extend(text.bytes());
    }
    bytes
}

#[test]
fn review_rows_reencode_exactly_and_embed_without_the_file_header() {
    for (condition, tag, profile) in [
        (0, 5, TargetProfile::UefiX64),
        (1, 2, TargetProfile::LinuxX64),
    ] {
        let bytes = review_bytes(condition, tag);
        let rows = decode_installation_assumptions(&bytes).unwrap();
        assert_eq!(rows.len(), 1);
        let row = &rows[0];
        assert_eq!(row.condition_tag(), condition);
        assert_eq!(row.profile(), profile);
        assert_eq!(row.entry().get(), 9);
        assert_eq!(row.installation().get(), 17);
        assert_eq!(row.psi().program_fingerprint.as_bytes(), &[3; 32]);
        assert_eq!(row.environment_description_sha256(), &[8; 32]);
        assert_eq!(row.source_provenance(), "published machine");
        assert_eq!(row.caller_provenance(), "caller review");
        assert_eq!(encode_installation_assumptions(&rows).unwrap(), bytes);
        let mut native = RecordWriter::new(RecordLimits::default());
        row.write(&mut native).unwrap();
        assert_eq!(native.finish(), bytes[16..]);
    }
}

#[test]
fn reject_foreign_incomplete_and_invalid_review_records() {
    let mut bytes = review_bytes(0, 5);
    bytes[0] = 0;
    assert!(decode_installation_assumptions(&bytes).is_err());
    let mut bytes = review_bytes(0, 5);
    bytes.push(0);
    assert!(decode_installation_assumptions(&bytes).is_err());
    bytes.truncate(bytes.len() - 2);
    assert!(decode_installation_assumptions(&bytes).is_err());
    assert!(decode_installation_assumptions(&review_bytes(2, 1)).is_err());
    let next_unused_tag = TargetProfile::ALL
        .iter()
        .map(|profile| u16::from(profile.identity_tag()))
        .max()
        .unwrap_or(0)
        + 1;
    for tag in [0, next_unused_tag, u16::MAX] {
        assert!(decode_installation_assumptions(&review_bytes(0, tag)).is_err());
    }
    let mut legacy = review_bytes(0, 5);
    legacy[..8].copy_from_slice(b"OMGINST1");
    assert!(decode_installation_assumptions(&legacy).is_err());
    for profile in [
        TargetProfile::LinuxArm64,
        TargetProfile::AlphaBootstrap,
        TargetProfile::WindowsArm64,
        TargetProfile::Wasm32Wasi,
    ] {
        let tag = u16::from(profile.identity_tag());
        assert!(decode_installation_assumptions(&review_bytes(1, tag)).is_err());
    }
}

#[test]
fn review_uses_canonical_identity_tags_for_every_target_profile() {
    for expected in TargetProfile::ALL {
        let tag = u16::from(expected.identity_tag());
        let bytes = review_bytes(0, tag);
        let rows = decode_installation_assumptions(&bytes).unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].profile(), expected);
        assert_eq!(encode_installation_assumptions(&rows).unwrap(), bytes);
    }
}

#[test]
fn validate_description_and_interrupt_stack_bounds() {
    let mut bootstrap = BootstrapEnvironmentAssumption {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([3; 32]),
        },
        profile: TargetProfile::LinuxX64,
        entry: MachineId::new(1).unwrap(),
        installation: OperationId::new(2).unwrap(),
        interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
        environment_description_sha256: [0; 32],
        source_provenance: "published machine".into(),
        caller_provenance: "caller review".into(),
    };
    assert!(bootstrap.validate_description().is_err());
    bootstrap.environment_description_sha256 = [1; 32];
    assert!(bootstrap.validate_description().is_ok());

    bootstrap.source_provenance = "   ".into();
    assert!(bootstrap.validate_description().is_err());
    bootstrap.source_provenance = "a\nb".into();
    assert!(bootstrap.validate_description().is_err());
    bootstrap.source_provenance = "\u{0085}".into();
    assert!(bootstrap.validate_description().is_err());
    bootstrap.source_provenance = "\u{00a0}".into();
    assert!(bootstrap.validate_description().is_err());
    bootstrap.source_provenance = "x".repeat(4097).into();
    assert!(bootstrap.validate_description().is_err());

    let mut req = crate::InstalledInterruptStackRequirement {
        installation_machine: MachineId::new(1).unwrap(),
        arrival: None,
        fault_exclusion: None,
        psi: bootstrap.psi,
        target: target::NativeTarget::linux_x64(),
        operation: OperationId::new(2).unwrap(),
        placement_index: 0,
        entry: MachineId::new(3).unwrap(),
        entry_plan: runtime_abi::static_interrupts::InstalledInterruptEntryPlan::new(
            runtime_abi::static_interrupts::InstalledInterruptFrame::NoErrorCode,
        ),
        body_bytes: 512,
        bridge_bytes: 128,
        call_stack_bias: 64,
        alignment: 16,
    };
    assert_eq!(req.own_bytes(), Some(704));
    assert_eq!(req.required_bytes(), Some(704));

    req.arrival = Some(crate::InstalledArrivalStackDemand {
        physical_entry: crate::InstalledPhysicalStackRoot {
            semantic_entry: MachineId::new(3).unwrap(),
            adapter: MachineId::new(4).unwrap(),
        },
        root_reserve_bytes: 0,
        domain_bytes: 2048,
        simultaneous_placements: Vec::new(),
    });
    assert_eq!(req.required_bytes(), Some(2048));

    req.body_bytes = u64::MAX;
    req.bridge_bytes = 1;
    assert_eq!(req.own_bytes(), None);
    assert_eq!(req.required_bytes(), None);
}

#[test]
fn embedded_record_read_validates_description_target_and_provenance_bounds() {
    let valid_row = InstallationEnvironmentAssumption::Bootstrap(BootstrapEnvironmentAssumption {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([3; 32]),
        },
        profile: TargetProfile::LinuxX64,
        entry: MachineId::new(1).unwrap(),
        installation: OperationId::new(2).unwrap(),
        interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
        environment_description_sha256: [8; 32],
        source_provenance: "published machine".into(),
        caller_provenance: "caller review".into(),
    });
    let valid_bytes = record_storage::encode(&valid_row, RecordLimits::default()).unwrap();
    assert_eq!(
        record_storage::decode::<InstallationEnvironmentAssumption>(
            &valid_bytes,
            RecordLimits::default()
        )
        .unwrap(),
        valid_row
    );

    let forged_rows = [
        // Zero environment description digest.
        InstallationEnvironmentAssumption::Bootstrap(BootstrapEnvironmentAssumption {
            psi: valid_row.psi(),
            profile: TargetProfile::LinuxX64,
            entry: valid_row.entry(),
            installation: valid_row.installation(),
            interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
            environment_description_sha256: [0; 32],
            source_provenance: "published machine".into(),
            caller_provenance: "caller review".into(),
        }),
        // Non-x86-64 profile for X86InterruptDeliveryAssumption.
        InstallationEnvironmentAssumption::InterruptDelivery(X86InterruptDeliveryAssumption {
            psi: valid_row.psi(),
            profile: TargetProfile::LinuxArm64,
            entry: valid_row.entry(),
            installation: valid_row.installation(),
            interval: InterruptDeliveryInterval::InstalledScopeLifetime,
            delivery: X86InterruptDeliveryProfile::ArchitecturalExceptionsAndExternalIrqs,
            environment_description_sha256: [8; 32],
            source_provenance: "published machine".into(),
            caller_provenance: "caller review".into(),
        }),
        // Empty provenance.
        InstallationEnvironmentAssumption::Bootstrap(BootstrapEnvironmentAssumption {
            psi: valid_row.psi(),
            profile: TargetProfile::LinuxX64,
            entry: valid_row.entry(),
            installation: valid_row.installation(),
            interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
            environment_description_sha256: [8; 32],
            source_provenance: "".into(),
            caller_provenance: "caller review".into(),
        }),
        // Control character in provenance.
        InstallationEnvironmentAssumption::Bootstrap(BootstrapEnvironmentAssumption {
            psi: valid_row.psi(),
            profile: TargetProfile::LinuxX64,
            entry: valid_row.entry(),
            installation: valid_row.installation(),
            interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
            environment_description_sha256: [8; 32],
            source_provenance: "published\nmachine".into(),
            caller_provenance: "caller review".into(),
        }),
        // Oversized provenance (>4096 bytes) rejected before reading bytes.
        InstallationEnvironmentAssumption::Bootstrap(BootstrapEnvironmentAssumption {
            psi: valid_row.psi(),
            profile: TargetProfile::LinuxX64,
            entry: valid_row.entry(),
            installation: valid_row.installation(),
            interval: BootstrapAssumptionInterval::EntryUntilInstallationPublished,
            environment_description_sha256: [8; 32],
            source_provenance: "x".repeat(4097).into(),
            caller_provenance: "caller review".into(),
        }),
    ];

    for forged in forged_rows {
        let bytes = record_storage::encode(&forged, RecordLimits::default()).unwrap();
        assert!(
            record_storage::decode::<InstallationEnvironmentAssumption>(
                &bytes,
                RecordLimits::default()
            )
            .is_err(),
            "forged embedded InstallationEnvironmentAssumption must be rejected on Record::read: {forged:?}"
        );
    }
}
