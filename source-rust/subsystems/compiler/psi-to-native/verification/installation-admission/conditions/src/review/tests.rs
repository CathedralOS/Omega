use super::*;

// Older review files use raw fixed-size digests, two-byte target tags and
// eight-byte identities and text lengths. Build these bytes without the codec.
fn previous_review(condition: u8, profile: u16) -> Vec<u8> {
    let mut bytes = b"OMGINST1".to_vec();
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
fn old_review_rows_reencode_exactly_and_embed_without_the_file_header() {
    for (condition, tag, profile) in [
        (0, 5, TargetProfile::UefiX64),
        (1, 1, TargetProfile::LinuxX64),
    ] {
        let bytes = previous_review(condition, tag);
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
    let mut bytes = previous_review(0, 5);
    bytes[0] = 0;
    assert!(decode_installation_assumptions(&bytes).is_err());
    let mut bytes = previous_review(0, 5);
    bytes.push(0);
    assert!(decode_installation_assumptions(&bytes).is_err());
    bytes.truncate(bytes.len() - 2);
    assert!(decode_installation_assumptions(&bytes).is_err());
    assert!(decode_installation_assumptions(&previous_review(2, 1)).is_err());
    assert!(decode_installation_assumptions(&previous_review(1, 0)).is_err()); // AArch64 interrupt delivery.
    assert!(decode_installation_assumptions(&previous_review(1, 8)).is_err()); // AlphaBootstrap interrupt delivery fails closed without panicking.
    assert!(decode_installation_assumptions(&previous_review(1, 9)).is_err()); // WindowsArm64 interrupt delivery.
    assert!(decode_installation_assumptions(&previous_review(1, 10)).is_err()); // Wasm32Wasi interrupt delivery.
    assert!(decode_installation_assumptions(&previous_review(0, PROFILES.len() as u16)).is_err());
}

#[test]
fn review_profile_table_covers_every_target_profile_including_windows_arm64() {
    for profile in TargetProfile::ALL {
        assert!(
            PROFILES.contains(&profile),
            "installation review table is missing {profile:?}"
        );
        let tag = profile_tag(profile);
        assert_eq!(PROFILES[usize::from(tag)], profile);
    }
    for (tag, expected) in [
        (9, TargetProfile::WindowsArm64),
        (10, TargetProfile::Wasm32Wasi),
        (14, TargetProfile::Wasm64Freestanding),
    ] {
        let bytes = previous_review(0, tag);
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
    bootstrap.source_provenance = "x".repeat(4097);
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
