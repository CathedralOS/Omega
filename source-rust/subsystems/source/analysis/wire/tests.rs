// Round-trip, byte-layout pinning, truncation, and negative-validation tests for the analysis wire codec.
use super::*;
use ::wire::codec_bytes::u32_at;

fn report() -> Report {
    let fields = [
        ("red", 0, 1),
        ("width", 8, 8),
        ("green", 16, 1),
        ("height", 24, 8),
        ("blue", 32, 1),
        ("details", 40, 40),
    ]
    .map(|(name, offset, size)| Field {
        name: name.into(),
        offset,
        size,
        alignment: size.min(8),
    });
    let padding = Finding {
        subject_id: 1,
        subject: "Shape".into(),
        observation: Confidence::Established,
        advice: Confidence::Opportunity,
        location: Some(Location {
            path: "形.omg".into(),
            line: 10,
            column: 1,
        }),
        evidence: Evidence::Padding(Padding {
            size: 80,
            alignment: 8,
            storage: 59,
            interior: 21,
            trailing: 0,
            alternative: 64,
            fields: fields.into(),
            order: vec![1, 3, 5, 0, 2, 4],
        }),
    };
    let sparse = Finding {
        subject_id: 1,
        subject: "draw".into(),
        observation: Confidence::Established,
        advice: Confidence::Heuristic,
        location: None,
        evidence: Evidence::Sparse(Sparse {
            element: 1,
            name: "Shape".into(),
            cycle: 2,
            element_size: 80,
            accessed_bytes: 8,
            fields: vec!["width".into()],
        }),
    };
    let allocation = Finding {
        evidence: Evidence::Allocation(Allocation {
            block: 3,
            operation: 7,
            cycle: 2,
            kind: AllocationKind::Activation,
            requested: None,
            bound: Some(4096),
            via: Some("render".into()),
            max_visits: None,
            lifetime: Lifetime::Call,
        }),
        ..sparse.clone()
    };
    Report {
        target: "linux_x86_64".into(),
        config: Config::default(),
        types: 1,
        machines: 2,
        cycles: 1,
        source_lines: Some(20),
        duplicates: 0,
        findings: vec![padding, sparse, allocation],
    }
}

#[test]
fn typed_records_share_strings_and_identities_and_reject_every_cut() {
    let report = report();
    let bytes = encode(&report).unwrap();
    assert_eq!(&bytes[..12], b"OMANALY\0\x01\0\0\0");
    assert_eq!(
        bytes.windows(5).filter(|slice| *slice == b"Shape").count(),
        1
    );
    assert_eq!(decode(&bytes).unwrap(), report);
    assert_eq!(encode(&report).unwrap(), bytes);
    for cut in 0..bytes.len() {
        assert!(decode(&bytes[..cut]).is_err(), "accepted {cut} bytes");
    }
}

#[test]
fn empty_and_large_reports_round_trip() {
    let mut report = report();
    let mut finding = report.findings.pop().unwrap();
    report.findings.clear();
    report.source_lines = None;
    assert_eq!(decode(&encode(&report).unwrap()).unwrap(), report);
    for operation in 1..=10_000 {
        let Evidence::Allocation(row) = &mut finding.evidence else {
            unreachable!()
        };
        row.operation = operation;
        report.findings.push(finding.clone());
    }
    let bytes = encode(&report).unwrap();
    assert_eq!(decode(&bytes).unwrap(), report);
    assert!(bytes.len() < 60 * report.findings.len());
}

#[test]
fn independent_empty_report_pins_version_one_layout() {
    let mut bytes = [0u8; 93];
    bytes[..8].copy_from_slice(b"OMANALY\0");
    bytes[8] = 1; // Version
    bytes[12] = 1; // One string
    bytes[16] = 1; // One UTF-8 byte
    bytes[20] = b't';
    bytes[29] = 1; // Padding only
    bytes[32] = 8; // Minimum savings
    bytes[36] = 25; // Minimum percent
    let decoded = decode(&bytes).unwrap();
    assert_eq!(decoded.target, "t");
    assert_eq!(decoded.config.min_padding, 8);
    assert_eq!(decoded.config.min_padding_percent, 25);
    assert_eq!(encode(&decoded).unwrap(), bytes);
    bytes[36] = 101;
    assert_eq!(decode(&bytes), Err(WireError::InvalidConfig));
    bytes[25] = 1;
    assert_eq!(decode(&bytes), Err(WireError::InvalidReference));
}

#[test]
fn preserve_allocation_kind_and_lifetime() {
    use AllocationKind::*;
    use Lifetime::{Call, Carried, Iteration, Unknown};
    for (kind, lifetime, via) in [
        (Activation, Iteration, None),
        (Activation, Lifetime::Activation, None),
        (Activation, Call, Some("render")),
        (Activation, Unknown, None),
        (Activation, Unknown, Some("render")),
        (Bump, Carried, Some("allocate")),
        (CollectionGrowth, Unknown, Some("grow")),
        (VirtualMemory, Unknown, Some("reserve")),
    ] {
        let mut report = report();
        let Evidence::Allocation(row) = &mut report.findings[2].evidence else {
            unreachable!()
        };
        row.kind = kind;
        row.bound = (kind == Activation).then_some(4096);
        row.requested = Some(512);
        row.max_visits = (lifetime != Unknown).then_some(u64::MAX);
        row.lifetime = lifetime;
        row.via = via.map(String::from);
        assert_eq!(decode(&encode(&report).unwrap()).unwrap(), report);
        let Evidence::Allocation(row) = &mut report.findings[2].evidence else {
            unreachable!()
        };
        row.max_visits = Some(0);
        assert_eq!(encode(&report), Err(WireError::InvalidEvidence));
    }
}

#[test]
fn reject_bad_header_count_text_and_trailing_bytes() {
    let mut bytes = encode(&report()).unwrap();
    bytes.push(0);
    assert_eq!(decode(&bytes), Err(WireError::InvalidLength));
    bytes.pop();
    bytes[20] = 255;
    assert_eq!(decode(&bytes), Err(WireError::InvalidTable));
    bytes[12..16].fill(255);
    assert_eq!(decode(&bytes), Err(WireError::Truncated));
    bytes[8] = 2;
    assert_eq!(decode(&bytes), Err(WireError::UnsupportedVersion(2)));
    bytes[0] = 0;
    assert_eq!(decode(&bytes), Err(WireError::WrongMagic));
}

#[test]
fn sparse_frame_has_exact_length_and_checked_references() {
    let mut report = report();
    report.findings.truncate(2);
    let bytes = encode(&report).unwrap();
    // Sparse with one field and absent location has an 8-byte common header,
    // 24 bytes of fixed evidence and one 4-byte field string index.
    let start = bytes.len() - 40;
    assert_eq!(u32_at(&bytes, start), Some(36));
    assert_eq!(&bytes[start + 4..start + 7], &[2, 1, 3]);
    for (offset, value, error) in [
        (0, 35, WireError::Truncated),
        (0, 37, WireError::Truncated),
        (4, 255, WireError::UnknownRule(255)),
        (5, 5, WireError::InvalidTag(5)),
        (7, 0, WireError::InvalidReference), // record where machine expected
        (7, 255, WireError::InvalidReference),
        (12, 1, WireError::InvalidReference), // machine where element expected
        (28, 81, WireError::InvalidEvidence),
        (36, 255, WireError::InvalidReference),
    ] {
        let mut modified = bytes.clone();
        modified[start + offset] = value;
        assert_eq!(decode(&modified), Err(error), "offset {offset}");
    }
    let mut longer = bytes;
    longer[start] = 37;
    longer.push(0);
    assert_eq!(decode(&longer), Err(WireError::InvalidLength));
}

#[test]
fn reject_duplicate_field_ordinals_and_overflowing_sizes() {
    let mut report = report();
    report.findings.truncate(1);
    let mut bytes = encode(&report).unwrap();
    let last = bytes.len() - 4;
    bytes[last..].fill(0);
    assert_eq!(decode(&bytes), Err(WireError::InvalidEvidence));
    let Evidence::Padding(row) = &mut report.findings[0].evidence else {
        unreachable!()
    };
    row.fields[1].size = u32::MAX;
    assert_eq!(encode(&report), Err(WireError::InvalidEvidence));
}
