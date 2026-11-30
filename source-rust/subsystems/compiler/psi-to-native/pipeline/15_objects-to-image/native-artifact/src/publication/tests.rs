use super::*;

fn receipt(output_path: PathBuf) -> ExecutablePublicationReceipt {
    let symbol_image = image::FinalImage::with_capacity(
        target::NativeTarget::linux_x64(),
        image::FinalImageMemory::default(),
        image::FinalImageSymbolHandle::invalid(),
        0,
        0,
        0,
    );
    let container = executable_container_digest(b"native");
    let inventory = image::PlacedExecutableRegionInventoryDigest::from_digest([5; 32]);
    let publication_inputs_digest = native_publication_inputs_digest(
        &[1; 32],
        b"psi",
        target::NativeTarget::linux_x64(),
        image::final_image_symbol_digest(&symbol_image),
        Some(17),
        inventory,
        23,
    );
    let evidence = native_publication_evidence_digest(
        &[1; 32],
        publication_inputs_digest,
        29,
        inventory,
        23,
        6,
        container,
    );
    let installation =
        executable_installation_evidence_digest(evidence, 29, &output_path, 6, container);
    ExecutablePublicationReceipt::new(
        output_path,
        [1; 32],
        publication_inputs_digest,
        29,
        Some(17),
        inventory,
        23,
        evidence,
        6,
        container,
        installation,
    )
}

#[test]
fn dynamic_publication_binds_identity_path_and_exact_container_without_replay_reports() {
    let path = Path::new("program");
    let container = executable_container_digest(b"native");
    let digest = dynamic_elf_installation_evidence_digest(&[1; 32], path, 6, container);
    assert_eq!(
        digest,
        [
            229, 154, 98, 36, 84, 186, 140, 222, 235, 195, 86, 46, 201, 28, 41, 177, 243, 123, 130,
            49, 94, 96, 63, 134, 129, 115, 187, 39, 254, 99, 18, 198
        ]
    );
    for changed in [
        dynamic_elf_installation_evidence_digest(&[2; 32], path, 6, container),
        dynamic_elf_installation_evidence_digest(&[1; 32], Path::new("other"), 6, container),
        dynamic_elf_installation_evidence_digest(&[1; 32], path, 7, container),
        dynamic_elf_installation_evidence_digest(
            &[1; 32],
            path,
            6,
            executable_container_digest(b"other!"),
        ),
    ] {
        assert_ne!(digest, changed);
    }
}

#[test]
fn publication_digests_without_recheck_reports_detect_substitution() {
    let receipt = receipt(PathBuf::from("program"));
    let vectors = [
        (
            *receipt.container_digest().as_bytes(),
            "50e382152c267a4e5d5b9ce1a60d864d0840fcf4514d5a9694139feb25fa7fe2",
        ),
        (
            *receipt.publication_inputs_digest().as_bytes(),
            "f9d1c8b39c123ff6defc6c5082cf523dd2bd31aab4414b4d84eade84dbd49c23",
        ),
        (
            *receipt.publication_evidence_digest().as_bytes(),
            "31e2ecf1015aa3aea4704ce58915fcbc61c1778fa897c333ed8626ac4b1d4386",
        ),
        (
            *receipt.installation_evidence_digest().as_bytes(),
            "017d078f58a7285788892a0491a5e7bbc8bef043a17f4f2fca83eb469ad3b093",
        ),
    ];
    for (bytes, expected) in vectors {
        let actual = bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert_eq!(actual, expected);
    }
    assert!(receipt.has_consistent_installation_identity());
    let mut substituted = receipt.clone();
    substituted.output_path = PathBuf::from("other");
    assert!(!substituted.has_consistent_installation_identity());
    let mut substituted = receipt.clone();
    substituted.container_byte_count += 1;
    assert!(!substituted.has_consistent_installation_identity());
    let mut substituted = receipt.clone();
    substituted.inventory_report_fingerprint += 1;
    assert!(!substituted.has_consistent_installation_identity());
}
