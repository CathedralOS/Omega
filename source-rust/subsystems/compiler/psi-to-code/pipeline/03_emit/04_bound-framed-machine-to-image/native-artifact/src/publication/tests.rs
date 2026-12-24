// Unit tests for `publication`: pins canonical publication digest vectors and checks that path, byte-count, and fingerprint substitutions fail receipt consistency.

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
fn publication_digests_without_recheck_reports_detect_substitution() {
    let receipt = receipt(PathBuf::from("program"));
    let vectors = [
        (
            *receipt.container_digest().as_bytes(),
            "ffff2789a612ee2b52d7b8e60f4b34ae9c1c8092b92753bb5369f9c290753495",
        ),
        (
            *receipt.publication_inputs_digest().as_bytes(),
            "81c5be3e7a2f18f7ebf1307fbd2d93989e6690d0302c0fcd3fe90b935c0787d7",
        ),
        (
            *receipt.publication_evidence_digest().as_bytes(),
            "71604b5caf1a1d9a5bdb3f0d31e877907013b5b53761f1bd49d0a00432ea5df9",
        ),
        (
            *receipt.installation_evidence_digest().as_bytes(),
            "641f73f81b595dec2a6c93803045c66161190a9614df51c11ad3652e4b9a64c5",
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
    substituted.output_path = PathBuf::from("other").into();
    assert!(!substituted.has_consistent_installation_identity());
    let mut substituted = receipt.clone();
    substituted.container_byte_count += 1;
    assert!(!substituted.has_consistent_installation_identity());
    let mut substituted = receipt.clone();
    substituted.inventory_report_fingerprint += 1;
    assert!(!substituted.has_consistent_installation_identity());
}
