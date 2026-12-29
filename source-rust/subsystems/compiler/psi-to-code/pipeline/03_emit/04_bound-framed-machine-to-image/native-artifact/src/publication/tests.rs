// Unit tests for `publication`: pins canonical publication digest vectors and checks that path, byte-count, and fingerprint substitutions fail receipt consistency.

use super::*;

// Shared with the Omega native_artifact_test publication vector.
#[test]
fn publication_inputs_v3_match_omega() {
    let mut identity = [0; 32];
    identity[0] = 1;
    let mut symbols = [0; 32];
    symbols[0] = 2;
    let mut inventory = [0; 32];
    inventory[0] = 3;
    let inputs = native_publication_inputs_digest(
        &identity,
        &[10, 20, 30, 40],
        target::NativeTarget::linux_x64(),
        image::FinalImageSymbolDigest::from_digest(symbols),
        image::PlacedExecutableRegionInventoryDigest::from_digest(inventory),
        99,
    );
    assert_eq!(
        *inputs.as_bytes(),
        [
            152, 74, 235, 197, 71, 11, 87, 121, 194, 246, 29, 118, 2, 56, 229, 163, 79, 62, 104,
            176, 63, 41, 241, 140, 84, 8, 45, 178, 97, 13, 6, 118,
        ]
    );
}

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
            "69f36e93a319e15608688f4b025da601069715de6d78be138b9a302203b03c68",
        ),
        (
            *receipt.publication_evidence_digest().as_bytes(),
            "2581dba4c3090f89849365e6397b1c6ee8991d51107551771501cae88a75cef1",
        ),
        (
            *receipt.installation_evidence_digest().as_bytes(),
            "0a80d5e13c1e57fb7d2f5482c33e0d83d23b412c93d78f2f8004851e0e28c15b",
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
