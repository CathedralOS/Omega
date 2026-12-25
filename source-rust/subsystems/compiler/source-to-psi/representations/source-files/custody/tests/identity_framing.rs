// Pins the published byte framing and 32-byte digests for toolchain source
// identities and entry contracts against accidental format drift.

use source_admission::SourceFile;
use source_admission::SourceOrigin;
use source_admission::SourceResolutionStratum;
use source_provenance::DependencyScope;
use source_text::SourceId;

const SOURCE: &str = "public machine fixture() {}\n";

#[test]
fn source_commitments_preserve_the_published_framing() {
    let file = SourceFile {
        source_id: SourceId(0),
        path: std::path::Path::new("/compiler/core/identity/fixture.omg").into(),
        package_root: std::path::Path::new("/compiler/core").into(),
        package_identity: None,
        dependency_scope: DependencyScope::Product,
        origin: SourceOrigin::Toolchain,
        resolution_stratum: SourceResolutionStratum::Base,
        source: SOURCE.into(),
    };
    assert_eq!(
        source_admission::source_identity::toolchain_source_identity_digest(&file).unwrap(),
        [
            239, 4, 175, 175, 243, 158, 101, 6, 239, 119, 121, 13, 139, 251, 255, 171, 229, 51,
            149, 252, 251, 47, 34, 92, 255, 205, 89, 165, 116, 253, 170, 234
        ],
    );
    assert_eq!(
        source_provenance::toolchain_owned_identity_digest(
            "core",
            vec!["identity".into(), "fixture.omg".into()],
            SOURCE.as_bytes(),
        )
        .unwrap(),
        source_admission::source_identity::toolchain_source_identity_digest(&file).unwrap(),
    );
    assert_eq!(
        source_provenance::entry_contract_digest("pkg::entry", "entry.omg", SOURCE.as_bytes()),
        [
            254, 0, 63, 7, 51, 248, 235, 83, 5, 43, 134, 118, 164, 195, 245, 139, 94, 177, 49, 37,
            192, 210, 195, 166, 150, 247, 175, 172, 208, 145, 255, 39
        ],
    );
}
