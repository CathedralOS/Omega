use super::project;
use std::{fs, path::Path};
use terminal_codec::CanonicalTerminalArtifact;

#[test]
fn supplier_export_survives_without_a_static_provider_selection() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../samples/spec/build/provider_export");
    let build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let scratch = project::stage(
        "provider-export-publication",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            "supplier.psi",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    let (ok, diagnostic) = project::status(&output);
    assert!(ok, "{diagnostic}");

    let artifact = CanonicalTerminalArtifact::from_bytes(
        &fs::read(scratch.path().join("supplier.psi")).unwrap(),
    )
    .unwrap();
    let module = artifact.semantic_module();
    assert!(module.interfaces.provider_selections.is_empty());
    let [export] = module.interfaces.provider_exports.as_slice() else {
        panic!("expected one independently published provider export");
    };
    assert_eq!(
        module.identities.text(export.schema_declaration),
        Some("Output")
    );
    assert_eq!(
        module.identities.text(export.provider_identity),
        Some("Writer")
    );
    let [member] = export.members.as_slice() else {
        panic!("expected one checked exported method");
    };
    let [candidate] = module.interfaces.provider_candidates.as_slice() else {
        panic!("expected one checked provider candidate");
    };
    assert_eq!(member.boundary, candidate.boundary);
    assert_eq!(member.machine, candidate.candidate);
}
