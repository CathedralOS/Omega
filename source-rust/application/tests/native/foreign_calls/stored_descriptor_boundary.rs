// We verify that a checked boundary preserves its `Stored` lifetime dependency
// in the saved `.oterm` artifact and executes silently in both native and Psi.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryReferenceDestination, BoundaryReferenceOutput,
    StructuralAccess,
};

#[test]
fn a_checked_boundary_returns_its_stored_descriptor() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership/run/stored_descriptor_boundary");
    let compiled = project::build_and_run(&project, &["build.omg"]);
    assert!(compiled.status.success(), "{compiled:?}");
    assert!(
        compiled.stdout.is_empty() && compiled.stderr.is_empty(),
        "{compiled:?}"
    );
    let interpreted = project::omega(&project, &["run", "build.omg"]);
    let report = String::from_utf8_lossy(&interpreted.stderr);
    assert!(interpreted.status.success(), "{report}");
    assert!(interpreted.stdout.is_empty(), "{interpreted:?}");
    let scratch = TemporaryDirectory::create("stored-descriptor-boundary", false).unwrap();
    let artifact = scratch.path().join("program.psi");
    let emitted = project::omega(
        &project,
        &[
            "build",
            "--emit-psi",
            artifact.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        emitted.status.success(),
        "{}",
        String::from_utf8_lossy(&emitted.stderr)
    );
    let bytes = std::fs::read(&artifact).unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&bytes).expect("reopen the saved product");
    let module = reopened.view().module();
    let requirement = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|boundary| {
            module
                .identities
                .text(boundary.identity)
                .is_some_and(|identity| identity.contains("Probe::retained"))
        })
        .expect("the saved product retains the exact boundary requirement");
    assert_eq!(
        requirement.reference_outputs,
        [BoundaryReferenceOutput {
            destination: BoundaryReferenceDestination::Parameter(0),
            path: Vec::new(),
            access: StructuralAccess::MutableBorrow,
            dependencies: vec![BoundaryLifetimeDependency::Stored {
                argument_index: 0,
                path: Vec::new(),
                access: StructuralAccess::MutableBorrow,
            }],
        }],
    );
}
