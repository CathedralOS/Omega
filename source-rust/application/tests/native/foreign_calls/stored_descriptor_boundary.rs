#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use std::path::Path;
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
    let interpreted = project::omega(&project, &["run", "--keep", "build.omg"]);
    let report = String::from_utf8_lossy(&interpreted.stderr);
    assert!(interpreted.status.success(), "{report}");
    assert!(interpreted.stdout.is_empty(), "{interpreted:?}");
    assert!(report.lines().any(|line| line == "Psi exit 0"), "{report}");
    let kept = report
        .lines()
        .find_map(|line| line.strip_prefix("build dir kept: "))
        .expect("keep the saved Psi artifact");
    let bytes = std::fs::read(Path::new(kept).join("program.oterm")).unwrap();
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
    std::fs::remove_dir_all(kept).expect("remove the build directory kept by this test");
}
