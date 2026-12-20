#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn a_provider_result_cannot_rank_a_private_wait() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_scalar_results");
    let read = |name: &str| fs::read_to_string(fixture.join(name)).unwrap();
    let scratch = project::stage(
        "independent-scalar-results",
        &[
            ("supplier/main.omg", &read("supplier/main.omg")),
            ("supplier/build.omg", &read("supplier/build.omg")),
            ("application/build.omg", &read("application/build.omg")),
        ],
    );
    let root = scratch.path().join("application");
    let source = read("application/main.omg");
    for input in [0, 1] {
        let application = source.replace("Samples::read(0)", &format!("Samples::read({input})"));
        for provider in [
            "SourceSamples",
            "ChoiceSample",
            "OneSample",
            "ForwardSample",
        ] {
            let build = read("application/build.omg").replace("SourceSamples", provider);
            project::write(&root, &[("build.omg", &build)]);
            reject_unranked_wait(&root, &application);
        }
    }
}
